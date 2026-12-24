import OMAReductions.R_wp_overfull_conjecture_R3_H1_R1_H2_R1_H2_R1
import Mathlib
/-! Proof of hole `H1` of the palette reduction `wp-overfull-conjecture.R3.H1.R1.H2.R1.H2.R1` (merged on main). -/
section
namespace Qa.Qd.Q8
namespace OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1
end OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1
end Qa.Qd.Q8
namespace Qa.Qd.Cut
open Finset
variable {V : Type} [Fintype V]
def CovW (Qj:Bool) (side:V->Bool):Finset (V×Bool):=
 open Classical in Finset.univ.filter λ p => Qj = true -> p.2 = side p.1
def CovAdj (H:SimpleGraph V) (p q:V×Bool):Prop:=H.Adj p.1 q.1/\p.2≠q.2
noncomputable def eC (H:SimpleGraph V) (X Y:Finset (V×Bool)):ℕ:=
 open Classical in ((X ×ˢ Y).filter λ pq => CovAdj H pq.1 pq.2).card
end Qa.Qd.Cut
end
section
namespace Qa.Qd.T2
open Finset
variable {V : Type} [Fintype V]
lemma ZK (p:V->Prop) [DecidablePred p]:{x | p x}.ncard= #(univ.filter p):=by
 rw[<-Set.ncard_coe_finset];congr 1;ext x;simp
variable [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
end Qa.Qd.T2
end
section
namespace Qa.Qd.Q8
open Finset
namespace QF
section Defs
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}
def Zb (Qj:Bool) (side:V->Bool) (E:V->V->Prop) (C:V->Fin Δ->Prop):Prop:=
 (∀v,{w | E v w}.ncard={c | C v c}.ncard)/\ ∀c,if Qj then
 {v | side v/\C v c}.ncard={v | side v=false/\C v c}.ncard else Even {v | C v c}.ncard
def Wd (E:V->V->Prop) (C:V->Fin Δ->Prop):Prop:= ∃f:V->V->Fin Δ,
 (∀u v,E u v->f u v=f v u)/\(∀u v w,E u v->E u w->f u v=f u w->v=w)/\
 ∀v c,C v c↔ ∃w,E v w/\f v w=c
def Dg (E:V->V->Prop) (C:V->Fin Δ->Prop) (r:ℝ):Prop:=
 (∀v,({w | E v w}.ncard+{c | C v c}.ncard:ℝ)<=r)/\ ∀c,({v | C v c}.ncard:ℝ)<=r
end Defs
end QF
open Finset
namespace QF
section QZ
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}
end QZ
end QF
open Finset
namespace QF
end QF
open Finset
namespace QF
section Pack
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}
end Pack
end QF
open Finset
namespace QF
section QiH
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}
end QiH
end QF
open Finset
open OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1
namespace QF
end QF
open Finset
namespace QF
section Cover
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}
end Cover
end QF
open Finset
namespace QF
section QhH
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}
end QhH
end QF
open Finset
namespace QF
section QhX
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}
end QhX
end QF
open Finset
namespace QF
section Qa5
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}
end Qa5
end QF
open Finset
namespace QF
end QF
open Finset
namespace QF
end QF
open Finset
open OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1
namespace QF
end QF
open Finset
namespace QF
end QF
open Finset
namespace QF
end QF
open Finset
open OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1
namespace QF
end QF
open Finset
namespace QF
end QF
open Finset
namespace QF
section QhS
open Cut
variable {V : Type} [Fintype V]
open scoped Classical
end QhS
end QF
open Finset
namespace QF
end QF
open Finset
namespace QF
section QfG
open Cut
end QfG
end QF
namespace OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1
end OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1
end Qa.Qd.Q8
end
section
namespace Qa.Qd
open Finset
open scoped Classical
noncomputable section
namespace T8
section S5
variable {V E : Type} [Fintype E]
end S5
section Qhd
variable {V : Type} [Fintype V] {Δ : ℕ}
set_option maxHeartbeats 4000000 in
theorem Qes (E:V->V->Prop) (C:V->Fin Δ->Prop) (ι:V->ℕ)
  (hι:Function.Injective ι) (hsymm: ∀u v,E u v->E v u) (hirr: ∀v,¬E v v)
  (ρ:V->Fin Δ->V) (hρ: ∀v c,C v c->E v (ρ v c))
  (hρu: ∀v w,E v w-> ∃! c,C v c/\ρ v c=w)
  (hev: ∀c,Even #{v | C v c}):
  ∃(o:V->V->Bool) (cc:V->Fin Δ->Bool),(∀u v,E u v->o u v= !o v u)/\
   (∀v c,C v c->(o v (ρ v c)=true↔cc v c=false))/\
   (∀c,#{v | C v c/\cc v c=true}=
    #{v | C v c/\cc v c=false}):=by exact OMA.R_wp_overfull_conjecture_R3_H1_R1_H2_R1_H2_R1.P_euler E C ι hι hsymm hirr ρ hρ hρu hev
end Qhd
section S3
variable {X Y E : Type} [Fintype X] [Fintype Y] [Fintype E]
theorem QaJ {X Y E:Type} [Fintype X] [Fintype Y] [Fintype E]
  (l:E->X) (r:E->Y) (k:ℕ)
  (hl: ∀x,#{e | l e=x}<=k) (hr: ∀y,#{e | r e=y}<=k):
  ∃col:E->Fin k,∀e e',e≠e'->col e=col e'->l e≠l e'/\r e≠r e':=by exact OMA.R_wp_overfull_conjecture_R3_H1_R1_H2_R1_H2_R1.P_s3 l r k hl hr
end S3
end T8
end
end Qa.Qd
end
section
namespace Qa.Qd
open Finset
open scoped Classical
noncomputable section
namespace T8
section T4
abbrev DA {X:Type} (D:X->X->Prop):={p:X×X//D p.1 p.2}
def Qd8 {α Y:Type} (s t:α->Y) (S:Finset α):Prop:=
 (∃a b c,a≠b/\b≠c/\a≠c/\S={a,b,c}/\t a=s b/\t b=s c/\t c=s a)\/
 (∃a b,a≠b/\S={a,b}/\t a=s b/\t b=s a)
structure Qg (X:Type) (D:X->X->Prop) where
 nW:ℕ
 nR:ℕ
 nF:ℕ
 rs:Fin nR->X⊕Fin nW
 rt:Fin nR->X⊕Fin nW
 mem:Fin nF->Finset (DA D⊕Fin nR)
namespace Qg
variable {X : Type} {D : X -> X -> Prop} (c : Qg X D)
def src:DA D⊕Fin c.nR->X⊕Fin c.nW
 | .inl p=> .inl p.1.1
 | .inr r=>c.rs r
def tgt:DA D⊕Fin c.nR->X⊕Fin c.nW
 | .inl p=> .inl p.1.2
 | .inr r=>c.rt r
def verts (f:Fin c.nF):Finset (X⊕Fin c.nW):=
 (c.mem f).image c.src∪(c.mem f).image c.tgt
def Qn [Fintype X] (μ:ℕ) (m:ℕ) (β C:ℝ):Prop:=
 (∀a,#{f | a∈c.mem f}<=μ)/\
 (∀p:DA D,∃! f,Sum.inl p∈c.mem f)/\
 (∀f (p:DA D),Sum.inl p∈c.mem f-> ∃w:Fin c.nW,#(c.mem f)=3/\
   c.verts f={Sum.inl p.1.1,Sum.inl p.1.2,Sum.inr w})/\
 (∀f,(∀a∈c.mem f,∃r,a=Sum.inr r)->
   #((c.verts f).filter λ x=> ∃y,x=Sum.inl y)<=1)/\
 (∀f,Qd8 c.src c.tgt (c.mem f))/\
 (∀J:Finset (DA D),(∀x,#(J.filter λ p=>p.1.1=x)= #(J.filter λ p=>p.1.2=x))->
  ∃G:Finset (Fin c.nF),∀a,#(G.filter λ f=>a∈c.mem f)=
   (if(∃r,a=Sum.inr r)\/(∃p∈J,a=Sum.inl p) then 1 else 0))/\
 (∀x,(#{a | c.src a=x}+ #{a | c.tgt a=x}:ℝ)<=C*(m:ℝ)^(1-β/4))/\
 (c.nW:ℝ)<=C*(m:ℝ)^(1-β/4)/\
 (∀f,#(c.verts f)= #(c.mem f))/\
 (∀r x,(c.rs r=Sum.inl x\/c.rt r=Sum.inl x)->
  ∃p:DA D,p.1.1=x\/p.1.2=x)
end Qg
namespace WP
end WP
namespace WP
section Sys
variable {X W : Type} [Fintype X] [Fintype W] {D : X -> X -> Prop}
structure Zo (X W:Type) (D:X->X->Prop) where
 QZ:Type
 U:Type
 [fTri:Fintype QZ]
 [fU:Fintype U]
 us:U->X⊕W
 ut:U->X⊕W
 Qo:QZ->Fin 3->(DA D⊕U)
instance Qg0 {X W:Type} {D:X->X->Prop} (T:Zo X W D):Fintype T.QZ:=T.fTri
instance QhJ {X W:Type} {D:X->X->Prop} (T:Zo X W D):Fintype T.U:=T.fU
namespace Zo
variable (T : Zo X W D)
def rs:DA D⊕T.U->X⊕W
 | .inl p=> .inl p.1.1
 | .inr u=>T.us u
def rt:DA D⊕T.U->X⊕W
 | .inl p=> .inl p.1.2
 | .inr u=>T.ut u
structure Valid:Prop where
 cyc: ∀τ j,T.rt (T.Qo τ j)=T.rs (T.Qo τ (j+1))
 inj: ∀τ j τ' j',T.Qo τ j=T.Qo τ' j'->τ=τ'/\j=j'
 QiO: ∀u,∃τ j,T.Qo τ j= .inr u
 Qgt: ∀p,∃τ j,T.Qo τ j= .inl p
 Qgu: ∀τ j p,T.Qo τ j= .inl p-> ∃w:W,T.rt (T.Qo τ (j+1))= .inr w
 ne: ∀u,T.us u≠T.ut u
 Qbz: ∀u,¬((∃x,T.us u= .inl x)/\(∃y,T.ut u= .inl y))
 neE: ∀p:DA D,p.1.1≠p.1.2
 Qa0: ∀u (x:X),(T.us u= .inl x\/T.ut u= .inl x)-> ∃p:DA D,p.1.1=x\/p.1.2=x
def Z2 (Sel:Finset T.QZ) (u:T.U):Prop:= ∃τ∈Sel,∃j,T.Qo τ j= .inr u
def Zb (Sel:Finset T.QZ):Prop:=
 ∀a b:X⊕W,a≠b->
  #{u:T.U | T.Z2 Sel u/\T.us u=a/\T.ut u=b}=
  #{u:T.U | T.Z2 Sel u/\T.us u=b/\T.ut u=a}
end Zo
structure Zp (X W:Type) (D:X->X->Prop) where
 A:Type
 Fm:Type
 [fA:Fintype A]
 [fFm:Fintype Fm]
 Qex:A->X⊕W
 QeH:A->X⊕W
 mem:Fm->Finset (DA D⊕A)
instance Qhe {X W:Type} {D:X->X->Prop} (C:Zp X W D):Fintype C.A:=C.fA
instance QgV {X W:Type} {D:X->X->Prop} (C:Zp X W D):Fintype C.Fm:=C.fFm
namespace Zp
variable (c : Zp X W D)
def src:DA D⊕c.A->X⊕W
 | .inl p=> .inl p.1.1
 | .inr a=>c.Qex a
def tgt:DA D⊕c.A->X⊕W
 | .inl p=> .inl p.1.2
 | .inr a=>c.QeH a
def verts (f:c.Fm):Finset (X⊕W):=(c.mem f).image c.src∪(c.mem f).image c.tgt
end Zp
end Sys
end WP
namespace WP
section Build
variable {X W : Type} [Fintype X] [Fintype W] {D : X -> X -> Prop} (T : Zo X W D)
namespace Zo
variable {T}
lemma QeS (j:Fin 3):(univ:Finset (Fin 3))={j,j+1,j+1+1}:=by
 revert j;decide
lemma QeZ (j:Fin 3):j+1+1+1=j:=by
 revert j;decide
lemma QcT: ∀a b:Fin 3,a≠b->b=a+1\/a=b+1:=by decide
end Zo
end Build
end WP
namespace T4B
open WP
end T4B
namespace QY
open WP
section Transfer
variable {X W : Type} [Fintype X] [Fintype W] {D : X -> X -> Prop} (c : Zp X W D)
def eW:W ≃Fin (Fintype.card W):=Fintype.equivFin W
def eA:c.A ≃Fin (Fintype.card c.A):=Fintype.equivFin c.A
def eF:c.Fm ≃Fin (Fintype.card c.Fm):=Fintype.equivFin c.Fm
def phi:DA D⊕c.A ≃DA D⊕Fin (Fintype.card c.A):=Equiv.sumCongr (Equiv.refl _) (eA c)
def psi (X W:Type) [Fintype W]:X⊕W ≃X⊕Fin (Fintype.card W):=Equiv.sumCongr (Equiv.refl _) eW
abbrev QJ:Qg X D where
 nW:=Fintype.card W
 nR:=Fintype.card c.A
 nF:=Fintype.card c.Fm
 rs:=λ r=>psi X W (c.Qex ((eA c).symm r))
 rt:=λ r=>psi X W (c.QeH ((eA c).symm r))
 mem:=λ f=>(c.mem ((eF c).symm f)).map (phi c).toEmbedding
lemma Wk (a:DA D⊕c.A):(QJ c).src (phi c a)=psi X W (c.src a):=by
 cases a with
 | inl p=>rfl
 | inr a=>simp[Qg.src,QJ,phi,Zp.src]
lemma Wl (a:DA D⊕c.A):(QJ c).tgt (phi c a)=psi X W (c.tgt a):=by
 cases a with
 | inl p=>rfl
 | inr a=>simp[Qg.tgt,QJ,phi,Zp.tgt]
lemma Z4 (f:Fin (Fintype.card c.Fm)):(QJ c).mem f=(c.mem ((eF c).symm f)).map (phi c).toEmbedding:=rfl
lemma Jf (f:Fin (Fintype.card c.Fm)):
  (QJ c).verts f=(c.verts ((eF c).symm f)).map (psi X W).toEmbedding:=by
 unfold Qg.verts Zp.verts
 rw[Z4,Finset.map_union]
 congr 1
 · simp only[Finset.map_eq_image,Finset.image_image]
   apply Finset.image_congr
   intro a _
   simp only[Function.comp,Equiv.coe_toEmbedding,Wk]
 · simp only[Finset.map_eq_image,Finset.image_image]
   apply Finset.image_congr
   intro a _
   simp only[Function.comp,Equiv.coe_toEmbedding,Wl]
lemma Qbd (y:X⊕W) (x:X):psi X W y=Sum.inl x↔y=Sum.inl x:=by
 cases y<;>simp[psi]
lemma QdQ (a:DA D⊕c.A):(∃r,phi c a=Sum.inr r)↔(∃r,a=Sum.inr r):=by
 cases a<;>simp[phi]
lemma QaI {α β:Type} [Fintype α] [Fintype β] (e:α ≃β) (P:α->Prop):
  #{b:β | P (e.symm b)}= #(univ.filter P):=by
 apply Finset.card_equiv e.symm
 intro b
 simp
end Transfer
end QY
namespace T4C
open WP T4B QY
end T4C
end T4
end T8
end
end Qa.Qd
end
section
namespace Qa.Qd
open Finset
open scoped Classical
noncomputable section
namespace T8
section Qb
structure Qb (V:Type) where
 H:SimpleGraph V
 Δ:ℕ
 P:V->Finset (Fin Δ)
 Qj:Bool
 side:V->Bool
 Z5:Qj=true-> ∀u v,H.Adj u v->side u≠side v
variable {V : Type} [Fintype V]
namespace Qb
variable (S : Qb V)
def Sub (E:V->V->Prop) (C:V->Fin S.Δ->Prop):Prop:=
 (∀u v,E u v->S.H.Adj u v/\E v u)/\ ∀v c,C v c->c∈S.P v
def Zb (E:V->V->Prop) (C:V->Fin S.Δ->Prop):Prop:=
 (∀v,(#{w | E v w}:ℕ)= #{c | C v c})/\
 ∀c,if S.Qj=true then
   #{v | S.side v=true/\C v c}= #{v | S.side v=false/\C v c}
  else Even (#{v | C v c})
def Wd (E:V->V->Prop) (C:V->Fin S.Δ->Prop):Prop:=
 ∃f:V->V->Fin S.Δ,(∀u v,E u v->f u v=f v u)/\
  (∀u v w,E u v->E u w->f u v=f u w->v=w)/\
  ∀v c,C v c↔ ∃w,E v w/\f v w=c
def Dg (E:V->V->Prop) (C:V->Fin S.Δ->Prop) (r:ℝ):Prop:=
 (∀v,(#{w | E v w}+ #{c | C v c}:ℝ)<=r)/\
 ∀c,(#{v | C v c}:ℝ)<=r
end Qb
abbrev FV (V:Type) (Δ:ℕ):=(V×Bool)⊕Fin Δ
namespace Qb
variable (S : Qb V)
def Qs (v:V):Prop:=S.Qj=false\/S.side v=true
def QK (v:V):Prop:=S.Qj=false\/S.side v=false
def Qe:FV V S.Δ×FV V S.Δ->Prop
 | (.inl (u,false), .inl (v,true))=>S.H.Adj u v/\S.Qs u/\S.QK v
 | (.inl (v,true), .inr c)=>c∈S.P v/\S.QK v
 | (.inr c, .inl (v,false))=>c∈S.P v/\S.Qs v
 | _=>False
def WA (u v:V):Finset (FV V S.Δ×FV V S.Δ):=
 ({(.inl (u,false), .inl (v,true)),(.inl (v,false), .inl (u,true))}:
  Finset (FV V S.Δ×FV V S.Δ)).filter S.Qe
def WW (v:V) (c:Fin S.Δ):Finset (FV V S.Δ×FV V S.Δ):=
 ({(.inl (v,true), .inr c),(.inr c, .inl (v,false))}:
  Finset (FV V S.Δ×FV V S.Δ)).filter S.Qe
def base:FV V S.Δ×FV V S.Δ->Option (Sym2 V⊕(V×Fin S.Δ))
 | (.inl (u,false), .inl (v,true))=>some (.inl s(u,v))
 | (.inl (v,true), .inr c)=>some (.inr (v,c))
 | (.inr c, .inl (v,false))=>some (.inr (v,c))
 | _=>none
def lift (E:V->V->Prop) (C:V->Fin S.Δ->Prop):FV V S.Δ×FV V S.Δ->Prop
 | (.inl (u,false), .inl (v,true))=>S.Qe (.inl (u,false), .inl (v,true))/\E u v
 | (.inl (v,true), .inr c)=>S.Qe (.inl (v,true), .inr c)/\C v c
 | (.inr c, .inl (v,false))=>S.Qe (.inr c, .inl (v,false))/\C v c
 | _=>False
def Qc (E:V->V->Prop) (C:V->Fin S.Δ->Prop) (x y:FV V S.Δ):Prop:=S.lift E C (x,y)
def JO (A:Finset (FV V S.Δ×FV V S.Δ)):Prop:=
 ∀x,#(A.filter λ a=>a.1=x)= #(A.filter λ a=>a.2=x)
end Qb
section Choice
variable {V : Type} [Fintype V] (S : Qb V)
lemma QiQ (Q:V->V->Prop) (v:V):
  ∑u,∑w,(if u=v then(if Q u w then 1 else 0) else 0)= #{w | Q v w}:=by
 rw[Finset.sum_eq_single v (λ u _ hu=>by simp[hu]) (by simp),card_filter];simp
lemma QiD (Q:V->V->Prop) (v:V):
  ∑u,∑w,(if w=v then(if Q u w then 1 else 0) else 0)= #{u | Q u v}:=by
 rw[sum_comm,Finset.sum_eq_single v (λ u _ hu=>by simp[hu]) (by simp),card_filter];simp
lemma Qgl {Δ:ℕ} (Q:V->Fin Δ->Prop) (v:V):
  ∑u,∑c,(if u=v then(if Q u c then 1 else 0) else 0)= #{c | Q v c}:=by
 rw[Finset.sum_eq_single v (λ u _ hu=>by simp[hu]) (by simp),card_filter];simp
lemma Qgp {Δ:ℕ} (Q:V->Fin Δ->Prop) (c:Fin Δ):
  ∑u,∑c',(if c'=c then(if Q u c' then 1 else 0) else 0)= #{u | Q u c}:=by
 rw[sum_comm,Finset.sum_eq_single c (λ u _ hu=>by simp[hu]) (by simp),card_filter];simp
def QI (v:V) (c:Fin S.Δ) (b:Bool):FV V S.Δ×FV V S.Δ:=
 if b then(Sum.inl (v,true),Sum.inr c) else(Sum.inr c,Sum.inl (v,false))
def QS (E:V->V->Prop) (C:V->Fin S.Δ->Prop) (o:V->V->Bool) (cc:V->Fin S.Δ->Bool):
  Finset (FV V S.Δ×FV V S.Δ):=
 ((univ.filter λ p:V×V=>E p.1 p.2/\o p.1 p.2=true).image
   λ p=>((Sum.inl (p.1,false),Sum.inl (p.2,true)):FV V S.Δ×FV V S.Δ))∪
 ((univ.filter λ p:V×Fin S.Δ=>C p.1 p.2).image
   λ p=>QI S p.1 p.2 (cc p.1 p.2))
lemma ZU (E:V->V->Prop) (C:V->Fin S.Δ->Prop) (o:V->V->Bool)
  (cc:V->Fin S.Δ->Bool) (q:FV V S.Δ×FV V S.Δ->Prop) [DecidablePred q]:
  #((QS S E C o cc).filter q)=
   ∑u,∑w,(if E u w/\o u w=true then
    (if q (Sum.inl (u,false),Sum.inl (w,true)) then 1 else 0) else 0)+
   ∑v,∑c,(if C v c then(if q (QI S v c (cc v c)) then 1 else 0) else 0):=by
 unfold QS
 rw[filter_union,card_union_of_disjoint]
 · rw[filter_image,filter_image,card_image_of_injective,card_image_of_injective]
   · rw[card_filter,card_filter]
     simp only[sum_filter,Fintype.sum_prod_type]
   · intro p q h
     cases hp:cc p.1 p.2<;>cases hq:cc q.1 q.2<;>simp[QI,hp,hq,Prod.ext_iff] at h<;>
      exact Prod.ext (by tauto) (by tauto)
   · intro p q h
     simp[Prod.ext_iff] at h
     exact Prod.ext (by tauto) (by tauto)
 · rw[disjoint_left]
   intro a h1 h2
   simp only[mem_filter,mem_image,mem_univ,true_and] at h1 h2
   obtain⟨⟨p,_,rfl⟩,_⟩:=h1
   obtain⟨⟨p',_,h⟩,_⟩:=h2
   cases hq:cc p'.1 p'.2<;>simp[QI,hq] at h
variable (E : V -> V -> Prop) (C : V -> Fin S.Δ -> Prop) (o : V -> V -> Bool) (cc : V -> Fin S.Δ -> Bool)
lemma Qhq (v:V):
  #((QS S E C o cc).filter λ a=>a.1=Sum.inl (v,false))=
   #{w | E v w/\o v w=true}:=by
 rw[ZU]
 have h1:(∑u,∑w,(if E u w/\o u w=true then
   (if((Sum.inl (u,false),Sum.inl (w,true)):FV V S.Δ×FV V S.Δ).1=Sum.inl (v,false)
    then 1 else 0) else 0))=
   ∑u,∑w,(if u=v then(if E u w/\o u w=true then 1 else 0) else 0):=by
  refine sum_congr rfl λ u _=>sum_congr rfl λ w _=> ?_
  by_cases hu:u=v<;>simp[hu]
 have h2:(∑u,∑c,(if C u c then
   (if(QI S u c (cc u c)).1=Sum.inl (v,false) then 1 else 0) else 0))=0:=by
  refine sum_eq_zero λ u _=>sum_eq_zero λ c _=> ?_
  cases cc u c<;>simp[QI]
 rw[h1,h2,add_zero]
 convert QiQ (λ u w=>E u w/\o u w=true) v
lemma Qi3 (v:V):
  #((QS S E C o cc).filter λ a=>a.2=Sum.inl (v,false))= #{c | C v c/\cc v c=false}:=by
 rw[ZU]
 have h1:(∑u,∑w,(if E u w/\o u w=true then
   (if(((Sum.inl (u,false),Sum.inl (w,true)):FV V S.Δ×FV V S.Δ) |>λ a=>a.2=Sum.inl (v,false)) then 1 else 0) else 0))=0:=by
  refine sum_eq_zero λ u _=>sum_eq_zero λ w _=> ?_
  simp
 have h2:(∑u,∑c,(if C u c then
   (if((QI S u c (cc u c)) |>λ a=>a.2=Sum.inl (v,false)) then 1 else 0) else 0))=
   ∑u,∑c,(if u=v then(if C u c/\cc u c=false then 1 else 0) else 0):=by
  refine sum_congr rfl λ u _=>sum_congr rfl λ c _=> ?_
  by_cases hu:u=v<;>cases hcc:cc u c<;>simp[QI,hu,hcc]
 rw[h1,h2,zero_add]
 convert Qgl (λ u c=>C u c/\cc u c=false) v
lemma QiV (v:V):
  #((QS S E C o cc).filter λ a=>a.2=Sum.inl (v,true))= #{u | E u v/\o u v=true}:=by
 rw[ZU]
 have h1:(∑u,∑w,(if E u w/\o u w=true then
   (if(((Sum.inl (u,false),Sum.inl (w,true)):FV V S.Δ×FV V S.Δ) |>λ a=>a.2=Sum.inl (v,true)) then 1 else 0) else 0))=
   ∑u,∑w,(if w=v then(if E u w/\o u w=true then 1 else 0) else 0):=by
  refine sum_congr rfl λ u _=>sum_congr rfl λ w _=> ?_
  by_cases hu:w=v<;>simp[hu]
 have h2:(∑u,∑c,(if C u c then
   (if((QI S u c (cc u c)) |>λ a=>a.2=Sum.inl (v,true)) then 1 else 0) else 0))=0:=by
  refine sum_eq_zero λ u _=>sum_eq_zero λ c _=> ?_
  cases cc u c<;>simp[QI]
 rw[h1,h2,add_zero]
 convert QiD (λ u w=>E u w/\o u w=true) v
lemma Qis (v:V):
  #((QS S E C o cc).filter λ a=>a.1=Sum.inl (v,true))= #{c | C v c/\cc v c=true}:=by
 rw[ZU]
 have h1:(∑u,∑w,(if E u w/\o u w=true then
   (if(((Sum.inl (u,false),Sum.inl (w,true)):FV V S.Δ×FV V S.Δ) |>λ a=>a.1=Sum.inl (v,true)) then 1 else 0) else 0))=0:=by
  refine sum_eq_zero λ u _=>sum_eq_zero λ w _=> ?_
  simp
 have h2:(∑u,∑c,(if C u c then
   (if((QI S u c (cc u c)) |>λ a=>a.1=Sum.inl (v,true)) then 1 else 0) else 0))=
   ∑u,∑c,(if u=v then(if C u c/\cc u c=true then 1 else 0) else 0):=by
  refine sum_congr rfl λ u _=>sum_congr rfl λ c _=> ?_
  by_cases hu:u=v<;>cases hcc:cc u c<;>simp[QI,hu,hcc]
 rw[h1,h2,zero_add]
 convert Qgl (λ u c=>C u c/\cc u c=true) v
lemma Qjg (k:Fin S.Δ):
  #((QS S E C o cc).filter λ a=>a.2=Sum.inr k)= #{u | C u k/\cc u k=true}:=by
 rw[ZU]
 have h1:(∑u,∑w,(if E u w/\o u w=true then
   (if(((Sum.inl (u,false),Sum.inl (w,true)):FV V S.Δ×FV V S.Δ) |>λ a=>a.2=Sum.inr k) then 1 else 0) else 0))=0:=by
  refine sum_eq_zero λ u _=>sum_eq_zero λ w _=> ?_
  simp
 have h2:(∑u,∑c,(if C u c then
   (if((QI S u c (cc u c)) |>λ a=>a.2=Sum.inr k) then 1 else 0) else 0))=
   ∑u,∑c,(if c=k then(if C u c/\cc u c=true then 1 else 0) else 0):=by
  refine sum_congr rfl λ u _=>sum_congr rfl λ c _=> ?_
  by_cases hu:c=k<;>cases hcc:cc u c<;>simp[QI,hu,hcc]
 rw[h1,h2,zero_add]
 convert Qgp (λ u c=>C u c/\cc u c=true) k
lemma QiZ (k:Fin S.Δ):
  #((QS S E C o cc).filter λ a=>a.1=Sum.inr k)= #{u | C u k/\cc u k=false}:=by
 rw[ZU]
 have h1:(∑u,∑w,(if E u w/\o u w=true then
   (if(((Sum.inl (u,false),Sum.inl (w,true)):FV V S.Δ×FV V S.Δ) |>λ a=>a.1=Sum.inr k) then 1 else 0) else 0))=0:=by
  refine sum_eq_zero λ u _=>sum_eq_zero λ w _=> ?_
  simp
 have h2:(∑u,∑c,(if C u c then
   (if((QI S u c (cc u c)) |>λ a=>a.1=Sum.inr k) then 1 else 0) else 0))=
   ∑u,∑c,(if c=k then(if C u c/\cc u c=false then 1 else 0) else 0):=by
  refine sum_congr rfl λ u _=>sum_congr rfl λ c _=> ?_
  by_cases hu:c=k<;>cases hcc:cc u c<;>simp[QI,hu,hcc]
 rw[h1,h2,zero_add]
 convert Qgp (λ u c=>C u c/\cc u c=false) k
lemma WS (a:FV V S.Δ×FV V S.Δ):
  a∈QS S E C o cc↔
   (∃u w,E u w/\o u w=true/\a=(Sum.inl (u,false),Sum.inl (w,true)))\/
   (∃v c,C v c/\a=QI S v c (cc v c)):=by
 unfold QS
 simp only[mem_union,mem_image,mem_filter,mem_univ,true_and,Prod.exists]
 constructor
 · rintro(⟨u,w,h,rfl⟩ | ⟨v,c,h,rfl⟩)
   ·exact Or.inl ⟨u,w,h.1,h.2,rfl⟩
   ·exact Or.inr ⟨v,c,h,rfl⟩
 · rintro(⟨u,w,h1,h2,rfl⟩ | ⟨v,c,h,rfl⟩)
   ·exact Or.inl ⟨u,w,⟨h1,h2⟩,rfl⟩
   ·exact Or.inr ⟨v,c,h,rfl⟩
lemma ZX (u w:V):
  (Sum.inl (u,false),Sum.inl (w,true))∈QS S E C o cc↔E u w/\o u w=true:=by
 rw[WS]
 constructor
 · rintro(⟨u',w',hE,ho,h⟩ | ⟨v,c,hc,h⟩)
   · simp only[Prod.mk.injEq,Sum.inl.injEq,and_true] at h
     obtain⟨⟨rfl,-⟩,⟨rfl,-⟩⟩:=h
     exact⟨hE,ho⟩
   ·cases hcc:cc v c<;>simp[QI,hcc] at h
 · rintro⟨hE,ho⟩
   exact Or.inl ⟨u,w,hE,ho,rfl⟩
lemma Wx (v:V) (c:Fin S.Δ) (b:Bool):
  QI S v c b∈QS S E C o cc↔C v c/\cc v c=b:=by
 rw[WS]
 constructor
 · rintro(⟨u',w',hE,ho,h⟩ | ⟨v',c',hc,h⟩)
   ·cases b<;>simp[QI] at h
   · cases hb:b<;>cases hb':cc v' c'<;>simp[QI,hb,hb',Prod.ext_iff] at h<;>
      (obtain⟨rfl,rfl⟩:=h;exact⟨hc,hb'⟩)
 · rintro⟨hc,hb⟩
   exact Or.inr ⟨v,c,hc,by rw[hb]⟩
theorem JD (hS:S.Sub E C)
  (h1: ∀u v,E u v->o u v= !o v u)
  (h2: ∀v,#{w | E v w/\o v w=true}=
   #{c | C v c/\cc v c=false})
  (h3: ∀v,#{w | E v w/\o v w=false}=
   #{c | C v c/\cc v c=true})
  (h4: ∀c,#{v | C v c/\cc v c=true}=
   #{v | C v c/\cc v c=false})
  (hA: ∀u v,E u v->o u v=true->S.Qs u/\S.QK v)
  (hB: ∀v c,C v c->(cc v c=true->S.QK v)/\(cc v c=false->S.Qs v)):
  ∃A:Finset (FV V S.Δ×FV V S.Δ),S.JO A/\(∀a∈A,S.lift E C a)/\
   (∀u v,E u v-> #(S.WA u v∩A)=1)/\
   (∀v c,C v c-> #(S.WW v c∩A)=1):=by
 have hlift: ∀a∈QS S E C o cc,S.lift E C a:=by
  intro a ha;rw[WS] at ha;rcases ha with⟨u,w,hE,ho,rfl⟩ | ⟨v,c,hc,rfl⟩
  · obtain⟨hu,hw⟩:=hA u w hE ho
    exact⟨⟨(hS.1 u w hE).1,hu,hw⟩,hE⟩
  · cases hcc:cc v c
    · have:=(hB v c hc).2 hcc
      simp only[QI,hcc,Bool.false_eq_true,if_false,Qb.lift]
      exact⟨⟨hS.2 v c hc,this⟩,hc⟩
    · have:=(hB v c hc).1 hcc
      simp only[QI,hcc,if_true,Qb.lift]
      exact⟨⟨hS.2 v c hc,this⟩,hc⟩
 have hArc: ∀a∈QS S E C o cc,S.Qe a:=by
  intro a ha;rw[WS] at ha;rcases ha with⟨u,w,hE,ho,rfl⟩ | ⟨v,c,hc,rfl⟩
  · obtain⟨hu,hw⟩:=hA u w hE ho
    exact⟨(hS.1 u w hE).1,hu,hw⟩
  · cases hcc:cc v c
    · have:=(hB v c hc).2 hcc
      simp only[QI,hcc,Bool.false_eq_true,if_false]
      exact⟨hS.2 v c hc,this⟩
    · have:=(hB v c hc).1 hcc
      simp only[QI,hcc,if_true]
      exact⟨hS.2 v c hc,this⟩
 refine⟨QS S E C o cc, ?_,hlift, ?_, ?_⟩
 · rintro(⟨v,_ | _⟩ | c)
   ·convert(Qhq S E C o cc v).trans ((h2 v).trans (Qi3 S E C o cc v).symm) using 2
   · have e: #{w | E v w/\o v w=false}=
       #{u | E u v/\o u v=true}:=by
      congr 1
      ext u
      simp only[mem_filter,mem_univ,true_and]
      constructor
      · rintro⟨hE,ho⟩
        refine⟨(hS.1 _ _ hE).2, ?_⟩
        have:=h1 u v ((hS.1 _ _ hE).2)
        rw[ho] at this;simpa using this
      · rintro⟨hE,ho⟩
        refine⟨(hS.1 _ _ hE).2, ?_⟩
        have:=h1 v u ((hS.1 _ _ hE).2)
        rw[ho] at this;simpa using this
     convert(Qis S E C o cc v).trans ((h3 v).symm.trans (e.trans (QiV S E C o cc v).symm)) using 2
   ·convert(QiZ S E C o cc c).trans ((h4 c).symm.trans (Qjg S E C o cc c).symm) using 2
 · intro u v hE
   rw[card_eq_one]
   cases hov:o u v
   · have hvu:o v u=true:=by
      have:=h1 v u (hS.1 _ _ hE).2;rw[hov] at this;simpa using this
     refine⟨(Sum.inl (v,false),Sum.inl (u,true)), ?_⟩;ext a;simp only[Qb.WA,mem_inter,mem_filter,mem_insert,mem_singleton];constructor
     · rintro⟨⟨(rfl | rfl),_⟩,ha⟩
       ·rw[ZX] at ha;simp[hov] at ha
       ·rfl
     · rintro rfl
       have hc2:((Sum.inl (v,false),Sum.inl (u,true)):FV V S.Δ×FV V S.Δ)∈
         QS S E C o cc:=(ZX S E C o cc v u).2 ⟨(hS.1 _ _ hE).2,hvu⟩
       exact⟨⟨Or.inr rfl,hArc _ hc2⟩,hc2⟩
   · refine⟨(Sum.inl (u,false),Sum.inl (v,true)), ?_⟩
     ext a
     simp only[Qb.WA,mem_inter,mem_filter,mem_insert,mem_singleton]
     constructor
     · rintro⟨⟨(rfl | rfl),_⟩,ha⟩
       ·rfl
       · rw[ZX] at ha
         have:=h1 v u (hS.1 _ _ hE).2
         rw[hov] at this
         simp[ha.2] at this
     · rintro rfl
       have hc1:((Sum.inl (u,false),Sum.inl (v,true)):FV V S.Δ×FV V S.Δ)∈
         QS S E C o cc:=(ZX S E C o cc u v).2 ⟨hE,hov⟩
       exact⟨⟨Or.inl rfl,hArc _ hc1⟩,hc1⟩
 · intro v c hc
   rw[card_eq_one]
   refine⟨QI S v c (cc v c), ?_⟩
   ext a
   simp only[Qb.WW,mem_inter,mem_filter,mem_insert,mem_singleton]
   constructor
   · rintro⟨⟨(rfl | rfl),_⟩,ha⟩
     · have:QI S v c true∈QS S E C o cc:=by simpa[QI] using ha
       rw[Wx] at this
       rw[this.2];simp[QI]
     · have:QI S v c false∈QS S E C o cc:=by simpa[QI] using ha
       rw[Wx] at this
       rw[this.2];simp[QI]
   · rintro rfl
     have hm:QI S v c (cc v c)∈QS S E C o cc:=(Wx S E C o cc v c _).2 ⟨hc,rfl⟩
     refine⟨⟨?_,hArc _ hm⟩,hm⟩
     cases cc v c<;>simp[QI]
end Choice
lemma Qfd {V:Type} [Fintype V] {Δ:ℕ} (E:V->V->Prop) (C:V->Fin Δ->Prop)
  (h: ∀v,#{w | E v w}= #{c | C v c}):
  ∃ρ:V->Fin Δ->V,(∀v c,C v c->E v (ρ v c))/\
   ∀v w,E v w-> ∃! c,C v c/\ρ v c=w:=by
 have hσ: ∀v,∃σ:{w//E v w} ≃{c//C v c},True:=λ v=>
  ⟨Fintype.equivOfCardEq (by rw[Fintype.card_subtype,Fintype.card_subtype];exact h v),trivial⟩
 choose σ _ using hσ
 refine⟨λ v c=>if hc:C v c then((σ v).symm ⟨c,hc⟩).1 else v, ?_, ?_⟩
 · intro v c hc
   simp only[hc,dif_pos]
   exact((σ v).symm ⟨c,hc⟩).2
 · intro v w hw
   refine⟨((σ v) ⟨w,hw⟩).1,⟨((σ v) ⟨w,hw⟩).2, ?_⟩, ?_⟩
   ·simp[((σ v) ⟨w,hw⟩).2]
   · rintro c ⟨hc,hρ⟩
     simp only[hc,dif_pos] at hρ
     have:(σ v).symm ⟨c,hc⟩=⟨w,hw⟩:=Subtype.ext hρ
     have:=congrArg (σ v) this
     simp at this
     exact congrArg Subtype.val this
theorem QgB (S:Qb V) (E:V->V->Prop) (C:V->Fin S.Δ->Prop)
  (hS:S.Sub E C) (hB:S.Zb E C):
  ∃A:Finset (FV V S.Δ×FV V S.Δ),S.JO A/\
   (∀a∈A,S.lift E C a)/\
   (∀u v,E u v-> #(S.WA u v∩A)=1)/\
   (∀v c,C v c-> #(S.WW v c∩A)=1):=by
 by_cases hb:S.Qj=true
 · have hadj: ∀u v,E u v->S.side u≠S.side v:=λ u v h=>
    S.Z5 hb u v (hS.1 u v h).1
   have hB2:=hB.2
   simp only[hb,if_true] at hB2
   refine JD S E C (λ u v=>decide (S.side u=true))
    (λ v c=>decide (S.side v=false)) hS ?_ ?_ ?_ ?_ ?_ ?_
   · intro u v h
     have:=hadj u v h
     cases hu:S.side u<;>cases hv:S.side v<;>simp_all
   · intro v
     by_cases hsv:S.side v=true
     ·simpa[hsv] using hB.1 v
     ·simp[hsv]
   · intro v
     by_cases hsv:S.side v=false
     ·simpa[hsv] using hB.1 v
     · have:S.side v=true:=by simpa using hsv
       simp[hsv,this]
   · intro c
     have h:=hB2 c
     have e1:(univ.filter λ v=>C v c/\decide (S.side v=false)=true)=
       univ.filter λ v=>S.side v=false/\C v c:=by
      ext x;simp[and_comm]
     have e2:(univ.filter λ v=>C v c/\decide (S.side v=false)=false)=
       univ.filter λ v=>S.side v=true/\C v c:=by
      ext x;cases hx:S.side x<;>simp[hx,and_comm]
     rw[e1,e2];exact h.symm
   · intro u v hE ho
     simp only[decide_eq_true_eq] at ho
     refine⟨Or.inr ho,Or.inr ?_⟩
     have:=hadj u v hE
     cases hv:S.side v
     ·rfl
     ·exact absurd (ho.trans hv.symm) this
   · intro v c hc
     constructor
     ·intro h;exact Or.inr (by simpa using h)
     ·intro h;exact Or.inr (by cases hv:S.side v<;>simp_all)
 · have hb':S.Qj=false:=by simpa using hb
   obtain⟨ρ,hρ,hρu⟩:=Qfd E C hB.1
   have hB2: ∀c,Even #{v | C v c}:=λ c=>by
    have:=hB.2 c;rwa[if_neg hb] at this
   obtain⟨o,cc,ho1,ho2,ho3⟩:=Qes E C (λ v=>(Fintype.equivFin V v:ℕ))
    (λ a b h=>(Fintype.equivFin V).injective (Fin.ext h)) (λ u v h=>(hS.1 u v h).2)
    (λ v h=>SimpleGraph.irrefl _ (hS.1 v v h).1) ρ hρ hρu hB2
   have hport: ∀(b:Bool) (v:V),#{w | E v w/\o v w=b}=
     #{c | C v c/\cc v c= !b}:=by
    intro b v
    symm
    refine card_bij (λ c _=>ρ v c) ?_ ?_ ?_
    · intro c hc
      simp only[mem_filter,mem_univ,true_and] at hc⊢
      refine⟨hρ v c hc.1, ?_⟩
      have:=ho2 v c hc.1
      obtain⟨-,hcb⟩:=hc
      cases b<;>cases h1:o v (ρ v c)<;>cases h2:cc v c<;>simp[h1,h2] at this hcb⊢
    · intro c hc c' hc' h
      simp only[mem_filter,mem_univ,true_and] at hc hc'
      obtain⟨c0,-,hu⟩:=hρu v (ρ v c) (hρ v c hc.1)
      exact(hu c ⟨hc.1,rfl⟩).trans (hu c' ⟨hc'.1,h.symm⟩).symm
    · intro w hw
      simp only[mem_filter,mem_univ,true_and] at hw
      obtain⟨c,⟨hc,hcw⟩,-⟩:=hρu v w hw.1
      refine⟨c, ?_,hcw⟩
      simp only[mem_filter,mem_univ,true_and]
      refine⟨hc, ?_⟩
      have:=ho2 v c hc
      rw[hcw] at this
      cases b<;>cases h1:cc v c<;>cases h2:o v w<;>simp[h1,h2] at this hw⊢
   refine JD S E C o cc hS ho1 ?_ ?_ ?_ ?_ ?_
   ·intro v;simpa using hport true v
   ·intro v;simpa using hport false v
   ·intro c;exact ho3 c
   ·intro u v _ _;exact⟨Or.inl hb',Or.inl hb'⟩
   ·intro v c _;exact⟨λ _=>Or.inl hb',λ _=>Or.inl hb'⟩
namespace Qb
variable (S : Qb V)
def ZC:FV V S.Δ×FV V S.Δ->Finset V
 | (.inl (u,false), .inl (v,true))=>{u,v}
 | _=>∅
def Qm {D:FV V S.Δ->FV V S.Δ->Prop} (c:Qg (FV V S.Δ) D)
  (tr:Fin c.nR->List (FV V S.Δ×FV V S.Δ)) (f:Fin c.nF):
  Finset (FV V S.Δ×FV V S.Δ):=
 (c.mem f).biUnion λ a=>match a with
  | .inl p=>{p.1}
  | .inr r=>(tr r).toFinset
def Zr {D:FV V S.Δ->FV V S.Δ->Prop} (c:Qg (FV V S.Δ) D)
  (tr:Fin c.nR->List (FV V S.Δ×FV V S.Δ)) (u v:V):Prop:=
 ∃r,∃a∈tr r,S.base a=some (Sum.inl s(u,v))
def QH {D:FV V S.Δ->FV V S.Δ->Prop} (c:Qg (FV V S.Δ) D)
  (tr:Fin c.nR->List (FV V S.Δ×FV V S.Δ)) (v:V) (k:Fin S.Δ):Prop:=
 ∃r,∃a∈tr r,S.base a=some (Sum.inr (v,k))
end Qb
section T6
variable {V : Type} [Fintype V]
def el {Δ:ℕ}:FV V Δ->V⊕Fin Δ
 | .inl (v,_)=> .inl v
 | .inr c=> .inr c
def cls {Δ:ℕ}:FV V Δ->ℕ
 | .inl (_,false)=>0
 | .inl (_,true)=>1
 | .inr _=>2
def ep {Δ:ℕ} (a:FV V Δ×FV V Δ):Sym2 (V⊕Fin Δ):=s(el a.1,el a.2)
namespace Qb
variable (S : Qb V)
def Valid:FV V S.Δ->Prop
 | .inl (v,false)=>S.Qs v
 | .inl (v,true)=>S.QK v
 | .inr _=>True
lemma Q2 {a b:FV V S.Δ} (h:S.Qe (a,b)):
  cls b=(cls a+1) % 3/\S.Valid a/\S.Valid b:=by
 rcases a with⟨u,(_ | _)⟩ | c<;>rcases b with⟨v,(_ | _)⟩ | d<;>
  simp_all[Qb.Qe,cls,Qb.Valid,Qb.Qs,Qb.QK]
lemma QdF {a a':FV V S.Δ×FV V S.Δ} (h:S.Qe a) (h':S.Qe a'):
  S.base a=S.base a'↔ep a=ep a':=by
 rcases a with⟨(⟨u,(_ | _)⟩ | c),(⟨v,(_ | _)⟩ | d)⟩<;>
 rcases a' with⟨(⟨u',(_ | _)⟩ | c'),(⟨v',(_ | _)⟩ | d')⟩<;>
  simp_all[Qb.Qe,Qb.base,ep,el,Sym2.eq_iff,eq_comm,or_comm]<;>aesop
end Qb
namespace Qb
variable (S : Qb V)
lemma WR {u v:V} (h:S.H.Adj u v) (hu:S.Qs u):S.QK v:=by
 unfold Qb.Qs at hu;unfold Qb.QK;rcases hu with hu | hu
 ·exact Or.inl hu
 · by_cases hb:S.Qj=true
   · right
     have:=S.Z5 hb u v h
     rw[hu] at this
     simpa[Bool.not_eq_true] using this.symm
   ·left;simpa using hb
lemma Qbu {u v:V} (h:S.H.Adj u v) (hv:S.QK v):S.Qs u:=by
 unfold Qb.QK at hv;unfold Qb.Qs;rcases hv with hv | hv
 ·exact Or.inl hv
 · by_cases hb:S.Qj=true
   · right
     have:=S.Z5 hb u v h
     rw[hv] at this
     simpa[Bool.not_eq_true] using this
   ·left;simpa using hb
lemma JL (u:V):(#{v | S.H.Adj u v}:ℕ)=S.H.degree u:=by
 rw[<-SimpleGraph.card_neighborFinset_eq_degree];congr 1;ext;simp
end Qb
section QiS
variable {Δ : ℕ}
def Zt (e0:V⊕Fin Δ) (a:FV V Δ×FV V Δ):V⊕Fin Δ:=
 if el a.1=e0 then el a.2 else el a.1
lemma Qc5 {e0 e':V⊕Fin Δ} {a:FV V Δ×FV V Δ} (h:ep a=s(e0,e')):Zt e0 a=e':=by
 unfold ep at h;rw[Sym2.eq_iff] at h;unfold Zt;rcases h with⟨h1,h2⟩ | ⟨h1,h2⟩
 ·simp[h1,h2]
 · by_cases h3:el a.1=e0
   ·rw[if_pos h3,h2,<-h3,h1]
   ·rw[if_neg h3];exact h1
lemma QaW {e0 e':V⊕Fin Δ} {a:FV V Δ×FV V Δ} (h:ep a=s(e0,e')):
  e0=el a.1\/e0=el a.2:=by
 unfold ep at h
 rw[Sym2.eq_iff] at h
 rcases h with⟨h1,h2⟩ | ⟨h1,h2⟩
 ·exact Or.inl h1.symm
 ·exact Or.inr h2.symm
lemma QgO (Ub:Finset (FV V Δ×FV V Δ)) (e0:V⊕Fin Δ):
  #((Ub.filter λ a=>e0=el a.1\/e0=el a.2).image (Zt e0))<=
   #(Ub.filter λ a=>e0=el a.1\/e0=el a.2):=card_image_le
end QiS
section Qeq
variable (S : Qb V)
def QbL (Fb:Finset (V⊕Fin S.Δ)) (Ub:Finset (FV V S.Δ×FV V S.Δ))
  (Lf:FV V S.Δ×FV V S.Δ->Prop) (s t:FV V S.Δ) (z:ℕ->FV V S.Δ) (j:ℕ):Prop:=
 (∀i<j,S.Qe (z i,z (i+1))/\ ¬Lf (z i,z (i+1))/\ ∀a∈Ub,ep a≠ep (z i,z (i+1)))/\
 (∀i,0< i->i<=j->el (z i)∉Fb/\el (z i)≠el s/\el (z i)≠el t)/\
 (∀i k,0< i->i<k->k<=j->el (z i)≠el (z k))
variable {S}
variable {b η : ℝ} {Fb : Finset (V ⊕ Fin S.Δ)} {Ub : Finset (FV V S.Δ × FV V S.Δ)}
 {Lf:FV V S.Δ×FV V S.Δ->Prop} {B cap:ℝ}
lemma Qc0 {zp:ℕ->FV V S.Δ} {s t:FV V S.Δ} {j:ℕ}
  (hP:QbL S Fb Ub Lf s t zp j) (hz0:zp 0=s) (z':FV V S.Δ)
  (h1:S.Qe (zp j,z')) (h2: ¬Lf (zp j,z')) (h3: ∀a∈Ub,ep a≠ep (zp j,z'))
  (h4:el z'∉Fb) (h5:el z'≠el t) (h6: ∀i≤j,el z'≠el (zp i)):
  QbL S Fb Ub Lf s t (λ i=>if i=j+1 then z' else zp i) (j+1):=by
 obtain⟨hA,hB,hC⟩:=hP
 refine⟨?_, ?_, ?_⟩
 · intro i hi
   by_cases hij:i<j
   · have e1:i≠j+1:=by omega
     have e2:i+1≠j+1:=by omega
     simp only[e1,e2,if_false]
     exact hA i hij
   · have:i=j:=by omega
     subst this
     simp only[show i≠i+1 by omega,if_false,if_true]
     exact⟨h1,h2,h3⟩
 · intro i hi hij
   by_cases hij':i<=j
   · have e1:i≠j+1:=by omega
     simp only[e1,if_false]
     exact hB i hi hij'
   · have:i=j+1:=by omega
     subst this
     simp only[if_true]
     refine⟨h4, ?_,h5⟩
     rw[<-hz0];exact h6 0 (by omega)
 · intro i k hi hik hk
   by_cases hkj:k<=j
   · have e1:i≠j+1:=by omega
     have e2:k≠j+1:=by omega
     simp only[e1,e2,if_false]
     exact hC i k hi hik hkj
   · have:k=j+1:=by omega
     subst this
     have e1:i≠i+0+1:=by omega
     have e1:i≠j+1:=by omega
     simp only[e1,if_false,if_true]
     exact λ h=>h6 i (by omega) h.symm
lemma Qem {z z2:ℕ->FV V S.Δ} {s t:FV V S.Δ} {j:ℕ} (h: ∀i≤j,z i=z2 i)
  (hP:QbL S Fb Ub Lf s t z j):QbL S Fb Ub Lf s t z2 j:=by
 obtain⟨hA,hB,hC⟩:=hP
 refine⟨?_, ?_, ?_⟩
 · intro i hi
   rw[<-h i (by omega),<-h (i+1) (by omega)];exact hA i hi
 · intro i hi hij
   rw[<-h i hij];exact hB i hi hij
 · intro i k hi hik hk
   rw[<-h i (by omega),<-h k hk];exact hC i k hi hik hk
lemma Zm {Δ:ℕ} (z:FV V Δ):cls z<3:=by
 rcases z with⟨u,(_ | _)⟩ | c<;>simp[cls]
def ZV {Δ:ℕ} (s t:FV V Δ):ℕ:=3+(cls t+3-cls s) % 3
end Qeq
section MM6
variable {S : Qb V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : Qg (FV V S.Δ) (S.Qc E C')} {ι : Fin c.nW -> Fin S.Δ}
variable {m : ℕ} {β C : ℝ} {μ : ℕ}
lemma Q7 {a:FV V S.Δ×FV V S.Δ} (h:S.lift E C' a):S.Qe a:=by
 rcases a with⟨(⟨u,(_ | _)⟩ | d),(⟨v,(_ | _)⟩ | e)⟩<;>simp_all[Qb.lift]
end MM6
end T6
end Qb
end T8
end
end Qa.Qd
end
section
namespace Qa.Qd
open Finset
open scoped Classical
noncomputable section
namespace T8
section Qb
variable {V : Type} [Fintype V]
section T7
variable {V : Type} [Fintype V]
lemma Qdf (S:Qb V) (Je:V->V->Prop) (Jc:V->Fin S.Δ->Prop) (hB:S.Zb Je Jc)
  (hM: ∀u v w,Je u v->Je u w->v=w):
  (∀v c c',Jc v c->Jc v c'->c=c')/\(∀u v,Je u v-> ∃c,Jc u c):=by
 have h1:=hB.1
 constructor
 · intro v c c' hc hc'
   have hle: #{w | Je v w}<=1:=by
    rw[Finset.card_le_one];intro a ha b hb;simp only[mem_filter,mem_univ,true_and] at ha hb;exact hM v a b ha hb
   have h2: #{c | Jc v c}<=1:=(h1 v)▸hle
   rw[Finset.card_le_one] at h2
   exact h2 c (by simpa using hc) c' (by simpa using hc')
 · intro u v h
   have hpos:0< #{w | Je u w}:=Finset.card_pos.2 ⟨v,by simpa using h⟩
   rw[h1 u] at hpos
   obtain⟨c,hc⟩:=Finset.card_pos.1 hpos
   exact⟨c,by simpa using hc⟩
lemma Jq {α:Type} [DecidableEq α] (X:Finset α) (x y:α) (hx:x∈X) (hy:y∈X)
  (hxy:x≠y) (p:α->Prop) [DecidablePred p]:
  #(((X.erase x).erase y).filter p)+(if p x then 1 else 0)+(if p y then 1 else 0)=
   #(X.filter p):=by
 rw[Finset.filter_erase,Finset.filter_erase]
 by_cases h1:p x<;>by_cases h2:p y
 · rw[Finset.card_erase_of_mem (by simp[h2,hy,hxy.symm]),
    Finset.card_erase_of_mem (by simp[h1,hx])]
   have:0< #(X.filter p):=Finset.card_pos.2 ⟨x,by simp[h1,hx]⟩
   have:1< #(X.filter p):=by
    by_contra hc;have: #(X.filter p)<=1:=by omega
    rw[Finset.card_le_one] at this;exact hxy (this x (by simp[h1,hx]) y (by simp[h2,hy]))
   simp[h1,h2];omega
 · rw[Finset.erase_eq_of_notMem (by simp[h2]),Finset.card_erase_of_mem (by simp[h1,hx])]
   have:0< #(X.filter p):=Finset.card_pos.2 ⟨x,by simp[h1,hx]⟩
   simp[h1,h2];omega
 · rw[Finset.erase_eq_of_notMem (show x∉X.filter p by simp[h1])]
   rw[Finset.card_erase_of_mem (by simp[h2,hy])]
   have:0< #(X.filter p):=Finset.card_pos.2 ⟨y,by simp[h2,hy]⟩
   simp[h1,h2];omega
 · rw[Finset.erase_eq_of_notMem (show x∉X.filter p by simp[h1]),
    Finset.erase_eq_of_notMem (show y∉X.filter p by simp[h2])]
   simp[h1,h2]
lemma Qb0 (S:Qb V) (col:V->Fin S.Δ):
  ∀(n:ℕ) (X:Finset V),#X=n->
  (∀c,if S.Qj=true then #(X.filter λ v=>S.side v=true/\col v=c)=
    #(X.filter λ v=>S.side v=false/\col v=c)
   else Even #(X.filter λ v=>col v=c))->
  ∃π:V->V,∀x∈X,π x∈X/\π x≠x/\π (π x)=x/\col (π x)=col x/\
   (S.Qj=true->S.side (π x)≠S.side x):=by
 intro n
 induction n using Nat.strong_induction_on with
 | _ n ih=>
 intro X hn hbal
 by_cases hX:X=∅
 ·exact⟨id,by simp[hX]⟩
 obtain⟨x,hx⟩:=Finset.nonempty_iff_ne_empty.2 hX
 have hy: ∃y∈X,y≠x/\col y=col x/\(S.Qj=true->S.side y≠S.side x):=by
  have hb:=hbal (col x);by_cases hbip:S.Qj=true
  · simp only[hbip,if_true] at hb
    cases hs:S.side x
    · have:0< #(X.filter λ v=>S.side v=false/\col v=col x):=
       Finset.card_pos.2 ⟨x,by simp[hx,hs]⟩
      rw[<-hb] at this
      obtain⟨y,hy⟩:=Finset.card_pos.1 this
      simp only[mem_filter] at hy
      refine⟨y,hy.1, ?_,hy.2.2, ?_⟩
      ·rintro rfl;simp[hs] at hy
      ·intro _;rw[hy.2.1];simp
    · have:0< #(X.filter λ v=>S.side v=true/\col v=col x):=
       Finset.card_pos.2 ⟨x,by simp[hx,hs]⟩
      rw[hb] at this
      obtain⟨y,hy⟩:=Finset.card_pos.1 this
      simp only[mem_filter] at hy
      refine⟨y,hy.1, ?_,hy.2.2, ?_⟩
      ·rintro rfl;simp[hs] at hy
      ·intro _;rw[hy.2.1];simp
  · simp only[hbip,Bool.false_eq_true,if_false] at hb
    have hpos:0< #(X.filter λ v=>col v=col x):=Finset.card_pos.2 ⟨x,by simp[hx]⟩
    have h2:1< #(X.filter λ v=>col v=col x):=by
     obtain⟨k,hk⟩:=hb;omega
    obtain⟨y,hy,hyx⟩:=Finset.exists_mem_ne h2 x
    simp only[mem_filter] at hy
    exact⟨y,hy.1,hyx,hy.2,λ h=>absurd h hbip⟩
 obtain⟨y,hyX,hyx,hcy,hsy⟩:=hy
 set X':=(X.erase x).erase y with hX'
 have hcard: #X'+2=n:=by
  rw[hX',Finset.card_erase_of_mem (by simp[hyx,hyX]),Finset.card_erase_of_mem hx]
  have:1< #X:=by
   by_contra hc;have: #X<=1:=by omega
   rw[Finset.card_le_one] at this;exact hyx (this y hyX x hx)
  omega
 have hbal': ∀c,if S.Qj=true then #(X'.filter λ v=>S.side v=true/\col v=c)=
    #(X'.filter λ v=>S.side v=false/\col v=c)
   else Even #(X'.filter λ v=>col v=c):=by
  intro c
  have hb:=hbal c
  by_cases hbip:S.Qj=true
  · simp only[hbip,if_true] at hb⊢
    have e1:=Jq X x y hx hyX hyx.symm (λ v=>S.side v=true/\col v=c)
    have e2:=Jq X x y hx hyX hyx.symm (λ v=>S.side v=false/\col v=c)
    have hs:=hsy hbip
    cases h1:S.side x<;>cases h2:S.side y<;>simp_all<;>omega
  · simp only[hbip,Bool.false_eq_true,if_false] at hb⊢
    have e1:=Jq X x y hx hyX hyx.symm (λ v=>col v=c)
    by_cases hc:col x=c
    · have hc2:col y=c:=hcy▸hc
      have e1': #(X'.filter λ v=>col v=c)+2= #(X.filter λ v=>col v=c):=by
       simpa[hc,hc2] using e1
      obtain⟨k,hk⟩:=hb
      exact⟨k-1,by omega⟩
    · have hc2: ¬col y=c:=by rw[hcy];exact hc
      have e1': #(X'.filter λ v=>col v=c)= #(X.filter λ v=>col v=c):=by
       simpa[hc,hc2] using e1
      rw[e1'];exact hb
 obtain⟨π',hπ'⟩:=ih #X' (by omega) X' rfl hbal'
 refine⟨λ z=>if z=x then y else if z=y then x else π' z, ?_⟩
 intro z hz
 by_cases hzx:z=x
 · subst hzx
   simp only[if_true,hyx,if_false,ite_true]
   refine⟨hyX,hyx,by simp[hyx],hcy,hsy⟩
 by_cases hzy:z=y
 · subst hzy
   simp only[hzx,if_false,if_true,ite_true]
   refine⟨hx,hyx.symm,by simp[hyx],hcy.symm,λ h=>(hsy h).symm⟩
 have hz':z∈X':=by simp[hX',hzx,hzy,hz]
 obtain⟨h1,h2,h3,h4,h5⟩:=hπ' z hz'
 have h1':π' z∈X:=by simp[hX'] at h1;exact h1.2.2
 have hnx:π' z≠x:=by simp[hX'] at h1;exact h1.2.1
 have hny:π' z≠y:=by simp[hX'] at h1;exact h1.1
 simp only[hzx,hzy,if_false,hnx,hny]
 exact⟨h1',h2,h3,h4,h5⟩
section QcY
variable (S : Qb V) (L : ℕ) (F : Finset V) (Q : V -> ℕ -> V) (col : V -> Fin S.Δ) (c0 : Fin S.Δ)
def Zy (u v:V):Prop:=
 ∃x∈F,∃i<L,(u=Q x i/\v=Q x (i+1))\/(u=Q x (i+1)/\v=Q x i)
def Zu (v:V) (c:Fin S.Δ):Prop:=
 ∃x∈F,∃i≤L,v=Q x i/\(c=c0\/(0< i/\i<L/\c=col x))
structure QX:Prop where
 inj: ∀x∈F,∀y∈F,∀i≤L,∀k≤L,Q x i=Q y k->x=y/\i=k
 adj: ∀x∈F,∀i<L,S.H.Adj (Q x i) (Q x (i+1))
 QhI: ∀x∈F,∀i≤L,c0∈S.P (Q x i)
 Qh7: ∀x∈F,∀i,0< i->i<L->col x∈S.P (Q x i)
 ne: ∀x∈F,col x≠c0
 Qgo:S.Qj=true-> ∀x∈F,S.side (Q x 0)=true
variable {S L F Q col c0}
lemma QG (hP:QX S L F Q col c0) {x:V} (hx:x∈F) {i:ℕ} (hi:i<=L) (w:V):
  Zy L F Q (Q x i) w↔(0< i/\w=Q x (i-1))\/(i<L/\w=Q x (i+1)):=by
 constructor
 · rintro⟨y,hy,k,hk,h | h⟩
   · obtain⟨rfl,rfl⟩:=hP.inj x hx y hy i hi k hk.le h.1
     exact Or.inr ⟨hk,h.2⟩
   · obtain⟨rfl,h2⟩:=hP.inj x hx y hy i hi (k+1) hk h.1
     refine Or.inl ⟨by omega, ?_⟩
     rw[h.2];congr 1;omega
 · rintro(⟨h0,rfl⟩ | ⟨h1,rfl⟩)
   ·exact⟨x,hx,i-1,by omega,Or.inr ⟨by congr 1;omega,rfl⟩⟩
   ·exact⟨x,hx,i,h1,Or.inl ⟨rfl,rfl⟩⟩
lemma W3 {u v:V} (h:Zy L F Q u v): ∃x∈F,∃i≤L,u=Q x i:=by
 obtain⟨x,hx,i,hi,h | h⟩:=h
 ·exact⟨x,hx,i,hi.le,h.1⟩
 ·exact⟨x,hx,i+1,hi,h.1⟩
lemma JA {v:V} {c:Fin S.Δ} (h:Zu S L F Q col c0 v c): ∃x∈F,∃i≤L,v=Q x i:=by
 obtain⟨x,hx,i,hi,h,_⟩:=h;exact⟨x,hx,i,hi,h⟩
lemma We (hP:QX S L F Q col c0) {x:V} (hx:x∈F) {i:ℕ} (hi:i<=L) (c:Fin S.Δ):
  Zu S L F Q col c0 (Q x i) c↔c=c0\/(0< i/\i<L/\c=col x):=by
 constructor
 · rintro⟨y,hy,k,hk,h,hc⟩
   obtain⟨rfl,rfl⟩:=hP.inj x hx y hy i hi k hk h
   exact hc
 ·intro hc;exact⟨x,hx,i,hi,rfl,hc⟩
lemma QcS {u v:V} (h:Zy L F Q u v):Zy L F Q v u:=by
 obtain⟨x,hx,i,hi,h | h⟩:=h
 ·exact⟨x,hx,i,hi,Or.inr h.symm⟩
 ·exact⟨x,hx,i,hi,Or.inl h.symm⟩
lemma Qhy (hP:QX S L F Q col c0):
  S.Sub (Zy L F Q) (Zu S L F Q col c0):=by
 constructor
 · intro u v h
   refine⟨?_,QcS h⟩
   obtain⟨x,hx,i,hi,h | h⟩:=h
   ·rw[h.1,h.2];exact hP.adj x hx i hi
   ·rw[h.1,h.2];exact(hP.adj x hx i hi).symm
 · intro v c h
   obtain⟨x,hx,i,hi,rfl,hc | ⟨h0,hL,rfl⟩⟩:=h
   ·rw[hc];exact hP.QhI x hx i hi
   ·exact hP.Qh7 x hx i h0 hL
end QcY
section Qha
variable {S : Qb V} {L : ℕ} {F : Finset V} {Q : V -> ℕ -> V} {col : V -> Fin S.Δ} {c0 : Fin S.Δ}
lemma Qad (hP:QX S L F Q col c0) (hL:3<=L) {x:V} (hx:x∈F) {i:ℕ} (hi:i<=L):
  #{w | Zy L F Q (Q x i) w}=(if 0< i then 1 else 0)+(if i<L then 1 else 0):=by
 by_cases h0:i=0
 · subst h0
   have:(univ.filter λ w=>Zy L F Q (Q x 0) w)={Q x 1}:=by
    ext w;simp only[mem_filter,mem_univ,true_and,mem_singleton,QG hP hx hi];constructor
    · rintro(⟨h,_⟩ | ⟨_,h⟩)
      ·omega
      ·exact h
    ·intro h;exact Or.inr ⟨by omega,h⟩
   rw[this];simp;omega
 by_cases hL':i=L
 · have:(univ.filter λ w=>Zy L F Q (Q x i) w)={Q x (i-1)}:=by
    ext w;simp only[mem_filter,mem_univ,true_and,mem_singleton,QG hP hx hi];constructor
    · rintro(⟨_,h⟩ | ⟨h,_⟩)
      ·exact h
      ·omega
    ·intro h;exact Or.inl ⟨by omega,h⟩
   rw[this,Finset.card_singleton];split_ifs<;>omega
 · have hne:Q x (i-1)≠Q x (i+1):=by
    intro h;have:=(hP.inj x hx x hx (i-1) (by omega) (i+1) (by omega) h).2
    omega
   have:(univ.filter λ w=>Zy L F Q (Q x i) w)={Q x (i-1),Q x (i+1)}:=by
    ext w;simp only[mem_filter,mem_univ,true_and,mem_insert,mem_singleton,QG hP hx hi];constructor
    · rintro(⟨_,h⟩ | ⟨_,h⟩)
      ·exact Or.inl h
      ·exact Or.inr h
    · rintro(h | h)
      ·exact Or.inl ⟨by omega,h⟩
      ·exact Or.inr ⟨by omega,h⟩
   rw[this,Finset.card_pair hne];split_ifs<;>omega
lemma Qai (hP:QX S L F Q col c0) {x:V} (hx:x∈F) {i:ℕ} (hi:i<=L):
  #{c | Zu S L F Q col c0 (Q x i) c}=(if 0< i/\i<L then 2 else 1):=by
 have hne:=hP.ne x hx
 by_cases h:0< i/\i<L
 · have:(univ.filter λ c=>Zu S L F Q col c0 (Q x i) c)={c0,col x}:=by
    ext c;simp only[mem_filter,mem_univ,true_and,mem_insert,mem_singleton,We hP hx hi];constructor
    · rintro(h1 | ⟨_,_,h1⟩)
      ·exact Or.inl h1
      ·exact Or.inr h1
    · rintro(h1 | h1)
      ·exact Or.inl h1
      ·exact Or.inr ⟨h.1,h.2,h1⟩
   rw[this,Finset.card_pair (Ne.symm hne)];simp[h]
 · have:(univ.filter λ c=>Zu S L F Q col c0 (Q x i) c)={c0}:=by
    ext c;simp only[mem_filter,mem_univ,true_and,mem_singleton,We hP hx hi];constructor
    · rintro(h1 | ⟨h1,h2,_⟩)
      ·exact h1
      ·exact absurd ⟨h1,h2⟩ h
    ·intro h1;exact Or.inl h1
   rw[this];simp[h]
lemma Qch (hP:QX S L F Q col c0) (hL:3<=L) (v:V):
  #{w | Zy L F Q v w}= #{c | Zu S L F Q col c0 v c}:=by
 by_cases hv: ∃x∈F,∃i≤L,v=Q x i
 · obtain⟨x,hx,i,hi,rfl⟩:=hv
   rw[Qad hP hL hx hi,Qai hP hx hi]
   split_ifs<;>omega
 · have h1:(univ.filter λ w=>Zy L F Q v w)=∅:=by
    ext w;simp only[mem_filter,mem_univ,true_and,notMem_empty,iff_false];intro h;exact hv (W3 h)
   have h2:(univ.filter λ c=>Zu S L F Q col c0 v c)=∅:=by
    ext w;simp only[mem_filter,mem_univ,true_and,notMem_empty,iff_false];intro h;exact hv (JA h)
   simp[h1,h2]
lemma Qg2 (hP:QX S L F Q col c0) (hL:3<=L) (v:V):
  #{w | Zy L F Q v w}+ #{c | Zu S L F Q col c0 v c}<=4:=by
 by_cases hv: ∃x∈F,∃i≤L,v=Q x i
 · obtain⟨x,hx,i,hi,rfl⟩:=hv
   rw[Qad hP hL hx hi,Qai hP hx hi]
   split_ifs<;>omega
 · have h1:(univ.filter λ w=>Zy L F Q v w)=∅:=by
    ext w;simp only[mem_filter,mem_univ,true_and,notMem_empty,iff_false];intro h;exact hv (W3 h)
   have h2:(univ.filter λ c=>Zu S L F Q col c0 v c)=∅:=by
    ext w;simp only[mem_filter,mem_univ,true_and,notMem_empty,iff_false];intro h;exact hv (JA h)
   rw[h1,h2];simp
end Qha
section Qg3
variable {S : Qb V} {L : ℕ} {F : Finset V} {Q : V -> ℕ -> V} {col : V -> Fin S.Δ} {c0 : Fin S.Δ}
def PT (S:Qb V) (L:ℕ) (F:Finset V) (col:V->Fin S.Δ) (c0 c:Fin S.Δ):Finset (V×ℕ):=
 (F×ˢ range (L+1)).filter λ p=>c=c0\/(0<p.2/\p.2<L/\c=col p.1)
lemma Jl (c:Fin S.Δ):
  (univ.filter λ v=>Zu S L F Q col c0 v c)=(PT S L F col c0 c).image (λ p=>Q p.1 p.2):=by
 ext v
 simp only[mem_filter,mem_univ,true_and,mem_image,PT,mem_product,mem_range,Prod.exists]
 constructor
 · rintro⟨x,hx,i,hi,rfl,hc⟩
   exact⟨x,i,⟨⟨hx,by omega⟩,hc⟩,rfl⟩
 · rintro⟨x,i,⟨⟨hx,hi⟩,hc⟩,rfl⟩
   exact⟨x,hx,i,by omega,rfl,hc⟩
lemma Qho (hP:QX S L F Q col c0) (c:Fin S.Δ):
  Set.InjOn (λ p:V×ℕ=>Q p.1 p.2) (PT S L F col c0 c:Set (V×ℕ)):=by
 rintro⟨x,i⟩ hp ⟨y,k⟩ hq h
 simp only[PT,coe_filter,mem_product,mem_range,Set.mem_setOf_eq] at hp hq
 obtain⟨rfl,rfl⟩:=hP.inj x hp.1.1 y hq.1.1 i (by omega) k (by omega) h
 rfl
lemma Qb2 (hP:QX S L F Q col c0) (hb:S.Qj=true) {x:V} (hx:x∈F):
  ∀i,i<=L->(S.side (Q x i)=true↔Even i):=by
 intro i
 induction i with
 | zero=>intro _;simp[hP.Qgo hb x hx]
 | succ n ih=>
  intro hn;have h1:=ih (by omega)
  have h2:=S.Z5 hb _ _ (hP.adj x hx n (by omega))
  rw[Nat.even_add_one]
  cases hs:S.side (Q x n)<;>cases ht:S.side (Q x (n+1))<;>simp_all
lemma QhC (hL:Odd L) (c:Fin S.Δ):
  #((PT S L F col c0 c).filter λ p=>Even p.2)= #((PT S L F col c0 c).filter λ p=> ¬Even p.2):=by
 have hL':L% 2=1:=Nat.odd_iff.1 hL
 apply Finset.card_bij (λ p _=>(p.1,L-p.2))
 · rintro⟨x,i⟩ hp
   simp only[PT,mem_filter,mem_product,mem_range,Nat.even_iff] at hp⊢
   obtain⟨⟨⟨hx,hi⟩,hc⟩,he⟩:=hp
   refine⟨⟨⟨hx,by omega⟩, ?_⟩, ?_⟩
   · rcases hc with hc | ⟨h1,h2,h3⟩
     ·exact Or.inl hc
     ·exact Or.inr ⟨by omega,by omega,h3⟩
   ·omega
 · rintro⟨x,i⟩ hp ⟨y,k⟩ hq h
   simp only[PT,mem_filter,mem_product,mem_range,Prod.mk.injEq] at hp hq h
   ext
   ·exact h.1
   ·simp only;omega
 · rintro⟨x,i⟩ hp
   simp only[PT,mem_filter,mem_product,mem_range,Nat.even_iff] at hp
   obtain⟨⟨⟨hx,hi⟩,hc⟩,he⟩:=hp
   refine⟨(x,L-i), ?_, ?_⟩
   · simp only[PT,mem_filter,mem_product,mem_range,Nat.even_iff]
     refine⟨⟨⟨hx,by omega⟩, ?_⟩, ?_⟩
     · rcases hc with hc | ⟨h1,h2,h3⟩
       ·exact Or.inl hc
       ·exact Or.inr ⟨by omega,by omega,h3⟩
     ·omega
   · ext
     ·rfl
     ·simp only;omega
lemma Qcs (hP:QX S L F Q col c0) (hL:Odd L) (c:Fin S.Δ):
  if S.Qj=true then #{v | S.side v=true/\Zu S L F Q col c0 v c}=
    #{v | S.side v=false/\Zu S L F Q col c0 v c}
  else Even #{v | Zu S L F Q col c0 v c}:=by
 have hmem: ∀p∈PT S L F col c0 c,p.1∈F/\p.2<=L:=by
  rintro⟨x,i⟩ hp;simp only[PT,mem_filter,mem_product,mem_range] at hp;exact⟨hp.1.1,by have:=hp.1.2;omega⟩
 have hinj:=Qho hP c
 have hsym:=QhC (S:=S) (F:=F) (col:=col) (c0:=c0) hL c
 by_cases hb:S.Qj=true
 · simp only[hb,if_true]
   have e: ∀b:Bool,(univ.filter λ v=>S.side v=b/\Zu S L F Q col c0 v c)=
     ((PT S L F col c0 c).filter λ p=>S.side (Q p.1 p.2)=b).image (λ p=>Q p.1 p.2):=by
    intro b;ext v
    have hv:Zu S L F Q col c0 v c↔ ∃p∈PT S L F col c0 c,Q p.1 p.2=v:=by
     have:=congrArg (λ A=>v∈A) (Jl (S:=S) (L:=L) (F:=F) (Q:=Q) (col:=col) (c0:=c0) c);simpa using this
    simp only[mem_filter,mem_univ,true_and,mem_image,hv]
    constructor
    ·rintro⟨h1,p,hp,rfl⟩;exact⟨p,⟨hp,h1⟩,rfl⟩
    ·rintro⟨p,⟨hp,h1⟩,rfl⟩;exact⟨h1,p,hp,rfl⟩
   have hc: ∀b:Bool,#{v | S.side v=b/\Zu S L F Q col c0 v c}=
     #((PT S L F col c0 c).filter λ p=>S.side (Q p.1 p.2)=b):=by
    intro b
    rw[e b,Finset.card_image_of_injOn]
    exact hinj.mono (by intro p hp;exact(mem_filter.1 (Finset.mem_coe.1 hp)).1)
   rw[hc true,hc false]
   have h1:(PT S L F col c0 c).filter (λ p=>S.side (Q p.1 p.2)=true)=
     (PT S L F col c0 c).filter (λ p=>Even p.2):=by
    apply Finset.filter_congr
    intro p hp
    exact Qb2 hP hb (hmem p hp).1 _ (hmem p hp).2
   have h2:(PT S L F col c0 c).filter (λ p=>S.side (Q p.1 p.2)=false)=
     (PT S L F col c0 c).filter (λ p=> ¬Even p.2):=by
    apply Finset.filter_congr
    intro p hp
    have:=Qb2 hP hb (hmem p hp).1 _ (hmem p hp).2
    cases hs:S.side (Q p.1 p.2)<;>simp_all
   rw[h1,h2];exact hsym
 · simp only[hb,Bool.false_eq_true,if_false]
   rw[Jl,Finset.card_image_of_injOn hinj]
   have:=Finset.card_filter_add_card_filter_not (s:=PT S L F col c0 c) (λ p=>Even p.2)
   rw[<-this,<-hsym]
   exact⟨_,rfl⟩
end Qg3
section QgR
variable {S : Qb V} {L : ℕ} {F : Finset V} {Q : V -> ℕ -> V} {col : V -> Fin S.Δ} {c0 : Fin S.Δ}
def Jp (L:ℕ) (F:Finset V) (Q:V->ℕ->V) (u v:V):Prop:=
 ∃x∈F,∃i<L,i% 2=1/\((u=Q x i/\v=Q x (i+1))\/(u=Q x (i+1)/\v=Q x i))
open Classical in
def QbV (S:Qb V) (L:ℕ) (F:Finset V) (Q:V->ℕ->V) (col:V->Fin S.Δ) (c0:Fin S.Δ)
  (u:V):Fin S.Δ:=
 if h: ∃x∈F,∃i≤L,u=Q x i then col h.choose else c0
lemma WB (hP:QX S L F Q col c0) {x:V} (hx:x∈F) {i:ℕ} (hi:i<=L):
  QbV S L F Q col c0 (Q x i)=col x:=by
 have h: ∃y∈F,∃k≤L,Q x i=Q y k:=⟨x,hx,i,hi,rfl⟩
 unfold QbV
 rw[dif_pos h]
 obtain⟨hy,k,hk,he⟩:=h.choose_spec
 have:=(hP.inj x hx _ hy i hi k hk he).1
 rw[<-this]
lemma Wm {u v:V} (h:Jp L F Q u v):Jp L F Q v u:=by
 obtain⟨x,hx,i,hi,ho,h | h⟩:=h
 ·exact⟨x,hx,i,hi,ho,Or.inr ⟨h.2,h.1⟩⟩
 ·exact⟨x,hx,i,hi,ho,Or.inl ⟨h.2,h.1⟩⟩
lemma Wn (hP:QX S L F Q col c0) {x:V} (hx:x∈F) {i:ℕ} (hi:i<L):
  Jp L F Q (Q x i) (Q x (i+1))↔i% 2=1:=by
 constructor
 · rintro⟨y,hy,k,hk,ho,h | h⟩
   · obtain⟨_,h2⟩:=hP.inj x hx y hy i hi.le k hk.le h.1
     rw[h2];exact ho
   · have h1:=(hP.inj x hx y hy i hi.le (k+1) hk h.1).2
     have h2:=(hP.inj x hx y hy (i+1) hi k hk.le h.2).2
     omega
 ·intro h;exact⟨x,hx,i,hi,h,Or.inl ⟨rfl,rfl⟩⟩
lemma Jh (hP:QX S L F Q col c0) {x:V} (hx:x∈F) {i:ℕ} (hi:i<L):
  Jp L F Q (Q x (i+1)) (Q x i)↔i% 2=1:=by
 constructor
 ·intro h;exact(Wn hP hx hi).1 (Wm h)
 ·intro h;exact Wm ((Wn hP hx hi).2 h)
def fR (S:Qb V) (L:ℕ) (F:Finset V) (Q:V->ℕ->V) (col:V->Fin S.Δ) (c0:Fin S.Δ)
  (u v:V):Fin S.Δ:=if Jp L F Q u v then QbV S L F Q col c0 u else c0
def fS (S:Qb V) (L:ℕ) (F:Finset V) (Q:V->ℕ->V) (col:V->Fin S.Δ) (c0:Fin S.Δ)
  (u v:V):Fin S.Δ:=if Jp L F Q u v then c0 else QbV S L F Q col c0 u
lemma QcG (hP:QX S L F Q col c0) {u v:V} (h:Zy L F Q u v):
  QbV S L F Q col c0 u=QbV S L F Q col c0 v:=by
 obtain⟨x,hx,i,hi,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩:=h
 ·rw[WB hP hx hi.le,WB hP hx hi]
 ·rw[WB hP hx hi.le,WB hP hx hi]
lemma JH (hP:QX S L F Q col c0) {x:V} (hx:x∈F) {i:ℕ} (hi:i<L):
  fR S L F Q col c0 (Q x i) (Q x (i+1))=if i% 2=1 then col x else c0:=by
 unfold fR
 rw[WB hP hx hi.le]
 by_cases h:i% 2=1
 ·simp[(Wn hP hx hi).2 h,h]
 ·simp[(Wn hP hx hi).not.2 h,h]
lemma Jz (hP:QX S L F Q col c0) {x:V} (hx:x∈F) {i:ℕ} (hi:i<L):
  fR S L F Q col c0 (Q x (i+1)) (Q x i)=if i% 2=1 then col x else c0:=by
 unfold fR
 rw[WB hP hx hi]
 by_cases h:i% 2=1
 ·simp[(Jh hP hx hi).2 h,h]
 ·simp[(Jh hP hx hi).not.2 h,h]
lemma Qap (hP:QX S L F Q col c0) {x:V} (hx:x∈F) {i:ℕ} (hi:i<L):
  fS S L F Q col c0 (Q x i) (Q x (i+1))=if i% 2=1 then c0 else col x:=by
 unfold fS
 rw[WB hP hx hi.le]
 by_cases h:i% 2=1
 ·simp[(Wn hP hx hi).2 h,h]
 ·simp[(Wn hP hx hi).not.2 h,h]
lemma Qat (hP:QX S L F Q col c0) {x:V} (hx:x∈F) {i:ℕ} (hi:i<L):
  fS S L F Q col c0 (Q x (i+1)) (Q x i)=if i% 2=1 then c0 else col x:=by
 unfold fS
 rw[WB hP hx hi]
 by_cases h:i% 2=1
 ·simp[(Jh hP hx hi).2 h,h]
 ·simp[(Jh hP hx hi).not.2 h,h]
lemma QgQ (hP:QX S L F Q col c0) {u v:V} (h:Zy L F Q u v):
  fR S L F Q col c0 u v=fR S L F Q col c0 v u:=by
 unfold fR
 have h1:=QcG hP h
 by_cases ho:Jp L F Q u v
 ·simp[ho,Wm ho,h1]
 · have: ¬Jp L F Q v u:=λ h'=>ho (Wm h')
   simp[ho,this]
lemma Qg4 (hP:QX S L F Q col c0) {u v:V} (h:Zy L F Q u v):
  fS S L F Q col c0 u v=fS S L F Q col c0 v u:=by
 unfold fS
 have h1:=QcG hP h
 by_cases ho:Jp L F Q u v
 ·simp[ho,Wm ho]
 · have: ¬Jp L F Q v u:=λ h'=>ho (Wm h')
   simp[ho,this,h1]
lemma Qbe (hP:QX S L F Q col c0) (hL:3<=L) (sw:Bool) {u v w:V}
  (hv:Zy L F Q u v) (hw:Zy L F Q u w)
  (hf:(if sw then fS S L F Q col c0 u v else fR S L F Q col c0 u v)=
   (if sw then fS S L F Q col c0 u w else fR S L F Q col c0 u w)):v=w:=by
 obtain⟨x,hx,i,hi,rfl⟩:=W3 hv
 have hne:=hP.ne x hx
 rw[QG hP hx hi] at hv hw
 rcases hv with⟨h1,rfl⟩ | ⟨h1,rfl⟩<;>rcases hw with⟨h2,rfl⟩ | ⟨h2,rfl⟩
 ·rfl
 · exfalso
   obtain⟨j,rfl⟩: ∃j,i=j+1:=⟨i-1,by omega⟩
   simp only[Nat.add_sub_cancel] at hf
   cases sw
   · simp only[Bool.false_eq_true,if_false] at hf
     rw[Jz hP hx (by omega),JH hP hx h2] at hf
     split_ifs at hf<;>first | omega | exact hne hf | exact hne hf.symm
   · simp only[if_true] at hf
     rw[Qat hP hx (by omega),Qap hP hx h2] at hf
     split_ifs at hf<;>first | omega | exact hne hf | exact hne hf.symm
 · exfalso
   obtain⟨j,rfl⟩: ∃j,i=j+1:=⟨i-1,by omega⟩
   simp only[Nat.add_sub_cancel] at hf
   cases sw
   · simp only[Bool.false_eq_true,if_false] at hf
     rw[Jz hP hx (by omega),JH hP hx h1] at hf
     split_ifs at hf<;>first | omega | exact hne hf | exact hne hf.symm
   · simp only[if_true] at hf
     rw[Qat hP hx (by omega),Qap hP hx h1] at hf
     split_ifs at hf<;>first | omega | exact hne hf | exact hne hf.symm
 ·rfl
end QgR
section Qg6
variable {S : Qb V} {L : ℕ} {F : Finset V} {Q : V -> ℕ -> V} {col : V -> Fin S.Δ} {c0 : Fin S.Δ}
lemma QhU (hP:QX S L F Q col c0) (hL:3<=L) (hLo:L% 2=1):
  S.Wd (Zy L F Q) (Zu S L F Q col c0):=by
 refine⟨fR S L F Q col c0,λ u v h=>QgQ hP h,
  λ u v w hv hw hf=>Qbe hP hL false hv hw (by simpa using hf), ?_⟩
 intro v c
 by_cases hv: ∃x∈F,∃i≤L,v=Q x i
 · obtain⟨x,hx,i,hi,rfl⟩:=hv
   rw[We hP hx hi]
   have hne:=hP.ne x hx
   constructor
   · rintro(rfl | ⟨h0,hl,rfl⟩)
     · by_cases ho:i% 2=1
       · refine⟨Q x (i-1),(QG hP hx hi _).2 (Or.inl ⟨by omega,rfl⟩), ?_⟩
         obtain⟨j,rfl⟩: ∃j,i=j+1:=⟨i-1,by omega⟩
         simp only[Nat.add_sub_cancel]
         rw[Jz hP hx (by omega)]
         simp only[show ¬(j% 2=1) by omega,if_false]
       · refine⟨Q x (i+1),(QG hP hx hi _).2 (Or.inr ⟨by omega,rfl⟩), ?_⟩
         rw[JH hP hx (by omega)]
         simp only[ho,if_false]
     · by_cases ho:i% 2=1
       · refine⟨Q x (i+1),(QG hP hx hi _).2 (Or.inr ⟨hl,rfl⟩), ?_⟩
         rw[JH hP hx hl]
         simp only[ho,if_true]
       · refine⟨Q x (i-1),(QG hP hx hi _).2 (Or.inl ⟨h0,rfl⟩), ?_⟩
         obtain⟨j,rfl⟩: ∃j,i=j+1:=⟨i-1,by omega⟩
         simp only[Nat.add_sub_cancel]
         rw[Jz hP hx (by omega)]
         simp only[show (j% 2=1) by omega,if_true]
   · rintro⟨w,hw,rfl⟩
     rw[QG hP hx hi] at hw
     rcases hw with⟨h0,rfl⟩ | ⟨hl,rfl⟩
     · obtain⟨j,rfl⟩: ∃j,i=j+1:=⟨i-1,by omega⟩
       simp only[Nat.add_sub_cancel]
       rw[Jz hP hx (by omega)]
       by_cases ho:j% 2=1
       ·rw[if_pos ho];exact Or.inr ⟨h0,by omega,rfl⟩
       ·rw[if_neg ho];exact Or.inl rfl
     · rw[JH hP hx hl]
       by_cases ho:i% 2=1
       ·rw[if_pos ho];exact Or.inr ⟨by omega,hl,rfl⟩
       ·rw[if_neg ho];exact Or.inl rfl
 · have h1: ¬ ∃w,Zy L F Q v w/\fR S L F Q col c0 v w=c:=by
    rintro⟨w,hw,_⟩;exact hv (W3 hw)
   constructor
   ·intro h;exact absurd (JA h) hv
   ·intro h;exact absurd h h1
end Qg6
section Qgw
variable {S : Qb V} {L : ℕ} {F : Finset V} {Q : V -> ℕ -> V} {col : V -> Fin S.Δ} {c0 : Fin S.Δ}
structure Qax (S:Qb V) (L:ℕ) (F:Finset V) (Q:V->ℕ->V) (col:V->Fin S.Δ)
  (Je:V->V->Prop) (Jc:V->Fin S.Δ->Prop):Prop where
 c1: ∀v c,Jc v c-> ∃x∈F,(v=Q x 0\/v=Q x L)/\c=col x
 c2: ∀x∈F,Jc (Q x 0) (col x)/\Jc (Q x L) (col x)
 e1: ∀u v,Je u v-> ∃c,Jc u c
 e2: ∀v c,Jc v c-> ∃w,Je v w
 e3: ∀u v w,Je u v->Je u w->v=w
 e4: ∀u v,Je u v->Je v u
variable {Je : V -> V -> Prop} {Jc : V -> Fin S.Δ -> Prop}
lemma WE (hJ:Qax S L F Q col Je Jc) {u v:V} (h:Je u v):
  ∃x∈F,u=Q x 0\/u=Q x L:=by
 obtain⟨c,hc⟩:=hJ.e1 u v h
 obtain⟨x,hx,h1,_⟩:=hJ.c1 u c hc
 exact⟨x,hx,h1⟩
lemma QdY (hP:QX S L F Q col c0) (hL:3<=L) {x:V} (hx:x∈F):
  fS S L F Q col c0 (Q x 0) (Q x 1)=col x:=by
 rw[Qap hP hx (by omega)];simp
lemma QdO (hP:QX S L F Q col c0) (hL:3<=L) (hLo:L% 2=1) {x:V} (hx:x∈F):
  fS S L F Q col c0 (Q x L) (Q x (L-1))=col x:=by
 have:=Qat hP hx (i:=L-1) (by omega)
 rw[show L-1+1=L by omega] at this
 rw[this,if_neg (by omega)]
lemma WD (hP:QX S L F Q col c0) (hJ:Qax S L F Q col Je Jc) (hL:3<=L) {u v:V}
  (h:Zy L F Q u v): ¬Je u v:=by
 intro hj
 have hj':=hJ.e4 u v hj
 obtain⟨y,hy,i,hi,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩:=h
 · obtain⟨x,hx,h1⟩:=WE hJ hj
   obtain⟨x',hx',h2⟩:=WE hJ hj'
   rcases h1 with h1 | h1
   · have:=(hP.inj y hy x hx i hi.le 0 (by omega) h1).2
     subst this
     rcases h2 with h2 | h2
     ·have:=(hP.inj y hy x' hx' (0+1) hi 0 (by omega) h2).2;omega
     ·have:=(hP.inj y hy x' hx' (0+1) hi L le_rfl h2).2;omega
   ·have:=(hP.inj y hy x hx i hi.le L le_rfl h1).2;omega
 · obtain⟨x,hx,h1⟩:=WE hJ hj
   obtain⟨x',hx',h2⟩:=WE hJ hj'
   rcases h2 with h2 | h2
   · have:=(hP.inj y hy x' hx' i hi.le 0 (by omega) h2).2
     subst this
     rcases h1 with h1 | h1
     ·have:=(hP.inj y hy x hx (0+1) hi 0 (by omega) h1).2;omega
     ·have:=(hP.inj y hy x hx (0+1) hi L le_rfl h1).2;omega
   ·have:=(hP.inj y hy x' hx' i hi.le L le_rfl h2).2;omega
def fJ (S:Qb V) (L:ℕ) (F:Finset V) (Q:V->ℕ->V) (col:V->Fin S.Δ) (c0:Fin S.Δ)
  (Je:V->V->Prop) (u v:V):Fin S.Δ:=if Je u v then c0 else fS S L F Q col c0 u v
lemma QaE (hP:QX S L F Q col c0) (hJ:Qax S L F Q col Je Jc) (hL:3<=L) {x:V}
  (hx:x∈F) {i:ℕ} (hi:i<L):
  fJ S L F Q col c0 Je (Q x i) (Q x (i+1))=if i% 2=1 then c0 else col x:=by
 have hn: ¬Je (Q x i) (Q x (i+1)):=
  WD hP hJ hL ⟨x,hx,i,hi,Or.inl ⟨rfl,rfl⟩⟩
 unfold fJ;rw[if_neg hn,Qap hP hx hi]
lemma QaB (hP:QX S L F Q col c0) (hJ:Qax S L F Q col Je Jc) (hL:3<=L) {x:V}
  (hx:x∈F) {i:ℕ} (hi:i<L):
  fJ S L F Q col c0 Je (Q x (i+1)) (Q x i)=if i% 2=1 then c0 else col x:=by
 have hn: ¬Je (Q x (i+1)) (Q x i):=
  WD hP hJ hL ⟨x,hx,i,hi,Or.inr ⟨rfl,rfl⟩⟩
 unfold fJ;rw[if_neg hn,Qat hP hx hi]
lemma QgE (hP:QX S L F Q col c0) (hJ:Qax S L F Q col Je Jc) (hL:3<=L) (hLo:L% 2=1):
  S.Wd (λ u v=>Zy L F Q u v\/Je u v) (λ v c=>Zu S L F Q col c0 v c\/Jc v c):=by
 have hnJ:=λ {u v:V} (h:Zy L F Q u v)=>WD hP hJ hL h
 refine⟨λ u v=>if Je u v then c0 else fS S L F Q col c0 u v, ?_, ?_, ?_⟩
 · rintro u v (h | h)
   · have h1:=hnJ h
     have h2:=hnJ (QcS h)
     simp only[h1,h2,if_false]
     exact Qg4 hP h
   ·simp[h,hJ.e4 u v h]
 · rintro u v w (hv | hv) (hw | hw) hf
   · have h1:=hnJ hv
     have h2:=hnJ hw
     simp only[h1,h2,if_false] at hf
     exact Qbe hP hL true hv hw (by simpa using hf)
   · exfalso
     have h1:=hnJ hv
     simp only[h1,hw,if_false,if_true] at hf
     obtain⟨x,hx,hxe⟩:=WE hJ hw
     have hne:=hP.ne x hx
     rcases hxe with rfl | rfl
     · rw[QG hP hx (by omega)] at hv
       rcases hv with⟨h0,_⟩ | ⟨_,rfl⟩
       ·omega
       ·rw[QdY hP hL hx] at hf;exact hne hf
     · rw[QG hP hx le_rfl] at hv
       rcases hv with⟨_,rfl⟩ | ⟨h0,_⟩
       ·rw[QdO hP hL hLo hx] at hf;exact hne hf
       ·omega
   · exfalso
     have h1:=hnJ hw
     simp only[h1,hv,if_false,if_true] at hf
     obtain⟨x,hx,hxe⟩:=WE hJ hv
     have hne:=hP.ne x hx
     rcases hxe with rfl | rfl
     · rw[QG hP hx (by omega)] at hw
       rcases hw with⟨h0,_⟩ | ⟨_,rfl⟩
       ·omega
       ·rw[QdY hP hL hx] at hf;exact hne hf.symm
     · rw[QG hP hx le_rfl] at hw
       rcases hw with⟨_,rfl⟩ | ⟨h0,_⟩
       ·rw[QdO hP hL hLo hx] at hf;exact hne hf.symm
       ·omega
   ·exact hJ.e3 u v w hv hw
 · intro v c
   show _↔ ∃w,_/\fJ S L F Q col c0 Je v w=c
   by_cases hv: ∃x∈F,∃i≤L,v=Q x i
   · obtain⟨x,hx,i,hi,rfl⟩:=hv
     have hne:=hP.ne x hx
     constructor
     · rintro(hc | hc)
       · rw[We hP hx hi] at hc
         rcases hc with rfl | ⟨h0,hl,rfl⟩
         · by_cases hend:i=0\/i=L
           · have:Jc (Q x i) (col x):=by
              rcases hend with rfl | rfl;exacts [(hJ.c2 x hx).1,(hJ.c2 x hx).2]
             obtain⟨w,hw⟩:=hJ.e2 _ _ this;exact⟨w,Or.inr hw,by simp[fJ,hw]⟩
           · push Not at hend
             by_cases ho:i% 2=1
             · refine⟨Q x (i+1),Or.inl ((QG hP hx hi _).2 (Or.inr ⟨by omega,rfl⟩)), ?_⟩
               rw[QaE hP hJ hL hx (by omega),if_pos ho]
             · obtain⟨j,rfl⟩: ∃j,i=j+1:=⟨i-1,by omega⟩
               refine⟨Q x j,Or.inl ((QG hP hx hi _).2 (Or.inl ⟨by omega,by simp⟩)), ?_⟩
               rw[QaB hP hJ hL hx (by omega),if_pos (by omega)]
         · by_cases ho:i% 2=1
           · obtain⟨j,rfl⟩: ∃j,i=j+1:=⟨i-1,by omega⟩
             refine⟨Q x j,Or.inl ((QG hP hx hi _).2 (Or.inl ⟨by omega,by simp⟩)), ?_⟩
             rw[QaB hP hJ hL hx (by omega),if_neg (by omega)]
           · refine⟨Q x (i+1),Or.inl ((QG hP hx hi _).2 (Or.inr ⟨by omega,rfl⟩)), ?_⟩
             rw[QaE hP hJ hL hx (by omega),if_neg ho]
       · obtain⟨y,hy,hye,rfl⟩:=hJ.c1 _ _ hc
         rcases hye with h | h
         · have:=hP.inj x hx y hy i hi 0 (by omega) h
           obtain⟨rfl,rfl⟩:=this
           refine⟨Q x 1,Or.inl ((QG hP hx hi _).2 (Or.inr ⟨by omega,rfl⟩)), ?_⟩
           rw[QaE hP hJ hL hx (by omega)];simp
         · have:=hP.inj x hx y hy i hi L le_rfl h
           obtain⟨rfl,rfl⟩:=this
           refine⟨Q x (i-1),Or.inl ((QG hP hx hi _).2 (Or.inl ⟨by omega,rfl⟩)), ?_⟩
           obtain⟨j,hj⟩: ∃j,i=j+1:=⟨i-1,by omega⟩
           have e:=QaB hP hJ hL hx (i:=i-1) (by omega)
           rw[show i-1+1=i by omega] at e
           rw[e,if_neg (by omega)]
     · rintro⟨w,hw | hw,rfl⟩
       · have hn:=WD hP hJ hL hw
         rw[QG hP hx hi] at hw
         rcases hw with⟨h0,rfl⟩ | ⟨hl,rfl⟩
         · obtain⟨j,rfl⟩: ∃j,i=j+1:=⟨i-1,by omega⟩
           simp only[Nat.add_sub_cancel]
           rw[QaB hP hJ hL hx (by omega)]
           by_cases ho:j% 2=1
           ·rw[if_pos ho];left;exact(We hP hx hi _).2 (Or.inl rfl)
           · rw[if_neg ho]
             by_cases hl:j+1<L
             ·left;exact(We hP hx hi _).2 (Or.inr ⟨h0,hl,rfl⟩)
             · right
               have:j+1=L:=by omega
               rw[this];exact(hJ.c2 x hx).2
         · rw[QaE hP hJ hL hx hl]
           by_cases ho:i% 2=1
           ·rw[if_pos ho];left;exact(We hP hx hi _).2 (Or.inl rfl)
           · rw[if_neg ho]
             by_cases h0:0< i
             ·left;exact(We hP hx hi _).2 (Or.inr ⟨h0,hl,rfl⟩)
             · right
               have:i=0:=by omega
               rw[this];exact(hJ.c2 x hx).1
       · have e:fJ S L F Q col c0 Je (Q x i) w=c0:=by simp[fJ,hw]
         rw[e];left
         obtain⟨y,hy,hye⟩:=WE hJ hw
         rcases hye with h | h
         · have:=hP.inj x hx y hy i hi 0 (by omega) h
           obtain⟨rfl,rfl⟩:=this
           exact(We hP hx hi _).2 (Or.inl rfl)
         · have:=hP.inj x hx y hy i hi L le_rfl h
           obtain⟨rfl,rfl⟩:=this
           exact(We hP hx hi _).2 (Or.inl rfl)
   · constructor
     · rintro(h | h)
       ·exact absurd (JA h) hv
       · obtain⟨y,hy,hye,_⟩:=hJ.c1 _ _ h
         exact absurd (by rcases hye with h | h
                          exacts [⟨y,hy,0,by omega,h⟩,⟨y,hy,L,le_rfl,h⟩]) hv
     · rintro⟨w,hw | hw,_⟩
       ·exact absurd (W3 hw) hv
       · obtain⟨y,hy,hye⟩:=WE hJ hw
         exact absurd (by rcases hye with h | h
                          exacts [⟨y,hy,0,by omega,h⟩,⟨y,hy,L,le_rfl,h⟩]) hv
end Qgw
section System
def Inv (S:Qb V) (L:ℕ) (F:Finset V) (Q:V->ℕ->V) (col:V->Fin S.Δ) (c0:Fin S.Δ)
  (π:V->V) (X Zv:Finset V) (Fe:V->V->Prop) (Fc:V->Fin S.Δ->Prop):Prop:=
 QX S L F Q col c0/\(∀x∈F,Q x 0=x/\Q x L=π x)/\
 (∀x∈F,∀i,0< i->i<L->Q x i∉Zv/\Q x i∉X)/\
 (∀x∈F,∀i<L,¬Fe (Q x i) (Q x (i+1)))/\
 (∀x∈F,∀i,0< i->i<L-> ¬Fc (Q x i) c0/\ ¬Fc (Q x i) (col x))
end System
section QgT
variable {S : Qb V} {L : ℕ} {F : Finset V} {Q : V -> ℕ -> V} {col : V -> Fin S.Δ} {c0 : Fin S.Δ}
lemma Qcg (c:Fin S.Δ):
  #{v | Zu S L F Q col c0 v c}<= #F*(L+1):=by
 rw[Jl]
 refine card_image_le.trans ((card_le_card (filter_subset _ _)).trans ?_)
 simp
end QgT
end T7
end Qb
section Qhm
variable {V : Type} [Fintype V]
end Qhm
end T8
end
end Qa.Qd
end
section
namespace Qa.Qd
open Finset
open scoped Classical
noncomputable section
namespace T8
section Qb
variable {V : Type} [Fintype V]
section Qh9
variable {V : Type} [Fintype V] (S : Qb V)
lemma Qfc {E1 E2:V->V->Prop} {C1 C2:V->Fin S.Δ->Prop}
  (h1:S.Wd E1 C1) (h2:S.Wd E2 C2)
  (s1: ∀u v,E1 u v->E1 v u) (s2: ∀u v,E2 u v->E2 v u)
  (hE: ∀u v,E1 u v-> ¬E2 u v) (hC: ∀v c,C1 v c-> ¬C2 v c):
  S.Wd (λ u v=>E1 u v\/E2 u v) (λ v c=>C1 v c\/C2 v c):=by
 obtain⟨f1,hs1,hp1,hc1⟩:=h1
 obtain⟨f2,hs2,hp2,hc2⟩:=h2
 refine⟨λ u v=>if E1 u v then f1 u v else f2 u v, ?_, ?_, ?_⟩
 · rintro u v (h | h)
   ·simp only[h,s1 u v h,if_true];exact hs1 u v h
   · have hn: ¬E1 u v:=λ h'=>hE u v h' h
     have hn': ¬E1 v u:=λ h'=>hE v u h' (s2 u v h)
     simp only[hn,hn',if_false];exact hs2 u v h
 · rintro u v w (hv | hv) (hw | hw) hf
   ·simp only[hv,hw,if_true] at hf;exact hp1 u v w hv hw hf
   · have hn: ¬E1 u w:=λ h'=>hE u w h' hw
     simp only[hv,hn,if_true,if_false] at hf
     exfalso
     have a1:C1 u (f1 u v):=(hc1 u _).2 ⟨v,hv,rfl⟩
     have a2:C2 u (f2 u w):=(hc2 u _).2 ⟨w,hw,rfl⟩
     rw[hf] at a1
     exact hC u _ a1 a2
   · have hn: ¬E1 u v:=λ h'=>hE u v h' hv
     simp only[hw,hn,if_true,if_false] at hf
     exfalso
     have a1:C1 u (f1 u w):=(hc1 u _).2 ⟨w,hw,rfl⟩
     have a2:C2 u (f2 u v):=(hc2 u _).2 ⟨v,hv,rfl⟩
     rw[<-hf] at a1
     exact hC u _ a1 a2
   · have hn: ¬E1 u v:=λ h'=>hE u v h' hv
     have hn': ¬E1 u w:=λ h'=>hE u w h' hw
     simp only[hn,hn',if_false] at hf
     exact hp2 u v w hv hw hf
 · intro v c
   constructor
   · rintro(h | h)
     · obtain⟨w,hw,hwc⟩:=(hc1 v c).1 h
       exact⟨w,Or.inl hw,by simp only[hw,if_true];exact hwc⟩
     · obtain⟨w,hw,hwc⟩:=(hc2 v c).1 h
       have hn: ¬E1 v w:=λ h'=>hE v w h' hw
       exact⟨w,Or.inr hw,by simp only[hn,if_false];exact hwc⟩
   · rintro⟨w,(hw | hw),hwc⟩
     ·simp only[hw,if_true] at hwc;exact Or.inl ((hc1 v c).2 ⟨w,hw,hwc⟩)
     · by_cases hn:E1 v w
       ·simp only[hn,if_true] at hwc;exact Or.inl ((hc1 v c).2 ⟨w,hn,hwc⟩)
       ·simp only[hn,if_false] at hwc;exact Or.inr ((hc2 v c).2 ⟨w,hw,hwc⟩)
lemma Qdz {ι:Type} [DecidableEq ι] (c0:Fin S.Δ) (s:Finset ι)
  (E:ι->V->V->Prop) (C:ι->V->Fin S.Δ->Prop)
  (hs: ∀i u v,E i u v->E i v u)
  (hd: ∀i∈s,S.Wd (E i) (C i))
  (hE: ∀i∈s,∀j∈s,i≠j-> ∀u v,E i u v-> ¬E j u v)
  (hC: ∀i∈s,∀j∈s,i≠j-> ∀v c,C i v c-> ¬C j v c):
  S.Wd (λ u v=> ∃i∈s,E i u v) (λ v c=> ∃i∈s,C i v c):=by
 induction s using Finset.induction_on with
 | empty=>exact⟨λ _ _=>c0,by simp,by simp,by simp⟩
 | insert a s ha ih=>
  have h1:=hd a (mem_insert_self _ _)
  have h2:=ih (λ i hi=>hd i (mem_insert_of_mem hi))
   (λ i hi j hj=>hE i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
   (λ i hi j hj=>hC i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
  have:=Qfc S h1 h2 (hs a) (λ u v ⟨i,_,h⟩=>⟨i,‹_›,hs i u v h⟩)
   (λ u v h ⟨i,hi,h'⟩=>hE a (mem_insert_self _ _) i (mem_insert_of_mem hi)
    (λ e=>ha (e▸hi)) u v h h')
   (λ v c h ⟨i,hi,h'⟩=>hC a (mem_insert_self _ _) i (mem_insert_of_mem hi)
    (λ e=>ha (e▸hi)) v c h h')
  have e1:(λ u v=> ∃i∈insert a s,E i u v)=λ u v=>E a u v\/ ∃i∈s,E i u v:=by
   ext u v;simp only[mem_insert,exists_eq_or_imp]
  have e2:(λ v c=> ∃i∈insert a s,C i v c)=λ v c=>C a v c\/ ∃i∈s,C i v c:=by
   ext u v;simp only[mem_insert,exists_eq_or_imp]
  rw[e1,e2];exact this
end Qh9
section QhQ
variable {V : Type} [Fintype V]
def JE (S:Qb V) (A:Finset (FV V S.Δ×FV V S.Δ)) (u v:V):Prop:=
 ∃a∈A,S.base a=some (Sum.inl s(u,v))
def JC (S:Qb V) (A:Finset (FV V S.Δ×FV V S.Δ)) (v:V) (k:Fin S.Δ):Prop:=
 ∃a∈A,S.base a=some (Sum.inr (v,k))
variable {S : Qb V} {A : Finset (FV V S.Δ × FV V S.Δ)}
lemma QdX {u v:V} (h:JE S A u v):JE S A v u:=by
 obtain⟨a,ha,hb⟩:=h;exact⟨a,ha,by rw[hb,Sym2.eq_swap]⟩
lemma Qgq (hA: ∀a∈A,S.Qe a):S.Sub (JE S A) (JC S A):=by
 constructor
 · rintro u v ⟨a,ha,hb⟩
   have h:=hA a ha
   refine⟨?_,QdX ⟨a,ha,hb⟩⟩
   rcases a with⟨(⟨u',(_ | _)⟩ | d),(⟨v',(_ | _)⟩ | e)⟩<;>
    simp only[Qb.base,reduceCtorEq,Option.some.injEq,Sum.inl.injEq,Sym2.eq_iff] at hb<;>
    (try simp only[Qb.Qe] at h)
   rcases hb with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   ·exact h.1
   ·exact h.1.symm
 · rintro v k ⟨a,ha,hb⟩
   have h:=hA a ha
   rcases a with⟨(⟨u',(_ | _)⟩ | d),(⟨v',(_ | _)⟩ | e)⟩<;>
    simp only[Qb.base,reduceCtorEq,Option.some.injEq,Sum.inr.injEq,Prod.mk.injEq] at hb<;>
    (try simp only[Qb.Qe] at h)
   ·obtain⟨rfl,rfl⟩:=hb;exact h.1
   ·obtain⟨rfl,rfl⟩:=hb;exact h.1
lemma JZ {a:FV V S.Δ×FV V S.Δ} (h:S.Qe a) {u v:V}
  (hb:S.base a=some (Sum.inl s(u,v))):S.ZC a={u,v}:=by
 rcases a with⟨(⟨u',(_ | _)⟩ | d),(⟨v',(_ | _)⟩ | e)⟩<;>
  simp_all[Qb.Qe,Qb.base,Qb.ZC,Sym2.eq_iff]
 rcases hb with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
 ·rfl
 ·exact Finset.pair_comm _ _
lemma QfJ (hA: ∀a∈A,S.Qe a)
  (hm: ∀a∈A,∀a'∈A,a≠a'->Disjoint (S.ZC a) (S.ZC a')):
  ∀u v w,JE S A u v->JE S A u w->v=w:=by
 rintro u v w ⟨a,ha,hb⟩ ⟨a',ha',hb'⟩
 by_cases h:a=a'
 · subst h
   rw[hb] at hb'
   have h2:=Sum.inl.inj (Option.some.inj hb')
   exact Sym2.congr_right.1 h2
 · have:=hm a ha a' ha' h
   rw[JZ (hA a ha) hb,JZ (hA a' ha') hb'] at this
   exfalso
   exact(Finset.disjoint_left.1 this) (by simp:u∈({u,v}:Finset V)) (by simp)
end QhQ
section QiG
variable {V : Type} [Fintype V] {S : Qb V} {A : Finset (FV V S.Δ × FV V S.Δ)}
lemma Qia {a:FV V S.Δ×FV V S.Δ} (h:S.Qe a) {v w:V}
  (hb:S.base a=some (Sum.inl s(v,w))):
  (a.1=Sum.inl (v,false)\/a.2=Sum.inl (v,true))/\Zt (Sum.inl v) a=Sum.inl w:=by
 rcases a with⟨(⟨u',(_ | _)⟩ | d),(⟨v',(_ | _)⟩ | e)⟩<;>
  simp only[Qb.base,reduceCtorEq,Option.some.injEq,Sum.inl.injEq,Sym2.eq_iff] at hb<;>
  (try simp only[Qb.Qe] at h)
 rcases hb with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
 ·simp[Zt,el]
 · have hne:u'≠v':=λ e=>S.H.loopless.irrefl _ (e▸h.1)
   simp[Zt,el,hne]
lemma Qdc {a:FV V S.Δ×FV V S.Δ} (h:S.Qe a) {v:V}
  (hT:a.1=Sum.inl (v,false)\/a.2=Sum.inl (v,true)):
  ∃w,S.base a=some (Sum.inl s(v,w))/\Zt (Sum.inl v) a=Sum.inl w:=by
 rcases a with⟨x,y⟩
 rcases hT with hT | hT
 · simp only at hT
   subst hT
   rcases y with⟨w,(_ | _)⟩ | d
   ·simp[Qb.Qe] at h
   ·exact⟨w,by simp[Qb.base],by simp[Zt,el]⟩
   ·simp[Qb.Qe] at h
 · simp only at hT
   subst hT
   rcases x with⟨u,(_ | _)⟩ | d
   · have hadj:S.H.Adj u v:=by
      have:=h;simp only[Qb.Qe] at this;exact this.1
     have hne:u≠v:=λ e=>S.H.loopless.irrefl _ (e▸hadj);refine⟨u,by simp[Qb.base,Sym2.eq_swap], ?_⟩
     simp[Zt,el,hne]
   ·simp[Qb.Qe] at h
   ·simp[Qb.Qe] at h
lemma QfM {a:FV V S.Δ×FV V S.Δ} (h:S.Qe a) {v:V} {k:Fin S.Δ}
  (hb:S.base a=some (Sum.inr (v,k))):
  (a.1=Sum.inl (v,true)\/a.2=Sum.inl (v,false))/\Zt (Sum.inl v) a=Sum.inr k:=by
 rcases a with⟨(⟨u',(_ | _)⟩ | d),(⟨v',(_ | _)⟩ | e)⟩<;>
  simp only[Qb.base,reduceCtorEq,Option.some.injEq,Sum.inr.injEq,Prod.mk.injEq] at hb
 ·obtain⟨rfl,rfl⟩:=hb;simp[Zt,el]
 ·obtain⟨rfl,rfl⟩:=hb;simp[Zt,el]
lemma Qa2 {a:FV V S.Δ×FV V S.Δ} (h:S.Qe a) {v:V}
  (hT:a.1=Sum.inl (v,true)\/a.2=Sum.inl (v,false)):
  ∃k,S.base a=some (Sum.inr (v,k))/\Zt (Sum.inl v) a=Sum.inr k:=by
 rcases a with⟨x,y⟩
 rcases hT with hT | hT
 · simp only at hT
   subst hT
   rcases y with⟨w,(_ | _)⟩ | d
   ·simp[Qb.Qe] at h
   ·simp[Qb.Qe] at h
   ·exact⟨d,by simp[Qb.base],by simp[Zt,el]⟩
 · simp only at hT
   subst hT
   rcases x with⟨u,(_ | _)⟩ | d
   ·simp[Qb.Qe] at h
   ·simp[Qb.Qe] at h
   ·exact⟨d,by simp[Qb.base],by simp[Zt,el]⟩
lemma QcB {a:FV V S.Δ×FV V S.Δ} (h:S.Qe a) {v:V} {c:Fin S.Δ}
  (hb:S.base a=some (Sum.inr (v,c))):
  (a.1=Sum.inr c\/a.2=Sum.inr c)/\Zt (Sum.inr c) a=Sum.inl v:=by
 rcases a with⟨(⟨u',(_ | _)⟩ | d),(⟨v',(_ | _)⟩ | e)⟩<;>
  simp only[Qb.base,reduceCtorEq,Option.some.injEq,Sum.inr.injEq,Prod.mk.injEq] at hb
 ·obtain⟨rfl,rfl⟩:=hb;simp[Zt,el]
 ·obtain⟨rfl,rfl⟩:=hb;simp[Zt,el]
lemma Z0 {a:FV V S.Δ×FV V S.Δ} (h:S.Qe a) {c:Fin S.Δ}
  (hT:a.1=Sum.inr c\/a.2=Sum.inr c):
  ∃v,S.base a=some (Sum.inr (v,c))/\Zt (Sum.inr c) a=Sum.inl v/\
   (a.2=Sum.inr c->S.QK v)/\(a.1=Sum.inr c->S.Qs v):=by
 rcases a with⟨x,y⟩
 rcases hT with hT | hT
 · simp only at hT
   subst hT
   rcases y with⟨w,(_ | _)⟩ | d
   · exact⟨w,by simp[Qb.base],by simp[Zt,el],by simp,by
      intro _;have:=h;simp only[Qb.Qe] at this;exact this.2⟩
   ·simp[Qb.Qe] at h
   ·simp[Qb.Qe] at h
 · simp only at hT
   subst hT
   rcases x with⟨u,(_ | _)⟩ | d
   ·simp[Qb.Qe] at h
   · exact⟨u,by simp[Qb.base],by simp[Zt,el],by
      intro _;have:=h;simp only[Qb.Qe] at this;exact this.2,by simp⟩
   ·simp[Qb.Qe] at h
lemma Wb {Δ:ℕ} (s:Finset (FV V Δ×FV V Δ)) (e0:V⊕Fin Δ) (t:Finset (V⊕Fin Δ))
  (h1: ∀a∈s,Zt e0 a∈t) (h2: ∀e∈t,∃a∈s,Zt e0 a=e)
  (h3: ∀a∈s,∀a'∈s,Zt e0 a=Zt e0 a'->a=a'): #s= #t:=by
 apply Finset.card_bij (λ a _=>Zt e0 a) h1 h3
 intro e he
 obtain⟨a,ha,rfl⟩:=h2 e he
 exact⟨a,ha,rfl⟩
lemma QgX (hA: ∀a∈A,S.Qe a)
  (hb: ∀a∈A,∀a'∈A,S.base a=S.base a'->a=a') (v:V):
  #{w | JE S A v w}=
   #(A.filter λ a=>a.1=Sum.inl (v,false))+ #(A.filter λ a=>a.2=Sum.inl (v,true)):=by
 have hdisj:Disjoint (A.filter λ a=>a.1=Sum.inl (v,false))
   (A.filter λ a=>a.2=Sum.inl (v,true)):=by
  rw[disjoint_left]
  intro a h1 h2
  simp only[mem_filter] at h1 h2
  have:=hA a h1.1
  rcases a with⟨x,y⟩
  simp only at h1 h2
  obtain⟨-,rfl⟩:=h1
  obtain⟨-,rfl⟩:=h2
  simp only[Qb.Qe] at this
  exact S.H.loopless.irrefl _ this.1
 rw[<-card_union_of_disjoint hdisj,<-card_image_of_injective (univ.filter λ w=>JE S A v w)
  (Sum.inl_injective (α:=V) (β:=Fin S.Δ))]
 refine Eq.symm (Wb _ (Sum.inl v) _ ?_ ?_ ?_)
 · intro a ha
   simp only[mem_union,mem_filter] at ha
   have hT:a∈A/\(a.1=Sum.inl (v,false)\/a.2=Sum.inl (v,true)):=by
    rcases ha with h | h
    ·exact⟨h.1,Or.inl h.2⟩
    ·exact⟨h.1,Or.inr h.2⟩
   obtain⟨w,hw1,hw2⟩:=Qdc (hA a hT.1) hT.2
   simp only[mem_image,mem_filter,mem_univ,true_and]
   exact⟨w,⟨a,hT.1,hw1⟩,hw2.symm⟩
 · intro e he
   simp only[mem_image,mem_filter,mem_univ,true_and] at he
   obtain⟨w,⟨a,ha,hba⟩,rfl⟩:=he
   obtain⟨hT,ho⟩:=Qia (hA a ha) hba
   refine⟨a, ?_,ho⟩
   simp only[mem_union,mem_filter]
   rcases hT with h | h
   ·exact Or.inl ⟨ha,h⟩
   ·exact Or.inr ⟨ha,h⟩
 · intro a ha a' ha' h
   simp only[mem_union,mem_filter] at ha ha'
   have hT:a∈A/\(a.1=Sum.inl (v,false)\/a.2=Sum.inl (v,true)):=by
    rcases ha with h | h
    ·exact⟨h.1,Or.inl h.2⟩
    ·exact⟨h.1,Or.inr h.2⟩
   have hT':a'∈A/\(a'.1=Sum.inl (v,false)\/a'.2=Sum.inl (v,true)):=by
    rcases ha' with h | h
    ·exact⟨h.1,Or.inl h.2⟩
    ·exact⟨h.1,Or.inr h.2⟩
   obtain⟨w,hw1,hw2⟩:=Qdc (hA a hT.1) hT.2
   obtain⟨w',hw1',hw2'⟩:=Qdc (hA a' hT'.1) hT'.2
   rw[hw2,hw2'] at h
   have:w=w':=Sum.inl.inj h
   subst this
   exact hb a hT.1 a' hT'.1 (hw1.trans hw1'.symm)
lemma QgG (hA: ∀a∈A,S.Qe a)
  (hb: ∀a∈A,∀a'∈A,S.base a=S.base a'->a=a') (v:V):
  #{k | JC S A v k}=
   #(A.filter λ a=>a.1=Sum.inl (v,true))+ #(A.filter λ a=>a.2=Sum.inl (v,false)):=by
 have hdisj:Disjoint (A.filter λ a=>a.1=Sum.inl (v,true))
   (A.filter λ a=>a.2=Sum.inl (v,false)):=by
  rw[disjoint_left]
  intro a h1 h2
  simp only[mem_filter] at h1 h2
  have:=hA a h1.1
  rcases a with⟨x,y⟩
  simp only at h1 h2
  obtain⟨-,rfl⟩:=h1
  obtain⟨-,rfl⟩:=h2
  simp[Qb.Qe] at this
 rw[<-card_union_of_disjoint hdisj,<-card_image_of_injective (univ.filter λ k=>JC S A v k)
  (Sum.inr_injective (α:=V) (β:=Fin S.Δ))]
 refine Eq.symm (Wb _ (Sum.inl v) _ ?_ ?_ ?_)
 · intro a ha
   simp only[mem_union,mem_filter] at ha
   have hT:a∈A/\(a.1=Sum.inl (v,true)\/a.2=Sum.inl (v,false)):=by
    rcases ha with h | h
    ·exact⟨h.1,Or.inl h.2⟩
    ·exact⟨h.1,Or.inr h.2⟩
   obtain⟨w,hw1,hw2⟩:=Qa2 (hA a hT.1) hT.2
   simp only[mem_image,mem_filter,mem_univ,true_and]
   exact⟨w,⟨a,hT.1,hw1⟩,hw2.symm⟩
 · intro e he
   simp only[mem_image,mem_filter,mem_univ,true_and] at he
   obtain⟨w,⟨a,ha,hba⟩,rfl⟩:=he
   obtain⟨hT,ho⟩:=QfM (hA a ha) hba
   refine⟨a, ?_,ho⟩
   simp only[mem_union,mem_filter]
   rcases hT with h | h
   ·exact Or.inl ⟨ha,h⟩
   ·exact Or.inr ⟨ha,h⟩
 · intro a ha a' ha' h
   simp only[mem_union,mem_filter] at ha ha'
   have hT:a∈A/\(a.1=Sum.inl (v,true)\/a.2=Sum.inl (v,false)):=by
    rcases ha with h | h
    ·exact⟨h.1,Or.inl h.2⟩
    ·exact⟨h.1,Or.inr h.2⟩
   have hT':a'∈A/\(a'.1=Sum.inl (v,true)\/a'.2=Sum.inl (v,false)):=by
    rcases ha' with h | h
    ·exact⟨h.1,Or.inl h.2⟩
    ·exact⟨h.1,Or.inr h.2⟩
   obtain⟨w,hw1,hw2⟩:=Qa2 (hA a hT.1) hT.2
   obtain⟨w',hw1',hw2'⟩:=Qa2 (hA a' hT'.1) hT'.2
   rw[hw2,hw2'] at h
   have:w=w':=Sum.inr.inj h
   subst this
   exact hb a hT.1 a' hT'.1 (hw1.trans hw1'.symm)
lemma Qe9 (hA: ∀a∈A,S.Qe a)
  (hb: ∀a∈A,∀a'∈A,S.base a=S.base a'->a=a') (c:Fin S.Δ)
  (p:V->Prop) (hp: ∀v,p v↔S.Qs v) (hp2: ∀v,S.QK v->p v->False):
  #{v | p v/\JC S A v c}= #(A.filter λ a=>a.1=Sum.inr c):=by
 rw[<-card_image_of_injective (univ.filter λ v=>p v/\JC S A v c)
  (Sum.inl_injective (α:=V) (β:=Fin S.Δ))]
 refine Eq.symm (Wb _ (Sum.inr c) _ ?_ ?_ ?_)
 · intro a ha
   simp only[mem_filter] at ha
   obtain⟨v,hv1,hv2,hv3,hv4⟩:=Z0 (hA a ha.1) (Or.inl ha.2)
   simp only[mem_image,mem_filter,mem_univ,true_and]
   exact⟨v,⟨(hp v).2 (hv4 ha.2),a,ha.1,hv1⟩,hv2.symm⟩
 · intro e he
   simp only[mem_image,mem_filter,mem_univ,true_and] at he
   obtain⟨v,⟨hpv,a,ha,hba⟩,rfl⟩:=he
   obtain⟨hT,ho⟩:=QcB (hA a ha) hba
   refine⟨a, ?_,ho⟩
   simp only[mem_filter]
   rcases hT with h | h
   ·exact⟨ha,h⟩
   · exfalso
     obtain⟨v',hv1,hv2,hv3,hv4⟩:=Z0 (hA a ha) (Or.inr h)
     have:v'=v:=by
      rw[hba] at hv1;have:=Sum.inr.inj (Option.some.inj hv1);exact(Prod.mk.inj this).1.symm
     subst this
     exact hp2 v' (hv3 h) hpv
 · intro a ha a' ha' h
   simp only[mem_filter] at ha ha'
   obtain⟨v,hv1,hv2,-,-⟩:=Z0 (hA a ha.1) (Or.inl ha.2)
   obtain⟨v',hv1',hv2',-,-⟩:=Z0 (hA a' ha'.1) (Or.inl ha'.2)
   rw[hv2,hv2'] at h
   have:v=v':=Sum.inl.inj h
   subst this
   exact hb a ha.1 a' ha'.1 (hv1.trans hv1'.symm)
lemma Qfa (hA: ∀a∈A,S.Qe a)
  (hb: ∀a∈A,∀a'∈A,S.base a=S.base a'->a=a') (c:Fin S.Δ)
  (p:V->Prop) (hp: ∀v,p v↔S.QK v) (hp2: ∀v,S.Qs v->p v->False):
  #{v | p v/\JC S A v c}= #(A.filter λ a=>a.2=Sum.inr c):=by
 rw[<-card_image_of_injective (univ.filter λ v=>p v/\JC S A v c)
  (Sum.inl_injective (α:=V) (β:=Fin S.Δ))]
 refine Eq.symm (Wb _ (Sum.inr c) _ ?_ ?_ ?_)
 · intro a ha
   simp only[mem_filter] at ha
   obtain⟨v,hv1,hv2,hv3,hv4⟩:=Z0 (hA a ha.1) (Or.inr ha.2)
   simp only[mem_image,mem_filter,mem_univ,true_and]
   exact⟨v,⟨(hp v).2 (hv3 ha.2),a,ha.1,hv1⟩,hv2.symm⟩
 · intro e he
   simp only[mem_image,mem_filter,mem_univ,true_and] at he
   obtain⟨v,⟨hpv,a,ha,hba⟩,rfl⟩:=he
   obtain⟨hT,ho⟩:=QcB (hA a ha) hba
   refine⟨a, ?_,ho⟩
   simp only[mem_filter]
   rcases hT with h | h
   · exfalso
     obtain⟨v',hv1,hv2,hv3,hv4⟩:=Z0 (hA a ha) (Or.inl h)
     have:v'=v:=by
      rw[hba] at hv1;have:=Sum.inr.inj (Option.some.inj hv1);exact(Prod.mk.inj this).1.symm
     subst this
     exact hp2 v' (hv4 h) hpv
   ·exact⟨ha,h⟩
 · intro a ha a' ha' h
   simp only[mem_filter] at ha ha'
   obtain⟨v,hv1,hv2,-,-⟩:=Z0 (hA a ha.1) (Or.inr ha.2)
   obtain⟨v',hv1',hv2',-,-⟩:=Z0 (hA a' ha'.1) (Or.inr ha'.2)
   rw[hv2,hv2'] at h
   have:v=v':=Sum.inl.inj h
   subst this
   exact hb a ha.1 a' ha'.1 (hv1.trans hv1'.symm)
lemma QeV (hA: ∀a∈A,S.Qe a)
  (hb: ∀a∈A,∀a'∈A,S.base a=S.base a'->a=a') (c:Fin S.Δ):
  #{v | JC S A v c}=
   #(A.filter λ a=>a.1=Sum.inr c)+ #(A.filter λ a=>a.2=Sum.inr c):=by
 have hdisj:Disjoint (A.filter λ a=>a.1=Sum.inr c) (A.filter λ a=>a.2=Sum.inr c):=by
  rw[disjoint_left];intro a h1 h2;simp only[mem_filter] at h1 h2;have:=hA a h1.1;rcases a with⟨x,y⟩;simp only at h1 h2;obtain⟨-,rfl⟩:=h1;obtain⟨-,rfl⟩:=h2;simp[Qb.Qe] at this
 rw[<-card_union_of_disjoint hdisj,<-card_image_of_injective (univ.filter λ v=>JC S A v c)
  (Sum.inl_injective (α:=V) (β:=Fin S.Δ))]
 refine Eq.symm (Wb _ (Sum.inr c) _ ?_ ?_ ?_)
 · intro a ha
   simp only[mem_union,mem_filter] at ha
   have hT:a∈A/\(a.1=Sum.inr c\/a.2=Sum.inr c):=by
    rcases ha with h | h
    ·exact⟨h.1,Or.inl h.2⟩
    ·exact⟨h.1,Or.inr h.2⟩
   obtain⟨v,hv1,hv2,-,-⟩:=Z0 (hA a hT.1) hT.2
   simp only[mem_image,mem_filter,mem_univ,true_and]
   exact⟨v,⟨a,hT.1,hv1⟩,hv2.symm⟩
 · intro e he
   simp only[mem_image,mem_filter,mem_univ,true_and] at he
   obtain⟨v,⟨a,ha,hba⟩,rfl⟩:=he
   obtain⟨hT,ho⟩:=QcB (hA a ha) hba
   refine⟨a, ?_,ho⟩
   simp only[mem_union,mem_filter]
   rcases hT with h | h
   ·exact Or.inl ⟨ha,h⟩
   ·exact Or.inr ⟨ha,h⟩
 · intro a ha a' ha' h
   simp only[mem_union,mem_filter] at ha ha'
   have hT:a∈A/\(a.1=Sum.inr c\/a.2=Sum.inr c):=by
    rcases ha with h | h
    ·exact⟨h.1,Or.inl h.2⟩
    ·exact⟨h.1,Or.inr h.2⟩
   have hT':a'∈A/\(a'.1=Sum.inr c\/a'.2=Sum.inr c):=by
    rcases ha' with h | h
    ·exact⟨h.1,Or.inl h.2⟩
    ·exact⟨h.1,Or.inr h.2⟩
   obtain⟨v,hv1,hv2,-,-⟩:=Z0 (hA a hT.1) hT.2
   obtain⟨v',hv1',hv2',-,-⟩:=Z0 (hA a' hT'.1) hT'.2
   rw[hv2,hv2'] at h
   have:v=v':=Sum.inl.inj h
   subst this
   exact hb a hT.1 a' hT'.1 (hv1.trans hv1'.symm)
lemma QiW (hA: ∀a∈A,S.Qe a)
  (hb: ∀a∈A,∀a'∈A,S.base a=S.base a'->a=a') (hF:S.JO A):
  S.Zb (JE S A) (JC S A):=by
 refine⟨λ v=> ?_,λ c=> ?_⟩
 · rw[QgX hA hb v,QgG hA hb v]
   have h1:=hF (Sum.inl (v,true))
   have h2:=hF (Sum.inl (v,false))
   omega
 · have hc:=hF (Sum.inr c)
   by_cases hbip:S.Qj=true
   · simp only[hbip,if_true]
     have a1:=Qe9 hA hb c (λ v=>S.side v=true) (by
      intro v;simp[Qb.Qs,hbip]) (by
      intro v hB hp;simp[Qb.QK,hbip] at hB;rw[hB] at hp;simp at hp)
     have a2:=Qfa hA hb c (λ v=>S.side v=false) (by
      intro v;simp[Qb.QK,hbip]) (by
      intro v hAv hp;simp[Qb.Qs,hbip] at hAv;rw[hAv] at hp;simp at hp)
     have key:=(a1.trans hc).trans a2.symm
     convert key using 2<;>first | rfl | (ext;simp)
   · simp only[hbip,Bool.false_eq_true,if_false]
     rw[QeV hA hb c,<-hc]
     exact⟨_,rfl⟩
end QiG
section Qju
variable {V : Type} [Fintype V]
lemma chain_snd {α:Type}: ∀(l:List (α×α)) (a z:α×α),(a::l).IsChain (λ x y=>x.2=y.1)->
  (a::l).getLast? =some z->(a::l).map Prod.snd=l.map Prod.fst++[z.2]:=by
 intro l
 induction l with
 | nil=>
  intro a z _ hz;simp only[List.getLast?_singleton,Option.some.injEq] at hz;subst hz;simp
 | cons b l ih=>
  intro a z hch hz;have h1:=List.isChain_cons_cons.1 hch
  have hz':(b::l).getLast? =some z:=by
   simpa[List.getLast?_cons_cons] using hz
  have:=ih b z h1.2 hz';simp only[List.map_cons,List.cons_append] at this⊢;rw[this,h1.1]
lemma QfY {Δ:ℕ} {cyc:List (FV V Δ×FV V Δ)} (hnd:cyc.Nodup)
  (hch:cyc.IsChain (λ a b=>a.2=b.1))
  (hcl: ∀x y,cyc.head? =some x->cyc.getLast? =some y->y.2=x.1):
  ∀x:FV V Δ,#(cyc.toFinset.filter λ a=>a.1=x)= #(cyc.toFinset.filter λ a=>a.2=x):=by
 intro x
 rcases cyc with _ | ⟨a,l⟩
 ·simp
 · obtain⟨z,hz⟩: ∃z,(a::l).getLast? =some z:=by
    refine⟨(a::l).getLast (by simp), ?_⟩
    exact List.getLast?_eq_getLast _
   have h1:=chain_snd l a z hch hz;have h2:=hcl a z rfl hz
   have hperm:((a::l).map Prod.snd).Perm ((a::l).map Prod.fst):=by
    rw[h1,h2];simp only[List.map_cons];exact List.perm_append_singleton _ _
   have cnt: ∀p:FV V Δ×FV V Δ->Prop,[DecidablePred p]->
     #((a::l).toFinset.filter p)=(a::l).countP (λ b=>decide (p b)):=by
    intro p _
    have:(a::l).toFinset.filter p=((a::l).filter (λ b=>decide (p b))).toFinset:=by
     ext b;simp
    rw[this,List.toFinset_card_of_nodup (hnd.filter _),List.countP_eq_length_filter]
   rw[cnt (λ b=>b.1=x),cnt (λ b=>b.2=x)];have:=hperm.countP_eq (λ y=>decide (y=x));rw[List.countP_map,List.countP_map] at this;exact this.symm
end Qju
section QiR
variable {V : Type} [Fintype V] (S : Qb V)
def QM (E:V->V->Prop) (C:V->Fin S.Δ->Prop) (v:V):ℕ:=
 #{w | E v w}+ #{c | C v c}
def Qw (C:V->Fin S.Δ->Prop) (c:Fin S.Δ):ℕ:= #{v | C v c}
def ZE (Re:ℕ->V->V->Prop) (Rc:ℕ->V->Fin S.Δ->Prop) (f:ℕ) (v:V):ℕ:=
 ∑f'∈range f,QM S (Re f') (Rc f') v
def Zz (Rc:ℕ->V->Fin S.Δ->Prop) (f:ℕ) (c:Fin S.Δ):ℕ:=
 ∑f'∈range f,Qw S (Rc f') c
end QiR
section Qh6
variable {V : Type} [Fintype V] (S : Qb V)
lemma QcD (E:V->V->Prop) (C:V->Fin S.Δ->Prop):
  ∑v,QM S E C v= #{p:V×V | E p.1 p.2}+
   #{p:V×Fin S.Δ | C p.1 p.2}:=by
 unfold QM
 rw[sum_add_distrib]
 congr 1
 · rw[Finset.card_filter,Fintype.sum_prod_type]
   simp only[Finset.card_filter]
 · rw[Finset.card_filter,Fintype.sum_prod_type]
   simp only[Finset.card_filter]
lemma Qak (C:V->Fin S.Δ->Prop):
  ∑c,Qw S C c= #{p:V×Fin S.Δ | C p.1 p.2}:=by
 unfold Qw
 rw[Finset.card_filter,Fintype.sum_prod_type_right]
 simp only[Finset.card_filter]
lemma QC {α:Type} [Fintype α] (p:α->Prop) (q:ℕ->α->Prop) (k:ℕ):
  #{x | p x\/ ∃f<k,q f x}<=
   #(univ.filter p)+ ∑f∈range k,#(univ.filter (q f)):=by
 have h:(univ.filter λ x=>p x\/ ∃f<k,q f x)⊆
   (univ.filter p)∪(range k).biUnion (λ f=>univ.filter (q f)):=by
  intro x hx
  simp only[mem_filter,mem_univ,true_and,mem_union,mem_biUnion,mem_range] at hx⊢
  rcases hx with h | ⟨f,hf,h⟩
  ·exact Or.inl h
  ·exact Or.inr ⟨f,hf,h⟩
 exact(card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
end Qh6
section QgP
variable {V : Type} [Fintype V] {S : Qb V}
lemma Qef {E:V->V->Prop} {C:V->Fin S.Δ->Prop} (hS:S.Sub E C) (hD:S.Wd E C):
  S.Zb E C:=by
 obtain⟨f,hsym,hprop,hcol⟩:=hD
 refine⟨λ v=> ?_,λ c=> ?_⟩
 · apply Finset.card_bij (λ w _=>f v w)
   · intro w hw
     simp only[mem_filter,mem_univ,true_and] at hw⊢
     exact(hcol v _).2 ⟨w,hw,rfl⟩
   · intro w hw w' hw' h
     simp only[mem_filter,mem_univ,true_and] at hw hw'
     exact hprop v w w' hw hw' h
   · intro d hd
     simp only[mem_filter,mem_univ,true_and] at hd
     obtain⟨w,hw,hwd⟩:=(hcol v d).1 hd
     exact⟨w,by simpa using hw,hwd⟩
 ·
  set X:=univ.filter λ v=>C v c with hX;let σ:V->V:=λ v=>if h: ∃w,E v w/\f v w=c then h.choose else v
  have hσ: ∀v∈X,E v (σ v)/\f v (σ v)=c:=by
   intro v hv;have h: ∃w,E v w/\f v w=c:=(hcol v c).1 (by simpa[hX] using hv)
   simp only[σ,dif_pos h];exact h.choose_spec
  have hσX: ∀v∈X,σ v∈X:=by
   intro v hv;obtain⟨h1,h2⟩:=hσ v hv;simp only[hX,mem_filter,mem_univ,true_and];exact(hcol (σ v) c).2 ⟨v,(hS.1 v _ h1).2,by rw[<-hsym v _ h1];exact h2⟩
  have hσσ: ∀v∈X,σ (σ v)=v:=by
   intro v hv;obtain⟨h1,h2⟩:=hσ v hv;obtain⟨h3,h4⟩:=hσ (σ v) (hσX v hv);exact hprop (σ v) _ _ h3 (hS.1 v _ h1).2 (by rw[h4,<-hsym v _ h1];exact h2.symm)
  have hne: ∀v∈X,σ v≠v:=by
   intro v hv e;have:=(hσ v hv).1;rw[e] at this;exact S.H.loopless.irrefl _ (hS.1 v v this).1
  by_cases hb:S.Qj=true
  · simp only[hb,if_true]
    apply Finset.card_bij (λ v _=>σ v)
    · intro v hv
      simp only[mem_filter,mem_univ,true_and] at hv⊢
      refine⟨?_, ?_⟩
      · have:=S.Z5 hb _ _ (hS.1 v _ (hσ v (by simpa[hX] using hv.2)).1).1
        rw[hv.1] at this
        simpa[Bool.not_eq_true] using this.symm
      · have:=hσX v (by simpa[hX] using hv.2)
        simpa[hX] using this
    · intro v hv v' hv' h
      simp only[mem_filter,mem_univ,true_and] at hv hv'
      have a:=hσσ v (by simpa[hX] using hv.2)
      have b:=hσσ v' (by simpa[hX] using hv'.2)
      rw[<-a,<-b,h]
    · intro w hw
      simp only[mem_filter,mem_univ,true_and] at hw
      refine⟨σ w, ?_,hσσ w (by simpa[hX] using hw.2)⟩
      simp only[mem_filter,mem_univ,true_and]
      refine⟨?_, ?_⟩
      · have:=S.Z5 hb _ _ (hS.1 w _ (hσ w (by simpa[hX] using hw.2)).1).1
        rw[hw.1] at this
        simpa[Bool.not_eq_true] using this.symm
      ·simpa[hX] using hσX w (by simpa[hX] using hw.2)
  · simp only[hb,Bool.false_eq_true,if_false]
    have h0: ∑x∈X,(1:ZMod 2)=0:=by
     refine Finset.sum_involution (λ v _=>σ v) (λ v _=>by decide) (λ v hv _=>hne v hv)
      (λ v hv=>hσX v hv) (λ v hv=>hσσ v hv)
    rw[sum_const,nsmul_eq_mul,mul_one] at h0
    exact(ZMod.natCast_eq_zero_iff_even).1 h0
end QgP
section Qet
variable {V : Type} [Fintype V] {S : Qb V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : Qg (FV V S.Δ) (S.Qc E C')} {ι : Fin c.nW -> Fin S.Δ}
variable {tr : Fin c.nR -> List (FV V S.Δ × FV V S.Δ)} {m : ℕ} {β C : ℝ} {μ : ℕ}
def QE {S₁:Qb V} {E₁:V->V->Prop} {C₁:V->Fin S₁.Δ->Prop}
  (c₁:Qg (FV V S₁.Δ) (S₁.Qc E₁ C₁))
  (tr₁:Fin c₁.nR->List (FV V S₁.Δ×FV V S₁.Δ)):Finset (FV V S₁.Δ×FV V S₁.Δ):=
 univ.biUnion λ r=>(tr₁ r).toFinset
def Q6 (S₁:Qb V) {E₁:V->V->Prop} {C₁:V->Fin S₁.Δ->Prop}
  (c₁:Qg (FV V S₁.Δ) (S₁.Qc E₁ C₁))
  (tr₁:Fin c₁.nR->List (FV V S₁.Δ×FV V S₁.Δ)) (f:ℕ):Finset (FV V S₁.Δ×FV V S₁.Δ):=
 if h:f<c₁.nF then S₁.Qm c₁ tr₁ ⟨f,h⟩ else ∅
lemma Qhz {a:FV V S.Δ×FV V S.Δ} (h:S.Qe a):a.1≠a.2:=by
 rcases a with⟨(⟨u,(_ | _)⟩ | d),(⟨v,(_ | _)⟩ | e)⟩<;>simp_all[Qb.Qe]
lemma Qfi {A:Finset (FV V S.Δ×FV V S.Δ)} (hA: ∀a∈A,S.Qe a) (hb:S.JO A)
  {x:FV V S.Δ} (h: ∃a∈A,a.1=x\/a.2=x):
  2<= #(A.filter λ a=>a.1=x\/a.2=x):=by
 have key:=hb x
 obtain⟨a,haA,hax⟩:=h
 obtain⟨ao,hao,hao1⟩: ∃ao∈A,ao.1=x:=by
  rcases hax with h | h
  ·exact⟨a,haA,h⟩
  · have:0< #(A.filter λ a=>a.2=x):=card_pos.2 ⟨a,by simp[haA,h]⟩
    rw[<-key] at this
    obtain⟨b,hb⟩:=card_pos.1 this
    simp only[mem_filter] at hb
    exact⟨b,hb.1,hb.2⟩
 obtain⟨ai,hai,hai2⟩: ∃ai∈A,ai.2=x:=by
  have:0< #(A.filter λ a=>a.1=x):=card_pos.2 ⟨ao,by simp[hao,hao1]⟩
  rw[key] at this;obtain⟨b,hb⟩:=card_pos.1 this;simp only[mem_filter] at hb;exact⟨b,hb.1,hb.2⟩
 have hne:ao≠ai:=by
  intro e;subst e;exact Qhz (hA _ hao) (hao1.trans hai2.symm)
 have hsub:({ao,ai}:Finset (FV V S.Δ×FV V S.Δ))⊆A.filter λ a=>a.1=x\/a.2=x:=by
  intro b hb;simp only[mem_insert,mem_singleton] at hb;rcases hb with rfl | rfl
  ·simp[hao,hao1]
  ·simp[hai,hai2]
 calc 2= #({ao,ai}:Finset (FV V S.Δ×FV V S.Δ)):=(Finset.card_pair hne).symm
  _<=_:=card_le_card hsub
def Zl (S:Qb V) {E:V->V->Prop} {C':V->Fin S.Δ->Prop}
  (c:Qg (FV V S.Δ) (S.Qc E C')) (x:FV V S.Δ):ℕ:=
 #(univ.filter λ p:DA (S.Qc E C')=>p.1.1=x\/p.1.2=x)
namespace Qg
variable {X : Type} [Fintype X] {D : X -> X -> Prop} (c : Qg X D)
end Qg
end Qet
section QiF
variable {V : Type} [Fintype V] {S : Qb V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
lemma QbP: ∀x y:FV V S.Δ,S.Qc E C' x y-> ¬S.Qc E C' y x:=by
 intro x y h h';have h1:=(Qb.Q2 S (Q7 h)).1;have h2:=(Qb.Q2 S (Q7 h')).1;have:=Zm x;have:=Zm y;omega
lemma QB {α β:Type} [DecidableEq β] (T:Finset β) (s:Finset α) (f:α->β)
  (h:T⊆s.image f): #T<= #s:=(card_le_card h).trans card_image_le
lemma Qgi (hS:S.Sub E C') {g:ℝ} (hg:S.Dg E C' g) (ZN:0<=g) (x:FV V S.Δ):
  (#{y | S.Qc E C' x y}+ #{y | S.Qc E C' y x}:ℝ)<=2*g:=by
 rcases x with⟨v,(_ | _)⟩ | k
 · have e1: #{y | S.Qc E C' (Sum.inl (v,false)) y}<= #{w | E v w}:=by
    refine QB _ _ (λ w=>(Sum.inl (w,true):FV V S.Δ)) ?_;intro y hy;simp only[mem_filter,mem_univ,true_and] at hy;rcases y with⟨w,(_ | _)⟩ | k<;>simp[Qb.Qc,Qb.lift] at hy⊢ <;>tauto
   have e2: #{y | S.Qc E C' y (Sum.inl (v,false))}<= #{k | C' v k}:=by
    refine QB _ _ (λ k=>(Sum.inr k:FV V S.Δ)) ?_;intro y hy;simp only[mem_filter,mem_univ,true_and] at hy;rcases y with⟨w,(_ | _)⟩ | k<;>simp[Qb.Qc,Qb.lift] at hy⊢ <;>tauto
   have h3:=hg.1 v;have e1':(#{y | S.Qc E C' (Sum.inl (v,false)) y}:ℝ)<= #{w | E v w}:=by exact_mod_cast e1
   have e2':(#{y | S.Qc E C' y (Sum.inl (v,false))}:ℝ)<= #{k | C' v k}:=by exact_mod_cast e2
   linarith
 · have e1: #{y | S.Qc E C' (Sum.inl (v,true)) y}<= #{k | C' v k}:=by
    refine QB _ _ (λ k=>(Sum.inr k:FV V S.Δ)) ?_;intro y hy;simp only[mem_filter,mem_univ,true_and] at hy;rcases y with⟨w,(_ | _)⟩ | k<;>simp[Qb.Qc,Qb.lift] at hy⊢ <;>tauto
   have e2: #{y | S.Qc E C' y (Sum.inl (v,true))}<= #{w | E v w}:=by
    refine QB _ _ (λ w=>(Sum.inl (w,false):FV V S.Δ)) ?_;intro y hy;simp only[mem_filter,mem_univ,true_and] at hy;rcases y with⟨w,(_ | _)⟩ | k<;>simp[Qb.Qc,Qb.lift] at hy⊢
    have:=(hS.1 _ _ hy.2).2;tauto
   have h3:=hg.1 v;have e1':(#{y | S.Qc E C' (Sum.inl (v,true)) y}:ℝ)<= #{k | C' v k}:=by exact_mod_cast e1
   have e2':(#{y | S.Qc E C' y (Sum.inl (v,true))}:ℝ)<= #{w | E v w}:=by exact_mod_cast e2
   linarith
 · have e1: #{y | S.Qc E C' (Sum.inr k) y}<= #{v | C' v k}:=by
    refine QB _ _ (λ v=>(Sum.inl (v,false):FV V S.Δ)) ?_;intro y hy;simp only[mem_filter,mem_univ,true_and] at hy;rcases y with⟨w,(_ | _)⟩ | k<;>simp[Qb.Qc,Qb.lift] at hy⊢ <;>tauto
   have e2: #{y | S.Qc E C' y (Sum.inr k)}<= #{v | C' v k}:=by
    refine QB _ _ (λ v=>(Sum.inl (v,true):FV V S.Δ)) ?_;intro y hy;simp only[mem_filter,mem_univ,true_and] at hy;rcases y with⟨w,(_ | _)⟩ | k<;>simp[Qb.Qc,Qb.lift] at hy⊢ <;>tauto
   have h3:=hg.2 k;have e1':(#{y | S.Qc E C' (Sum.inr k) y}:ℝ)<= #{v | C' v k}:=by exact_mod_cast e1
   have e2':(#{y | S.Qc E C' y (Sum.inr k)}:ℝ)<= #{v | C' v k}:=by exact_mod_cast e2
   linarith
end QiF
end Qb
end T8
end
end Qa.Qd
end
section
namespace Qa.Qd.P9V
open Finset
section P9V
variable {V : Type} [Fintype V] [DecidableEq V]
variable {a : V -> V -> ℝ} {W : Finset V} {side : V -> Bool} {m d t : ℝ}
end P9V
section Qa5
open scoped Classical
open Qa.Qd.T8
variable {V : Type} [Fintype V]
noncomputable def cW (Qj:Bool) (side:V->Bool) (Z:Finset V):Finset (V×Bool):=
 univ.filter λ p=>(Qj=true->p.2=side p.1)/\p.1∉Z
def QbW (H D:SimpleGraph V) (Qj:Bool) (side:V->Bool) (Z:Finset V) (p q:V×Bool):Prop:=
 p∈cW Qj side Z/\q∈cW Qj side Z/\H.Adj p.1 q.1/\ ¬D.Adj p.1 q.1/\p.2≠q.2
noncomputable def cA (H D:SimpleGraph V) (Qj:Bool) (side:V->Bool) (Z:Finset V):
  V×Bool->V×Bool->ℝ:=λ p q=>if QbW H D Qj side Z p q then 1 else 0
lemma Qiw (H D:SimpleGraph V) (Qj:Bool) (side:V->Bool) (Z:Finset V) (p:V×Bool)
  (Y:Finset (V×Bool)):
  ∑q∈Y,cA H D Qj side Z p q= #(Y.filter λ q=>QbW H D Qj side Z p q):=by
 rw[card_filter];push_cast;rfl
lemma Qdw {Q:V×Bool->Prop} {P:V->Prop} [DecidablePred Q] [DecidablePred P] (s:Bool)
  (h: ∀q,Q q->P q.1/\q.2≠s):
  #(univ.filter Q)<= #(univ.filter P):=by
 refine card_le_card_of_injOn Prod.fst ?_ ?_
 · intro q hq
   simp only[coe_filter,mem_univ,true_and,Set.mem_ofPred_eq,mem_coe] at hq⊢
   exact(h q hq).1
 · intro q hq q' hq' he
   simp only[coe_filter,mem_univ,true_and,Set.mem_ofPred_eq] at hq hq'
   have a:=(h q hq).2;have b:=(h q' hq').2
   refine Prod.ext he ?_
   revert a b;cases q.2<;>cases q'.2<;>cases s<;>simp
end Qa5
end Qa.Qd.P9V
namespace Qa.Qd.Qf2
open Finset
open scoped Classical
noncomputable section
namespace Zs
open T8 Q8.OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1
end Zs
namespace Zs
open T8
end Zs
namespace Zs
open T8
end Zs
namespace Zs
open T8
end Zs
namespace Zs
open T8 Q8.OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1
end Zs
namespace Zs
open T8 Q8.OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1
end Zs
end
end Qa.Qd.Qf2
end
section
namespace Qa.Qd
open Finset
open scoped Classical
noncomputable section
namespace T8
namespace Qb
variable {V : Type} [Fintype V] (S : Qb V)
def Dg2 (E:V->V->Prop) (C:V->Fin S.Δ->Prop) (rV rC:ℝ):Prop:=
 (∀v,(#{w | E v w}+ #{c | C v c}:ℝ)<=rV)/\
 ∀c,(#{v | C v c}:ℝ)<=rC
end Qb
def tot {V:Type} [Fintype V] (E:V->V->Prop):ℕ:= #{p:V×V | E p.1 p.2}
section QgM
variable {V : Type} [Fintype V]
def JG (S:Qb V) (L:ℕ) (δD T δZ:ℝ) (Wmax:ℕ):Prop:=
 ∀(D:SimpleGraph V) (Z W:Finset V),(∀v,(D.degree v:ℝ)<=δD)->
 ((tot D.Adj:ℕ):ℝ)<=T->(#Z:ℝ)<=δZ-> #W<=Wmax->
 ∀u v,u≠v->u∉Z->v∉Z->(S.Qj=true->S.side u=true/\S.side v=false)->
  ∃q:ℕ->V,(∀i<L,S.H.Adj (q i) (q (i+1)))/\q 0=u/\q L=v/\
   (∀i j,i<=L->j<=L->q i=q j->i=j)/\(∀i<L,¬D.Adj (q i) (q (i+1)))/\
   (∀i,0< i->i<L->q i∉W)/\ ∀i,0< i->i<L->q i∉Z
lemma QbA (S:Qb V) (ac gV gC zV TF:ℝ) (L K:ℕ)
  (hPath:JG S L gV TF (zV+2*(ac+gC)) (K*(L+2)))
  (hPc: ∀c,(#{v | c∉S.P v}:ℝ)<=ac) (hε:0<=gV)
  (X:Finset V) (hXK: #X<=K) (π:V->V) (col:V->Fin S.Δ) (c0:Fin S.Δ)
  (hπ: ∀x∈X,π x∈X/\π x≠x/\π (π x)=x/\col (π x)=col x)
  (First:Finset V) (hFX:First⊆X) (hFirst: ∀x∈X,(x∈First↔π x∉First))
  (hside:S.Qj=true-> ∀x∈First,S.side x=true/\S.side (π x)=false)
  (Fe:V->V->Prop) (Fc:V->Fin S.Δ->Prop) (hF:S.Sub Fe Fc) (hFd:S.Dg2 Fe Fc gV gC)
  (hFt:((tot Fe:ℕ):ℝ)<=TF)
  (Zv:Finset V) (hZv:(#Zv:ℝ)<=zV)
  (hc0: ∀x∈X,c0∈S.P x/\ ¬Fc x c0/\col x≠c0)
  (F:Finset V) (hFF:F⊆First) (y:V) (hy:y∈First) (hyF:y∉F) (Q:V->ℕ->V)
  (hI:Inv S L F Q col c0 π X Zv Fe Fc):
  ∃Q',Inv S L (insert y F) Q' col c0 π X Zv Fe Fc:=by
 obtain⟨hP,hend,hint,hed,hcol⟩:=hI
 have hyX:y∈X:=hFX hy
 obtain⟨hπX,hπne,hππ,hπcol⟩:=hπ y hyX
 have hπy:π y∉First:=(hFirst y hyX).1 hy
 set U:Finset V:=F.biUnion λ x=>(range (L+1)).image (Q x) with hU
 set Bad:Fin S.Δ->Finset V:=λ c=>univ.filter λ w=>c∉S.P w\/Fc w c with hBad
 set W:Finset V:=X∪U with hWdef
 set Z:Finset V:=((Zv∪Bad (col y)∪Bad c0).erase y).erase (π y) with hZdef
 have hFcard: #F<=K:=(card_le_card (hFF.trans hFX)).trans hXK
 have hUcard: #U<=K*(L+1):=by
  calc #U<= ∑x∈F,#((range (L+1)).image (Q x)):=card_biUnion_le
   _<= ∑x∈F,(L+1):=sum_le_sum λ x _=>(card_image_le).trans (by simp)
   _= #F*(L+1):=by simp
   _<=K*(L+1):=Nat.mul_le_mul_right _ hFcard
 have hBadcard: ∀c,(#(Bad c):ℝ)<=ac+gC:=by
  intro c
  have h1:Bad c⊆(univ.filter λ w=>c∉S.P w)∪(univ.filter λ w=>Fc w c):=by
   intro w hw;simp only[hBad,mem_filter,mem_univ,true_and,mem_union] at hw⊢;exact hw
  have h2:=(card_le_card h1).trans (card_union_le _ _)
  have h3:(#(Bad c):ℝ)<= #{w | c∉S.P w}+ #{w | Fc w c}:=by
   exact_mod_cast h2
  have h4:=hPc c;have h5:=hFd.2 c;linarith
 have hWcard: #W<=K*(L+2):=by
  have e1: #W<= #X+ #U:=card_union_le _ _;have:K*(L+2)=K+K*(L+1):=by ring
  omega
 have hZcard:(#Z:ℝ)<=zV+2*(ac+gC):=by
  have e1: #Z<= #Zv+ #(Bad (col y))+ #(Bad c0):=by
   refine(card_le_card ((erase_subset _ _).trans (erase_subset _ _))).trans ?_;refine(card_union_le _ _).trans (Nat.add_le_add_right ?_ _);exact card_union_le _ _
  have e2:(#Z:ℝ)<= #Zv+ #(Bad (col y))+ #(Bad c0):=by exact_mod_cast e1
  have h1:=hBadcard (col y);have h2:=hBadcard c0;linarith
 let D:SimpleGraph V:=
  { Adj:=Fe
    symm:=⟨λ u v h=>(hF.1 u v h).2⟩
    loopless:=⟨λ v h=>(S.H.loopless.irrefl v) (hF.1 v v h).1⟩}
 have hDdeg': ∀v,(D.degree v:ℝ)<=gV:=by
  intro v;rw[<-SimpleGraph.card_neighborFinset_eq_degree];have:=(hFd.1 v)
  have h2:(#(D.neighborFinset v):ℝ)<= #{w | Fe v w}:=by
   apply Nat.cast_le.2;apply card_le_card;intro w hw;simp[D] at hw⊢;exact hw
  linarith[(Nat.cast_nonneg _:(0:ℝ)<= #{c | Fc v c})]
 have hDtot:((tot D.Adj:ℕ):ℝ)<=TF:=hFt
 have hyπ:y≠π y:=λ h=>hπne h.symm
 have hyZ:y∉Z:=by
  intro h;rw[hZdef,mem_erase,mem_erase] at h;exact h.2.1 rfl
 have hπyZ:π y∉Z:=by
  intro h;rw[hZdef,mem_erase] at h;exact h.1 rfl
 obtain⟨q,hq1,hq0,hqL,hqinj,hqD,hqW,hqZ⟩:=hPath D Z W hDdeg' hDtot hZcard hWcard y (π y) hyπ
  hyZ hπyZ (λ hb=>⟨(hside hb y hy).1,(hside hb y hy).2⟩)
 have hqW': ∀i,0< i->i<L->q i∉Zv/\q i∉X/\q i∉U/\q i∉Bad (col y)/\q i∉Bad c0:=by
  intro i h0 hl;have hw:=hqW i h0 hl;have hz:=hqZ i h0 hl
  have hny:q i≠y:=λ h=>by
   have:=hqinj i 0 hl.le (by omega) (h.trans hq0.symm);omega
  have hnπ:q i≠π y:=λ h=>by
   have:=hqinj i L hl.le le_rfl (h.trans hqL.symm);omega
  simp only[hWdef,mem_union,not_or] at hw;simp only[hZdef,mem_erase,mem_union,not_and,not_or] at hz;have hz':=hz hnπ hny;exact⟨hz'.1.1,hw.1,hw.2,hz'.1.2,hz'.2⟩
 have hqbad: ∀i,0< i->i<L-> ∀c,q i∉Bad c->c∈S.P (q i)/\ ¬Fc (q i) c:=by
  intro i h0 hl c hc;simp only[hBad,mem_filter,mem_univ,true_and,not_or,not_not] at hc;exact hc
 have hnew: ∀x'∈F,∀i≤L,∀k≤L,q i≠Q x' k:=by
  intro x' hx' i hi k hk h;have hx'First:x'∈First:=hFF hx';have hx'X:x'∈X:=hFX hx'First;obtain⟨hx0,hxL⟩:=hend x' hx';have hneq:y≠x':=λ h=>hyF (h▸hx')
  have hπneq:π y≠x':=by
   intro h';apply hπy;rw[h'];exact hx'First
  by_cases hint0:0< i/\i<L
  · apply(hqW' i hint0.1 hint0.2).2.2.1
    simp only[hU,mem_biUnion,mem_image,mem_range]
    exact⟨x',hx',k,by omega,h.symm⟩
  · have hiend:i=0\/i=L:=by omega
    by_cases hkint:0<k/\k<L
    · have hnot:=(hint x' hx' k hkint.1 hkint.2).2
      rcases hiend with rfl | rfl
      ·rw[hq0] at h;exact hnot (h▸hyX)
      ·rw[hqL] at h;exact hnot (h▸hπX)
    · have hkend:k=0\/k=L:=by omega
      rcases hiend with rfl | rfl<;>rcases hkend with rfl | rfl
      ·rw[hq0,hx0] at h;exact hneq h
      · rw[hq0,hxL] at h
        apply hπy;rw[h,(hπ x' hx'X).2.2.1];exact hx'First
      ·rw[hqL,hx0] at h;exact hπneq h
      · rw[hqL,hxL] at h
        have:=congrArg π h
        rw[hππ,(hπ x' hx'X).2.2.1] at this
        exact hneq this
 refine⟨λ x i=>if x=y then q i else Q x i, ?_, ?_, ?_, ?_, ?_⟩
 · refine⟨?_, ?_, ?_, ?_, ?_, ?_⟩
   · intro x hx x' hx' i hi k hk h
     have hx2:=mem_insert.1 hx
     have hx2':=mem_insert.1 hx'
     by_cases hxy:x=y<;>by_cases hxy':x'=y
     · simp only[hxy,hxy',if_true] at h
       exact⟨hxy.trans hxy'.symm,hqinj i k hi hk h⟩
     · have hxF':x'∈F:=hx2'.resolve_left hxy'
       simp only[hxy,hxy',if_true,if_false] at h
       exact absurd h (hnew x' hxF' i hi k hk)
     · have hxF:x∈F:=hx2.resolve_left hxy
       simp only[hxy,hxy',if_true,if_false] at h
       exact absurd h.symm (hnew x hxF k hk i hi)
     · have hxF:x∈F:=hx2.resolve_left hxy
       have hxF':x'∈F:=hx2'.resolve_left hxy'
       simp only[hxy,hxy',if_false] at h
       exact hP.inj x hxF x' hxF' i hi k hk h
   · intro x hx i hi
     rcases mem_insert.1 hx with rfl | hx
     ·simp only[if_true];exact hq1 i hi
     · have hne:x≠y:=λ h=>hyF (h▸hx)
       simp only[hne,if_false];exact hP.adj x hx i hi
   · intro x hx i hi
     rcases mem_insert.1 hx with rfl | hx
     · simp only[if_true]
       by_cases h0:i=0
       ·rw[h0,hq0];exact(hc0 x hyX).1
       by_cases hl:i=L
       ·rw[hl,hqL];exact(hc0 _ hπX).1
       ·exact(hqbad i (by omega) (by omega) c0 (hqW' i (by omega) (by omega)).2.2.2.2).1
     · have hne:x≠y:=λ h=>hyF (h▸hx)
       simp only[hne,if_false];exact hP.QhI x hx i hi
   · intro x hx i h0 hl
     rcases mem_insert.1 hx with rfl | hx
     · simp only[if_true]
       exact(hqbad i h0 hl _ (hqW' i h0 hl).2.2.2.1).1
     · have hne:x≠y:=λ h=>hyF (h▸hx)
       simp only[hne,if_false];exact hP.Qh7 x hx i h0 hl
   · intro x hx
     rcases mem_insert.1 hx with rfl | hx
     ·exact(hc0 x hyX).2.2
     ·exact hP.ne x hx
   · intro hb x hx
     rcases mem_insert.1 hx with rfl | hx
     ·simp only[if_true,hq0];exact(hside hb x hy).1
     · have hne:x≠y:=λ h=>hyF (h▸hx)
       simp only[hne,if_false];exact hP.Qgo hb x hx
 · intro x hx
   rcases mem_insert.1 hx with rfl | hx
   ·simp only[if_true];exact⟨hq0,hqL⟩
   · have hne:x≠y:=λ h=>hyF (h▸hx)
     simp only[hne,if_false];exact hend x hx
 · intro x hx i h0 hl
   rcases mem_insert.1 hx with rfl | hx
   ·simp only[if_true];exact⟨(hqW' i h0 hl).1,(hqW' i h0 hl).2.1⟩
   · have hne:x≠y:=λ h=>hyF (h▸hx)
     simp only[hne,if_false];exact hint x hx i h0 hl
 · intro x hx i hi
   rcases mem_insert.1 hx with rfl | hx
   ·simp only[if_true];exact hqD i hi
   · have hne:x≠y:=λ h=>hyF (h▸hx)
     simp only[hne,if_false];exact hed x hx i hi
 · intro x hx i h0 hl
   rcases mem_insert.1 hx with rfl | hx
   · simp only[if_true]
     exact⟨(hqbad i h0 hl c0 (hqW' i h0 hl).2.2.2.2).2,(hqbad i h0 hl _ (hqW' i h0 hl).2.2.2.1).2⟩
   · have hne:x≠y:=λ h=>hyF (h▸hx)
     simp only[hne,if_false];exact hcol x hx i h0 hl
lemma J8 (S:Qb V) (ac gV gC zV TF:ℝ) (L K:ℕ)
  (hPath:JG S L gV TF (zV+2*(ac+gC)) (K*(L+2)))
  (hPc: ∀c,(#{v | c∉S.P v}:ℝ)<=ac) (hε:0<=gV)
  (X:Finset V) (hXK: #X<=K) (π:V->V) (col:V->Fin S.Δ) (c0:Fin S.Δ)
  (hπ: ∀x∈X,π x∈X/\π x≠x/\π (π x)=x/\col (π x)=col x)
  (First:Finset V) (hFX:First⊆X) (hFirst: ∀x∈X,(x∈First↔π x∉First))
  (hside:S.Qj=true-> ∀x∈First,S.side x=true/\S.side (π x)=false)
  (Fe:V->V->Prop) (Fc:V->Fin S.Δ->Prop) (hF:S.Sub Fe Fc) (hFd:S.Dg2 Fe Fc gV gC)
  (hFt:((tot Fe:ℕ):ℝ)<=TF)
  (Zv:Finset V) (hZv:(#Zv:ℝ)<=zV)
  (hc0: ∀x∈X,c0∈S.P x/\ ¬Fc x c0/\col x≠c0)
 :
  ∃Q,Inv S L First Q col c0 π X Zv Fe Fc:=by
 have key: ∀F:Finset V,F⊆First-> ∃Q,Inv S L F Q col c0 π X Zv Fe Fc:=by
  intro F
  induction F using Finset.induction_on with
  | empty=>
   intro _
   exact⟨λ x _=>x,⟨by simp,by simp,by simp,by simp,by simp,by simp⟩,by simp,by simp,
    by simp,by simp⟩
  | insert y F hyF ih=>
   intro hs;obtain⟨Q,hQ⟩:=ih ((subset_insert _ _).trans hs)
   exact QbA S ac gV gC zV TF L K hPath hPc hε X hXK π col c0 hπ First hFX hFirst hside Fe Fc hF hFd
    hFt Zv hZv hc0 F ((subset_insert _ _).trans hs) y (hs (mem_insert_self _ _)) hyF Q hQ
 exact key First subset_rfl
end QgM
end T8
end
end Qa.Qd
end
section
namespace Qa.Qd
open Finset
open scoped Classical
noncomputable section
namespace T8
namespace Qb
variable {V : Type} [Fintype V] (S : Qb V)
def Qy {D:FV V S.Δ->FV V S.Δ->Prop} (c:Qg (FV V S.Δ) D) (ψ:Fin c.nW->FV V S.Δ):
  FV V S.Δ⊕Fin c.nW->FV V S.Δ:=
 Sum.elim id ψ
structure ZW {D:FV V S.Δ->FV V S.Δ->Prop} (c:Qg (FV V S.Δ) D) (ψ:Fin c.nW->FV V S.Δ):
  Prop where
 inj: ∀w w',el (ψ w)=el (ψ w')->w=w'
 valid: ∀w,S.Valid (ψ w)
 sep: ∀f x w,Sum.inl x∈c.verts f->Sum.inr w∈c.verts f->el x=el (ψ w)->
  ∃cl,el x=Sum.inr cl
def Zw (E:V->V->Prop) (C:V->Fin S.Δ->Prop) (cap:ℝ)
  (c:Qg (FV V S.Δ) (S.Qc E C)) (ψ:Fin c.nW->FV V S.Δ)
  (tr:Fin c.nR->List (FV V S.Δ×FV V S.Δ)):Prop:=
 S.ZW c ψ/\
 (∀r,(tr r).Nodup/\3<=(tr r).length/\(tr r).length<=5/\
  (tr r).IsChain (λ a b=>a.2=b.1)/\
  (tr r).head?.map Prod.fst=some (S.Qy c ψ (c.rs r))/\
  (tr r).getLast?.map Prod.snd=some (S.Qy c ψ (c.rt r))/\
  ∀a∈tr r,S.Qe a/\ ¬S.lift E C a)/\
 (∀r r' a a',a∈tr r->a'∈tr r'->(r≠r'\/a≠a')->S.base a≠S.base a')/\
 (∀f,∃cyc:List (FV V S.Δ×FV V S.Δ),cyc.toFinset=S.Qm c tr f/\cyc.Nodup/\
  cyc.IsChain (λ a b=>a.2=b.1)/\
  (∀x y,cyc.head? =some x->cyc.getLast? =some y->y.2=x.1)/\
  ∀a∈cyc,∀a'∈cyc,a≠a'->Disjoint (S.ZC a) (S.ZC a'))/\
 S.Dg (S.Zr c tr) (S.QH c tr) cap
end Qb
namespace A2
section T6A
variable {V : Type} [Fintype V]
section QiX
variable (S : Qb V) {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable (c : Qg (FV V S.Δ) (S.Qc E C')) (ψ : Fin c.nW -> FV V S.Δ)
def es (r:Fin c.nR):FV V S.Δ:=S.Qy c ψ (c.rs r)
def et (r:Fin c.nR):FV V S.Δ:=S.Qy c ψ (c.rt r)
def Ql (r:Fin c.nR):ℕ:=ZV (es S c ψ r) (et S c ψ r)
def Mates (r r':Fin c.nR):Prop:= ∃f,Sum.inr r∈c.mem f/\Sum.inr r'∈c.mem f
def WX (r:Fin c.nR):Finset (V⊕Fin S.Δ):=
 (univ.filter λ f:Fin c.nF=>Sum.inr r∈c.mem f).biUnion
  λ f=>(c.verts f).image λ v=>el (S.Qy c ψ v)
variable {S c ψ}
variable {m : ℕ} {β C : ℝ} {μ : ℕ}
lemma Jt (hG:c.Qn μ m β C) (f:Fin c.nF): #(c.mem f)<=3:=by
 obtain⟨-,-,-,-,h5,-⟩:=hG;rcases h5 f with⟨a,b,d,-,-,-,h,-⟩ | ⟨a,b,-,h,-⟩
 ·rw[h];exact card_le_three
 ·rw[h];exact(card_le_two).trans (by norm_num)
lemma J0 (hG:c.Qn μ m β C) (f:Fin c.nF): #(c.verts f)<=3:=by
 have hG':=hG;obtain⟨-,-,-,-,-,-,-,-,h7,-⟩:=hG';rw[h7 f];exact Jt hG f
lemma Ji (hG:c.Qn μ m β C) (r:Fin c.nR):
  #{f:Fin c.nF | Sum.inr r∈c.mem f}<=μ:=by
 obtain⟨h1,-⟩:=hG
 convert h1 (Sum.inr r)
lemma Qcm (hG:c.Qn μ m β C) (r:Fin c.nR): #(WX S c ψ r)<=3*μ:=by
 unfold WX;refine card_biUnion_le.trans ?_
 calc ∑f∈univ.filter (λ f:Fin c.nF=>Sum.inr r∈c.mem f),#((c.verts f).image λ v=>el (S.Qy c ψ v))
    <= ∑f∈univ.filter (λ f:Fin c.nF=>Sum.inr r∈c.mem f),3:=
       sum_le_sum λ f _=>card_image_le.trans (J0 hG f)
  _= #{f:Fin c.nF | Sum.inr r∈c.mem f}*3:=by simp
  _<=μ*3:=Nat.mul_le_mul_right _ (Ji hG r)
  _=3*μ:=by ring
lemma Qck (hG:c.Qn μ m β C) (r:Fin c.nR):
  #{r':Fin c.nR | Mates S c r r'}<=3*μ:=by
 have h1:(univ.filter λ r':Fin c.nR=>Mates S c r r')⊆
   (univ.filter λ f:Fin c.nF=>Sum.inr r∈c.mem f).biUnion
    (λ f=>univ.filter λ r':Fin c.nR=>Sum.inr r'∈c.mem f):=by
  intro r' hr'
  simp only[mem_filter,mem_univ,true_and,mem_biUnion] at hr'⊢
  obtain⟨f,hf1,hf2⟩:=hr'
  exact⟨f,hf1,hf2⟩
 refine(card_le_card h1).trans (card_biUnion_le.trans ?_)
 calc ∑f∈univ.filter (λ f:Fin c.nF=>Sum.inr r∈c.mem f),
       #{r':Fin c.nR | Sum.inr r'∈c.mem f}
    <= ∑f∈univ.filter (λ f:Fin c.nF=>Sum.inr r∈c.mem f),3:=by
       apply sum_le_sum;intro f _
       refine(card_le_card_of_injOn (λ r'=>(Sum.inr r':DA (S.Qc E C')⊕Fin c.nR)) ?_ ?_).trans
        (Jt hG f)
       · intro r' hr'
         simp only[Finset.mem_coe,mem_filter,mem_univ,true_and] at hr'
         exact hr'
       ·intro a _ b _ h;simpa using h
  _= #{f:Fin c.nF | Sum.inr r∈c.mem f}*3:=by simp
  _<=μ*3:=Nat.mul_le_mul_right _ (Ji hG r)
  _=3*μ:=by ring
end QiX
section Qjw
variable (S : Qb V) {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable (c : Qg (FV V S.Δ) (S.Qc E C')) (ψ : Fin c.nW -> FV V S.Δ)
variable (zz : Fin c.nR -> ℕ -> FV V S.Δ)
def Ubk (k:ℕ):Finset (FV V S.Δ×FV V S.Δ):=
 (univ.filter λ r:Fin c.nR=>r.val<k).biUnion λ r=>
  (range (Ql S c ψ r)).image λ i=>(zz r i,zz r (i+1))
def Qk (k:ℕ) (e:V⊕Fin S.Δ):Finset (Fin c.nR×ℕ):=
 ((univ:Finset (Fin c.nR))×ˢ range 6).filter λ p=>
  p.1.val<k/\0<p.2/\p.2<Ql S c ψ p.1/\el (zz p.1 p.2)=e
structure QN (Q:ℝ) (k:ℕ):Prop where
 Zf : ∀ r : Fin c.nR, r.val < k -> zz r 0 = es S c ψ r /\ zz r (Ql S c ψ r) = et S c ψ r
 arcs: ∀r:Fin c.nR,r.val<k-> ∀i<Ql S c ψ r,
  S.Qe (zz r i,zz r (i+1))/\ ¬S.lift E C' (zz r i,zz r (i+1))
 inner: ∀r:Fin c.nR,r.val<k-> ∀i,0< i->i<Ql S c ψ r->
  el (zz r i)≠el (es S c ψ r)/\el (zz r i)≠el (et S c ψ r)/\el (zz r i)∉WX S c ψ r
 dist: ∀r:Fin c.nR,r.val<k-> ∀i j,0< i->i<j->j<Ql S c ψ r->
  el (zz r i)≠el (zz r j)
 sep: ∀r r':Fin c.nR,r'.val<r.val->r.val<k-> ∀i<Ql S c ψ r,∀i'<Ql S c ψ r',
  ep (zz r i,zz r (i+1))≠ep (zz r' i',zz r' (i'+1))
 Qdh: ∀r r':Fin c.nR,r'.val<r.val->r.val<k->Mates S c r r'->
  ∀i,0< i->i<Ql S c ψ r-> ∀j≤Ql S c ψ r',el (zz r i)≠el (zz r' j)
 free: ∀e,(#(Qk S c ψ zz k e):ℝ)<=Q
variable {S c ψ zz}
variable {m : ℕ} {β C : ℝ} {μ : ℕ}
lemma W6 (r:Fin c.nR):Ql S c ψ r<=5:=by
 unfold Ql ZV;have:=Zm (es S c ψ r);have:=Zm (et S c ψ r);omega
end Qjw
section Qh4
variable {S : Qb V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : Qg (FV V S.Δ) (S.Qc E C')} {ψ : Fin c.nW -> FV V S.Δ}
variable {zz : Fin c.nR -> ℕ -> FV V S.Δ} {Q : ℝ} {k : ℕ}
lemma Jx (r:Fin c.nR):3<=Ql S c ψ r:=by
 unfold Ql ZV;omega
lemma Jd (hI:QN S c ψ zz Q k) {r:Fin c.nR} (hr:r.val<k) {a b:ℕ}
  (hb:b<=Ql S c ψ r) (hab:a<b)
  (h:el (zz r a)=el (zz r b)):a=0/\b=Ql S c ψ r:=by
 obtain⟨e0,eL⟩:=hI.Zf r hr
 by_cases ha0:a=0
 · by_cases hbl:b=Ql S c ψ r
   ·exact⟨ha0,hbl⟩
   · exfalso
     have:=(hI.inner r hr b (by omega) (by omega)).1
     apply this
     rw[<-h,ha0,e0]
 · by_cases hbl:b=Ql S c ψ r
   · exfalso
     have:=(hI.inner r hr a (by omega) (by omega)).2.1
     apply this
     rw[h,hbl,eL]
   · exfalso
     exact hI.dist r hr a b (by omega) hab (by omega) h
lemma Jm (hI:QN S c ψ zz Q k) {r:Fin c.nR} (hr:r.val<k) {i j:ℕ}
  (hij:i<j) (hj:j<Ql S c ψ r):
  ep (zz r i,zz r (i+1))≠ep (zz r j,zz r (j+1)):=by
 have h3:=Jx (S:=S) (c:=c) (ψ:=ψ) r
 intro h
 unfold ep at h
 simp only[Sym2.eq_iff] at h
 rcases h with⟨h1,h2⟩ | ⟨h1,h2⟩
 · have:=Jd hI hr (by omega) hij h1
   omega
 · have h2':el (zz r (i+1))=el (zz r j):=h2
   by_cases hij1:i+1=j
   ·
    have h1':el (zz r i)=el (zz r (j+1)):=h1;have:=Jd hI hr (by omega) (by omega:i<j+1) h1'
    omega
   · have:=Jd hI hr (by omega) (by omega:i+1<j) h2'
     omega
end Qh4
section Qiu
variable {μ : ℕ}
variable (S : Qb V) {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable (c : Qg (FV V S.Δ) (S.Qc E C')) (ψ : Fin c.nW -> FV V S.Δ)
variable (zz : Fin c.nR -> ℕ -> FV V S.Δ)
def Qx (r:Fin c.nR):List (FV V S.Δ×FV V S.Δ):=
 (List.range (Ql S c ψ r)).map λ i=>(zz r i,zz r (i+1))
variable {S c ψ zz} {Q : ℝ} {k : ℕ}
lemma Zh {r:Fin c.nR} {a:FV V S.Δ×FV V S.Δ}:
  a∈Qx S c ψ zz r↔ ∃i<Ql S c ψ r,a=(zz r i,zz r (i+1)):=by
 simp only[Qx,List.mem_map,List.mem_range]
 constructor
 ·rintro⟨i,hi,rfl⟩;exact⟨i,hi,rfl⟩
 ·rintro⟨i,hi,rfl⟩;exact⟨i,hi,rfl⟩
lemma Qb7 (hI:QN S c ψ zz Q k) {r:Fin c.nR} (hr:r.val<k):
  (Qx S c ψ zz r).Nodup:=by
 unfold Qx
 apply List.Nodup.map_on _ (List.nodup_range)
 intro i hi j hj h
 simp only[List.mem_range] at hi hj
 by_contra hne
 rcases lt_or_gt_of_ne hne with hl | hl
 ·exact Jm hI hr hl hj (by rw[h])
 ·exact Jm hI hr hl hi (by rw[h])
lemma Qay (r:Fin c.nR):(Qx S c ψ zz r).length=Ql S c ψ r:=by
 simp[Qx]
lemma Qcc (r:Fin c.nR):(Qx S c ψ zz r).IsChain (λ a b=>a.2=b.1):=by
 unfold Qx;refine List.isChain_map_of_isChain (R:=λ i j:ℕ=>i+1=j) _ (λ a b h=> ?_) ?_
 ·simp only;rw[<-h]
 · rw[List.isChain_range]
   intro m hm;rfl
lemma QcO (r:Fin c.nR):
  (Qx S c ψ zz r).head?.map Prod.fst=some (zz r 0):=by
 have h:=Jx (S:=S) (c:=c) (ψ:=ψ) r
 obtain⟨n,hn⟩: ∃n,Ql S c ψ r=n+1:=⟨Ql S c ψ r-1,by omega⟩
 simp[Qx,hn,List.range_succ_eq_map]
lemma Qc7 (r:Fin c.nR):
  (Qx S c ψ zz r).getLast?.map Prod.snd=some (zz r (Ql S c ψ r)):=by
 have h:=Jx (S:=S) (c:=c) (ψ:=ψ) r
 obtain⟨n,hn⟩: ∃n,Ql S c ψ r=n+1:=⟨Ql S c ψ r-1,by omega⟩
 simp[Qx,hn,List.range_succ]
lemma Wy (hI:QN S c ψ zz Q c.nR) {r:Fin c.nR} {a:FV V S.Δ×FV V S.Δ}
  (ha:a∈Qx S c ψ zz r):S.Qe a/\ ¬S.lift E C' a:=by
 obtain⟨i,hi,rfl⟩:=Zh.1 ha
 exact hI.arcs r r.isLt i hi
lemma QaP (hI:QN S c ψ zz Q c.nR) {r r':Fin c.nR} {a a':FV V S.Δ×FV V S.Δ}
  (ha:a∈Qx S c ψ zz r) (ha':a'∈Qx S c ψ zz r') (h:r≠r'\/a≠a'):
  S.base a≠S.base a':=by
 intro hb
 have h1:=Wy hI ha
 have h2:=Wy hI ha'
 have hep:ep a=ep a':=(Qb.QdF S h1.1 h2.1).1 hb
 obtain⟨i,hi,rfl⟩:=Zh.1 ha
 obtain⟨i',hi',rfl⟩:=Zh.1 ha'
 by_cases hrr:r=r'
 · subst hrr
   have hii:i≠i':=by
    rintro rfl;rcases h with h | h
    ·exact h rfl
    ·exact h rfl
   rcases lt_or_gt_of_ne hii with hl | hl
   ·exact Jm hI r.isLt hl hi' hep
   ·exact Jm hI r.isLt hl hi hep.symm
 · rcases lt_or_gt_of_ne (λ e=>hrr (Fin.ext e):r.val≠r'.val) with hl | hl
   ·exact hI.sep r' r hl r'.isLt i' hi' i hi hep.symm
   ·exact hI.sep r r' hl r.isLt i hi i' hi' hep
end Qiu
section Qja
variable (S : Qb V) {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable (c : Qg (FV V S.Δ) (S.Qc E C')) (ψ : Fin c.nW -> FV V S.Δ)
variable (zz : Fin c.nR -> ℕ -> FV V S.Δ)
def Qv:DA (S.Qc E C')⊕Fin c.nR->List (FV V S.Δ×FV V S.Δ)
 | Sum.inl p=>[p.1]
 | Sum.inr r=>Qx S c ψ zz r
variable {S c ψ zz} {Q : ℝ} {k : ℕ}
lemma QfR (α:DA (S.Qc E C')⊕Fin c.nR) (hI:QN S c ψ zz Q c.nR):
  (Qv S c ψ zz α).head?.map Prod.fst=some (S.Qy c ψ (c.src α)):=by
 rcases α with p | r
 ·simp[Qv,Qg.src,Qb.Qy]
 · simp only[Qv,Qg.src]
   rw[QcO]
   rw[(hI.Zf r r.isLt).1];rfl
lemma Qf0 (α:DA (S.Qc E C')⊕Fin c.nR) (hI:QN S c ψ zz Q c.nR):
  (Qv S c ψ zz α).getLast?.map Prod.snd=some (S.Qy c ψ (c.tgt α)):=by
 rcases α with p | r
 ·simp[Qv,Qg.tgt,Qb.Qy]
 · simp only[Qv,Qg.tgt]
   rw[Qc7]
   rw[(hI.Zf r r.isLt).2];rfl
lemma WG (α:DA (S.Qc E C')⊕Fin c.nR):
  (Qv S c ψ zz α).IsChain (λ a b=>a.2=b.1):=by
 rcases α with p | r
 ·simp[Qv]
 ·exact Qcc r
lemma WC (α:DA (S.Qc E C')⊕Fin c.nR) (hI:QN S c ψ zz Q c.nR):
  (Qv S c ψ zz α).Nodup:=by
 rcases α with p | r
 ·simp[Qv]
 ·exact Qb7 hI r.isLt
lemma Qek (α:DA (S.Qc E C')⊕Fin c.nR):Qv S c ψ zz α≠[]:=by
 rcases α with p | r
 ·simp[Qv]
 · intro h
   have:=Qay (S:=S) (c:=c) (ψ:=ψ) (zz:=zz) r
   have h':Qx S c ψ zz r=[]:=h
   rw[h'] at this
   have h3:=Jx (S:=S) (c:=c) (ψ:=ψ) r
   simp at this;omega
lemma QfH (hI:QN S c ψ zz Q c.nR) {α α':DA (S.Qc E C')⊕Fin c.nR} (h:α≠α'):
  List.Disjoint (Qv S c ψ zz α) (Qv S c ψ zz α'):=by
 intro a ha ha'
 rcases α with p | r<;>rcases α' with q | r'
 · simp only[Qv,List.mem_singleton] at ha ha'
   apply h;congr 1;exact Subtype.ext (ha.symm.trans ha')
 · simp only[Qv,List.mem_singleton] at ha
   subst ha
   exact(Wy hI ha').2 p.2
 · simp only[Qv,List.mem_singleton] at ha'
   subst ha'
   exact(Wy hI ha).2 q.2
 · simp only[Qv] at ha ha'
   have:r≠r':=λ e=>h (by rw[e])
   exact QaP hI ha ha' (Or.inl this) rfl
end Qja
section MM6
variable {S : Qb V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : Qg (FV V S.Δ) (S.Qc E C')} {ψ : Fin c.nW -> FV V S.Δ}
variable {m : ℕ} {β C : ℝ} {μ : ℕ}
lemma Q7 {a:FV V S.Δ×FV V S.Δ} (h:S.lift E C' a):S.Qe a:=by
 rcases a with⟨(⟨u,(_ | _)⟩ | d),(⟨v,(_ | _)⟩ | e)⟩<;>simp_all[Qb.lift]
lemma Qfn {x y:FV V S.Δ} (h:S.Qe (x,y)):el x≠el y:=by
 rcases x with⟨u,(_ | _)⟩ | d<;>rcases y with⟨v,(_ | _)⟩ | e<;>
  simp_all[Qb.Qe,el]
 ·intro huv;subst huv;exact S.H.loopless.irrefl _ h.1
lemma mm (hG:c.Qn μ m β C) (hψ:Qb.ZW S c ψ) {f:Fin c.nF} {v v':FV V S.Δ⊕Fin c.nW}
  (hv:v∈c.verts f) (hv':v'∈c.verts f) (hne:v≠v')
  (h:el (S.Qy c ψ v)=el (S.Qy c ψ v')): ∃cl,el (S.Qy c ψ v)=Sum.inr cl:=by
 by_contra hcol
 push Not at hcol
 rcases v with x | w
 · rcases v' with x' | w'
   · simp only[Qb.Qy,Sum.elim_inl,id] at h hcol
     have hxx:x≠x':=λ e=>hne (by rw[e])
     by_cases hD: ∃p:DA (S.Qc E C'),Sum.inl p∈c.mem f
     · obtain⟨p,hp⟩:=hD
       obtain⟨-,-,h3,-⟩:=hG
       obtain⟨w,-,hvf⟩:=h3 f p hp
       rw[hvf] at hv hv'
       simp only[mem_insert,mem_singleton,Sum.inl.injEq,reduceCtorEq,or_false] at hv hv'
       have hlift:S.lift E C' (p.1.1,p.1.2):=p.2
       have harc:S.Qe (p.1.1,p.1.2):=Q7 hlift
       have hne2:=Qfn harc
       rcases hv with rfl | rfl<;>rcases hv' with rfl | rfl
       ·exact hxx rfl
       ·exact hne2 h
       ·exact hne2 h.symm
       ·exact hxx rfl
     · push Not at hD
       obtain⟨-,-,-,h4,-⟩:=hG
       have hall: ∀a∈c.mem f,∃r,a=Sum.inr r:=by
        intro a ha;rcases a with p | r
        ·exact absurd ha (hD p)
        ·exact⟨r,rfl⟩
       have h5: #((c.verts f).filter λ x=> ∃y,x=Sum.inl y)<=1:=by convert h4 f hall
       have h2:({Sum.inl x,Sum.inl x'}:Finset (FV V S.Δ⊕Fin c.nW))⊆
         (c.verts f).filter λ x=> ∃y,x=Sum.inl y:=by
        intro z hz
        simp only[mem_insert,mem_singleton] at hz
        rcases hz with rfl | rfl
        ·exact mem_filter.2 ⟨hv,x,rfl⟩
        ·exact mem_filter.2 ⟨hv',x',rfl⟩
       have h3:=card_le_card h2
       rw[Finset.card_pair (λ e=>hxx (Sum.inl.inj e))] at h3
       omega
   · simp only[Qb.Qy,Sum.elim_inl,Sum.elim_inr,id] at h hcol
     obtain⟨cl,hcl⟩:=hψ.sep f x w' hv hv' h
     exact hcol cl hcl
 · rcases v' with x' | w'
   · simp only[Qb.Qy,Sum.elim_inl,Sum.elim_inr,id] at h hcol
     obtain⟨cl,hcl⟩:=hψ.sep f x' w hv' hv h.symm
     exact hcol cl (h.trans hcl)
   · simp only[Qb.Qy,Sum.elim_inr] at h
     exact hne (by rw[hψ.inj w w' h])
end MM6
section Qig
variable {S : Qb V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : Qg (FV V S.Δ) (S.Qc E C')}
variable {m : ℕ} {β C : ℝ} {μ : ℕ}
lemma QcR {α:Type} [DecidableEq α] {x y z:α} (h: #({x,y,z}:Finset α)=3):
  x≠y/\y≠z/\x≠z:=by
 refine⟨λ e=> ?_,λ e=> ?_,λ e=> ?_⟩
 · subst e
   have: #({x,x,z}:Finset α)<=2:=by
    rw[Finset.insert_eq_of_mem (by simp)];exact card_le_two
   omega
 · subst e
   have: #({x,y,y}:Finset α)<=2:=by
    rw[Finset.insert_eq_of_mem (Finset.mem_singleton_self y)];exact card_le_two
   omega
 · subst e
   have: #({x,y,x}:Finset α)<=2:=by
    rw[Finset.pair_comm,Finset.insert_eq_of_mem (by simp)];exact card_le_two
   omega
lemma Ws (hG:c.Qn μ m β C) (f:Fin c.nF):
  ∃l:List (DA (S.Qc E C')⊕Fin c.nR),(∀α,α∈l↔α∈c.mem f)/\l.Nodup/\
   l.IsChain (λ α β=>c.tgt α=c.src β)/\
   (∀x y,l.head? =some x->l.getLast? =some y->c.tgt y=c.src x)/\
   (∀α∈l,∀β∈l,α≠β->c.src α≠c.src β/\c.tgt α≠c.tgt β)/\l≠[]/\
   ((∃a b d,l=[a,b,d])\/ ∃a b,l=[a,b]):=by
 have hG':=hG
 obtain⟨-,-,-,-,h5,-,-,-,h7,-⟩:=hG'
 have hv:=h7 f
 rcases h5 f with⟨a,b,d,hab,hbd,had,hS,h1,h2,h3⟩ | ⟨a,b,hab,hS,h1,h2⟩
 · have hverts:c.verts f={c.src a,c.src b,c.src d}:=by
    unfold Qg.verts;rw[hS];simp only[Finset.image_insert,Finset.image_singleton,h1,h2,h3];ext z;simp only[mem_union,mem_insert,mem_singleton];tauto
   rw[hverts,hS,card_eq_three.2 ⟨a,b,d,hab,had,hbd,rfl⟩] at hv;obtain⟨s1,s2,s3⟩:=QcR hv;refine⟨[a,b,d], ?_, ?_, ?_, ?_, ?_,by simp,Or.inl ⟨a,b,d,rfl⟩⟩
   ·intro α;rw[hS];simp[or_assoc]
   ·simp[hab,had,hbd]
   ·simp[List.isChain_cons_cons,h1,h2]
   · intro x y hx hy
     simp only[List.head?_cons,Option.some.injEq] at hx
     simp only[List.getLast?_cons_cons,List.getLast?_singleton,Option.some.injEq] at hy
     subst hx;subst hy;exact h3
   · intro α hα β hβ hne
     simp only[List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hα hβ
     rcases hα with rfl | rfl | rfl<;>rcases hβ with rfl | rfl | rfl<;>
      first | exact absurd rfl hne | skip
     ·exact⟨s1,by rw[h1,h2];exact s2⟩
     ·exact⟨s3,by rw[h1,h3];exact s1.symm⟩
     ·exact⟨s1.symm,by rw[h2,h1];exact s2.symm⟩
     ·exact⟨s2,by rw[h2,h3];exact s3.symm⟩
     ·exact⟨s3.symm,by rw[h3,h1];exact s1⟩
     ·exact⟨s2.symm,by rw[h3,h2];exact s3⟩
 · have hverts:c.verts f={c.src a,c.src b}:=by
    unfold Qg.verts;rw[hS];simp only[Finset.image_insert,Finset.image_singleton,h1,h2];ext z;simp only[mem_union,mem_insert,mem_singleton];tauto
   rw[hverts,hS,Finset.card_pair hab] at hv
   have s1:c.src a≠c.src b:=by
    intro e;rw[e,Finset.pair_eq_singleton] at hv;simp at hv
   refine⟨[a,b], ?_, ?_, ?_, ?_, ?_,by simp,Or.inr ⟨a,b,rfl⟩⟩
   ·intro α;rw[hS];simp
   ·simp[hab]
   ·simp[List.isChain_cons_cons,h1]
   · intro x y hx hy
     simp only[List.head?_cons,Option.some.injEq] at hx
     simp only[List.getLast?_cons_cons,List.getLast?_singleton,Option.some.injEq] at hy
     subst hx;subst hy;exact h2
   · intro α hα β hβ hne
     simp only[List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hα hβ
     rcases hα with rfl | rfl<;>rcases hβ with rfl | rfl<;>
      first | exact absurd rfl hne | skip
     ·exact⟨s1,by rw[h1,h2];exact s1.symm⟩
     ·exact⟨s1.symm,by rw[h2,h1];exact s1⟩
end Qig
section VD6
variable {S : Qb V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : Qg (FV V S.Δ) (S.Qc E C')} {ψ : Fin c.nW -> FV V S.Δ}
variable {zz : Fin c.nR -> ℕ -> FV V S.Δ} {Q : ℝ}
variable {m : ℕ} {β C : ℝ} {μ : ℕ}
lemma QP {f:Fin c.nF} {α:DA (S.Qc E C')⊕Fin c.nR} (h:α∈c.mem f):
  c.src α∈c.verts f:=by
 unfold Qg.verts;simp only[Finset.mem_union,Finset.mem_image];exact Or.inl ⟨α,h,rfl⟩
lemma QO {f:Fin c.nF} {α:DA (S.Qc E C')⊕Fin c.nR} (h:α∈c.mem f):
  c.tgt α∈c.verts f:=by
 unfold Qg.verts;simp only[Finset.mem_union,Finset.mem_image];exact Or.inr ⟨α,h,rfl⟩
lemma Zd {f:Fin c.nF} {r':Fin c.nR} (hr':Sum.inr r'∈c.mem f)
  {v:FV V S.Δ⊕Fin c.nW} (hv:v∈c.verts f):el (S.Qy c ψ v)∈WX S c ψ r':=by
 unfold WX
 rw[mem_biUnion]
 exact⟨f,by simp[hr'],by rw[Finset.mem_image];exact⟨v,hv,rfl⟩⟩
lemma JV (hG:c.Qn μ m β C) (hψ:Qb.ZW S c ψ) {f:Fin c.nF} {α α':DA (S.Qc E C')⊕Fin c.nR}
  (hα:α∈c.mem f) (hα':α'∈c.mem f) (hne:α≠α')
  (h:el (S.Qy c ψ (c.src α))=el (S.Qy c ψ (c.src α'))):
  ∃cl,el (S.Qy c ψ (c.src α))=Sum.inr cl:=by
 obtain⟨l,hl1,-,-,-,hl5,-,-⟩:=Ws hG f
 have:=(hl5 α ((hl1 α).2 hα) α' ((hl1 α').2 hα') hne).1
 exact mm hG hψ (QP hα) (QP hα') this h
lemma Qbb (hG:c.Qn μ m β C) (hψ:Qb.ZW S c ψ) {f:Fin c.nF} {α α':DA (S.Qc E C')⊕Fin c.nR}
  (hα:α∈c.mem f) (hα':α'∈c.mem f) (hne:α≠α')
  (h:el (S.Qy c ψ (c.tgt α))=el (S.Qy c ψ (c.tgt α'))):
  ∃cl,el (S.Qy c ψ (c.tgt α))=Sum.inr cl:=by
 obtain⟨l,hl1,-,-,-,hl5,-,-⟩:=Ws hG f
 have:=(hl5 α ((hl1 α).2 hα) α' ((hl1 α').2 hα') hne).2
 exact mm hG hψ (QO hα) (QO hα') this h
lemma Qgb (hG:c.Qn μ m β C) (hψ:Qb.ZW S c ψ) (hI:QN S c ψ zz Q c.nR) {f:Fin c.nF}
  {α α':DA (S.Qc E C')⊕Fin c.nR} (hα:α∈c.mem f) (hα':α'∈c.mem f)
  {a a':FV V S.Δ×FV V S.Δ} (ha:a∈Qv S c ψ zz α) (ha':a'∈Qv S c ψ zz α')
  (hne:a≠a') (h:el a.1=el a'.1): ∃cl,el a.1=Sum.inr cl:=by
 rcases α with p | r<;>rcases α' with q | r'
 · simp only[Qv,List.mem_singleton] at ha ha'
   subst ha;subst ha'
   have hpq:(Sum.inl p:DA (S.Qc E C')⊕Fin c.nR)≠Sum.inl q:=by
    intro e;apply hne;have:=Sum.inl.inj e;rw[this]
   exact JV (ψ:=ψ) hG hψ hα hα' hpq h
 · simp only[Qv,List.mem_singleton] at ha
   subst ha
   obtain⟨i',hi',rfl⟩:=Zh.1 ha'
   by_cases h0:i'=0
   · subst h0
     have:=JV (ψ:=ψ) hG hψ hα hα' (by simp) (by
      simp only[Qg.src,Qb.Qy,Sum.elim_inl,id] at h⊢;rw[h,(hI.Zf r' r'.isLt).1];rfl)
     exact this
   · exfalso
     have hm:=Zd (ψ:=ψ) hα' (QP hα)
     have:=(hI.inner r' r'.isLt i' (by omega) hi').2.2
     apply this
     simp only[Qg.src,Qb.Qy,Sum.elim_inl,id] at hm
     rw[<-h];exact hm
 · simp only[Qv,List.mem_singleton] at ha'
   subst ha'
   obtain⟨i,hi,rfl⟩:=Zh.1 ha
   by_cases h0:i=0
   · subst h0
     have:=JV (ψ:=ψ) hG hψ hα hα' (by simp) (by
      simp only[Qg.src,Qb.Qy,Sum.elim_inl,id] at h⊢;rw[<-h,(hI.Zf r r.isLt).1];rfl)
     obtain⟨cl,hcl⟩:=this
     refine⟨cl, ?_⟩
     show el (zz r 0)=_
     rw[(hI.Zf r r.isLt).1];exact hcl
   · exfalso
     have hm:=Zd (ψ:=ψ) hα (QP hα')
     have:=(hI.inner r r.isLt i (by omega) hi).2.2
     apply this
     simp only[Qg.src,Qb.Qy,Sum.elim_inl,id] at hm
     rw[h];exact hm
 · obtain⟨i,hi,rfl⟩:=Zh.1 ha
   obtain⟨i',hi',rfl⟩:=Zh.1 ha'
   simp only at h
   by_cases hrr:r=r'
   · subst hrr
     have hii:i≠i':=by rintro rfl;exact hne rfl
     exfalso
     rcases lt_or_gt_of_ne hii with hl | hl
     ·have:=Jd hI r.isLt (by omega) hl h;omega
     ·have:=Jd hI r.isLt (by omega) hl h.symm;omega
   · have hmate:Mates S c r r':=⟨f,hα,hα'⟩
     have hmate':Mates S c r' r:=⟨f,hα',hα⟩
     have hα_ne:(Sum.inr r:DA (S.Qc E C')⊕Fin c.nR)≠Sum.inr r':=λ e=>hrr (Sum.inr.inj e)
     by_cases h0:i=0
     · by_cases h0':i'=0
       · subst h0;subst h0'
         rw[(hI.Zf r r.isLt).1,(hI.Zf r' r'.isLt).1] at h
         show ∃cl,el (zz r 0)=_
         rw[(hI.Zf r r.isLt).1]
         exact JV (ψ:=ψ) hG hψ hα hα' hα_ne h
       · exfalso
         have hm:=Zd (ψ:=ψ) hα' (QP hα)
         have:=(hI.inner r' r'.isLt i' (by omega) hi').2.2
         apply this
         subst h0
         rw[(hI.Zf r r.isLt).1] at h
         simp only[Qg.src] at hm
         rw[<-h];exact hm
     · by_cases h0':i'=0
       · exfalso
         have hm:=Zd (ψ:=ψ) hα (QP hα')
         have:=(hI.inner r r.isLt i (by omega) hi).2.2
         apply this
         subst h0'
         rw[(hI.Zf r' r'.isLt).1] at h
         simp only[Qg.src] at hm
         rw[h];exact hm
       · exfalso
         rcases lt_or_gt_of_ne (λ e=>hrr (Fin.ext e):r.val≠r'.val) with hl | hl
         ·exact hI.Qdh r' r hl r'.isLt hmate' i' (by omega) hi' i (by omega) h.symm
         ·exact hI.Qdh r r' hl r.isLt hmate i (by omega) hi i' (by omega) h
lemma Qfj (hG:c.Qn μ m β C) (hψ:Qb.ZW S c ψ) (hI:QN S c ψ zz Q c.nR) {f:Fin c.nF}
  {α α':DA (S.Qc E C')⊕Fin c.nR} (hα:α∈c.mem f) (hα':α'∈c.mem f)
  {a a':FV V S.Δ×FV V S.Δ} (ha:a∈Qv S c ψ zz α) (ha':a'∈Qv S c ψ zz α')
  (hne:a≠a') (h:el a.2=el a'.2): ∃cl,el a.2=Sum.inr cl:=by
 rcases α with p | r<;>rcases α' with q | r'
 · simp only[Qv,List.mem_singleton] at ha ha'
   subst ha;subst ha'
   have hpq:(Sum.inl p:DA (S.Qc E C')⊕Fin c.nR)≠Sum.inl q:=by
    intro e;apply hne;have:=Sum.inl.inj e;rw[this]
   exact Qbb (ψ:=ψ) hG hψ hα hα' hpq h
 · simp only[Qv,List.mem_singleton] at ha
   subst ha
   obtain⟨i',hi',rfl⟩:=Zh.1 ha'
   by_cases h0:i'+1=Ql S c ψ r'
   · simp only at h
     rw[h0,(hI.Zf r' r'.isLt).2] at h
     exact Qbb (ψ:=ψ) hG hψ hα hα' (by simp) h
   · exfalso
     have hm:=Zd (ψ:=ψ) hα' (QO hα)
     have:=(hI.inner r' r'.isLt (i'+1) (by omega) (by omega)).2.2
     apply this
     simp only[Qg.tgt,Qb.Qy,Sum.elim_inl,id] at hm
     simp only at h
     rw[<-h];exact hm
 · simp only[Qv,List.mem_singleton] at ha'
   subst ha'
   obtain⟨i,hi,rfl⟩:=Zh.1 ha
   by_cases h0:i+1=Ql S c ψ r
   · have h':el (et S c ψ r)=el (q.1).2:=by
      simp only at h;rw[h0,(hI.Zf r r.isLt).2] at h;exact h
     obtain⟨cl,hcl⟩:=Qbb (ψ:=ψ) hG hψ hα hα' (by simp) h'
     refine⟨cl, ?_⟩;show el (zz r (i+1))=_;rw[h0,(hI.Zf r r.isLt).2];exact hcl
   · exfalso
     have hm:=Zd (ψ:=ψ) hα (QO hα')
     have:=(hI.inner r r.isLt (i+1) (by omega) (by omega)).2.2
     apply this
     simp only[Qg.tgt,Qb.Qy,Sum.elim_inl,id] at hm
     simp only at h
     rw[h];exact hm
 · obtain⟨i,hi,rfl⟩:=Zh.1 ha
   obtain⟨i',hi',rfl⟩:=Zh.1 ha'
   simp only at h
   by_cases hrr:r=r'
   · subst hrr
     have hii:i≠i':=by rintro rfl;exact hne rfl
     exfalso
     rcases lt_or_gt_of_ne hii with hl | hl
     ·have:=Jd hI r.isLt (by omega) (by omega:i+1< i'+1) h;omega
     ·have:=Jd hI r.isLt (by omega) (by omega:i'+1< i+1) h.symm;omega
   · have hmate:Mates S c r r':=⟨f,hα,hα'⟩
     have hmate':Mates S c r' r:=⟨f,hα',hα⟩
     have hα_ne:(Sum.inr r:DA (S.Qc E C')⊕Fin c.nR)≠Sum.inr r':=λ e=>hrr (Sum.inr.inj e)
     by_cases h0:i+1=Ql S c ψ r
     · by_cases h0':i'+1=Ql S c ψ r'
       · rw[h0,(hI.Zf r r.isLt).2] at h⊢
         rw[h0',(hI.Zf r' r'.isLt).2] at h
         exact Qbb (ψ:=ψ) hG hψ hα hα' hα_ne h
       · exfalso
         have hm:=Zd (ψ:=ψ) hα' (QO hα)
         have:=(hI.inner r' r'.isLt (i'+1) (by omega) (by omega)).2.2
         apply this
         rw[h0,(hI.Zf r r.isLt).2] at h
         simp only[Qg.tgt] at hm
         rw[<-h];exact hm
     · by_cases h0':i'+1=Ql S c ψ r'
       · exfalso
         have hm:=Zd (ψ:=ψ) hα (QO hα')
         have:=(hI.inner r r.isLt (i+1) (by omega) (by omega)).2.2
         apply this
         rw[h0',(hI.Zf r' r'.isLt).2] at h
         simp only[Qg.tgt] at hm
         rw[h];exact hm
       · exfalso
         rcases lt_or_gt_of_ne (λ e=>hrr (Fin.ext e):r.val≠r'.val) with hl | hl
         ·exact hI.Qdh r' r hl r'.isLt hmate' (i'+1) (by omega) (by omega) (i+1) (by omega) h.symm
         ·exact hI.Qdh r r' hl r.isLt hmate (i+1) (by omega) (by omega) (i'+1) (by omega) h
end VD6
section Qie
variable {S : Qb V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : Qg (FV V S.Δ) (S.Qc E C')} {ψ : Fin c.nW -> FV V S.Δ}
variable {zz : Fin c.nR -> ℕ -> FV V S.Δ} {Q : ℝ}
variable {m : ℕ} {β C : ℝ} {μ : ℕ}
lemma Qdm {α:Type} {cyc:List (α×α)} (hch:cyc.IsChain (λ a b=>a.2=b.1))
  (hcl: ∀x y,cyc.head? =some x->cyc.getLast? =some y->y.2=x.1):
  ∀a∈cyc,∃b∈cyc,a.2=b.1:=by
 intro a ha
 obtain⟨l1,l2,rfl⟩:=List.append_of_mem ha
 cases l2 with
 | nil=>
  cases l1 with
  | nil=>exact⟨a,by simp,hcl a a (by simp) (by simp)⟩
  | cons x l1'=>
   refine⟨x,by simp,hcl x a (by simp) (by rw[List.getLast?_append];simp)⟩
 | cons b l2'=>
  have h1:=List.IsChain.right_of_append hch;exact⟨b,by simp,(List.isChain_cons_cons.1 h1).1⟩
lemma Qbf {a:FV V S.Δ×FV V S.Δ} (h:S.ZC a≠∅):
  ∃u v,a=(Sum.inl (u,false),Sum.inl (v,true)):=by
 rcases a with⟨(⟨u,(_ | _)⟩ | d),(⟨v,(_ | _)⟩ | e)⟩<;>simp_all[Qb.ZC]
lemma QcC (hG:c.Qn μ m β C) (hψ:Qb.ZW S c ψ) (hI:QN S c ψ zz Q c.nR) {f:Fin c.nF}
  {cyc:List (FV V S.Δ×FV V S.Δ)}
  (hmem: ∀a∈cyc,∃α∈c.mem f,a∈Qv S c ψ zz α)
  (hch:cyc.IsChain (λ a b=>a.2=b.1))
  (hcl: ∀x y,cyc.head? =some x->cyc.getLast? =some y->y.2=x.1):
  ∀a∈cyc,∀a'∈cyc,a≠a'->Disjoint (S.ZC a) (S.ZC a'):=by
 have hV1: ∀a∈cyc,∀b∈cyc,a≠b->el a.1=el b.1-> ∃cl,el a.1=Sum.inr cl:=by
  intro a ha b hb hne h;obtain⟨α,hα,haα⟩:=hmem a ha;obtain⟨α',hα',hbα⟩:=hmem b hb;exact Qgb hG hψ hI hα hα' haα hbα hne h
 have hV2: ∀a∈cyc,∀b∈cyc,a≠b->el a.2=el b.2-> ∃cl,el a.2=Sum.inr cl:=by
  intro a ha b hb hne h;obtain⟨α,hα,haα⟩:=hmem a ha;obtain⟨α',hα',hbα⟩:=hmem b hb;exact Qfj hG hψ hI hα hα' haα hbα hne h
 have hsucc:=Qdm hch hcl
 intro a ha a' ha' hne
 by_cases e1:S.ZC a=∅
 ·rw[e1];exact Finset.disjoint_empty_left _
 by_cases e2:S.ZC a'=∅
 ·rw[e2];exact Finset.disjoint_empty_right _
 obtain⟨u,v,rfl⟩:=Qbf e1
 obtain⟨u',v',rfl⟩:=Qbf e2
 simp only[Qb.ZC]
 have huu:u≠u':=by
  rintro rfl;obtain⟨cl,hcl'⟩:=hV1 _ ha _ ha' hne rfl;simp[el] at hcl'
 have hvv:v≠v':=by
  rintro rfl;obtain⟨cl,hcl'⟩:=hV2 _ ha _ ha' hne rfl;simp[el] at hcl'
 have huv':u≠v':=by
  rintro rfl;obtain⟨b,hb,hb2⟩:=hsucc _ ha'
  have hbne:(Sum.inl (u,false),Sum.inl (v,true))≠b:=by
   rintro rfl;simp at hb2
  obtain⟨cl,hcl'⟩:=hV1 _ ha _ hb hbne (by rw[<-hb2];rfl)
  simp[el] at hcl'
 have hvu':v≠u':=by
  rintro rfl;obtain⟨b,hb,hb2⟩:=hsucc _ ha
  have hbne:b≠(Sum.inl (v,false),Sum.inl (v',true)):=by
   rintro rfl;simp at hb2
  obtain⟨cl,hcl'⟩:=hV1 _ hb _ ha' hbne (by rw[<-hb2];rfl)
  rw[<-hb2] at hcl';simp[el] at hcl'
 rw[Finset.disjoint_left]
 intro z hz hz'
 simp only[mem_insert,mem_singleton] at hz hz'
 rcases hz with rfl | rfl<;>rcases hz' with h | h
 ·exact huu h
 ·exact huv' h
 ·exact hvu' h
 ·exact hvv h
end Qie
section Qg8
variable {S : Qb V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : Qg (FV V S.Δ) (S.Qc E C')} {ψ : Fin c.nW -> FV V S.Δ}
variable {zz : Fin c.nR -> ℕ -> FV V S.Δ} {Q : ℝ}
variable {m : ℕ} {β C : ℝ} {μ : ℕ}
lemma Jb (hI:QN S c ψ zz Q c.nR) {α β':DA (S.Qc E C')⊕Fin c.nR}
  (h:c.tgt α=c.src β'):
  ∀x∈(Qv S c ψ zz α).getLast?,∀y∈(Qv S c ψ zz β').head?,x.2=y.1:=by
 intro x hx y hy
 have h1:=Qf0 (ψ:=ψ) α hI
 have h2:=QfR (ψ:=ψ) β' hI
 rw[hx] at h1;rw[hy] at h2
 simp only[Option.map_some,Option.some.injEq] at h1 h2
 rw[h1,h2,h]
lemma QcW (f:Fin c.nF) (l:List (DA (S.Qc E C')⊕Fin c.nR))
  (hl: ∀α,α∈l↔α∈c.mem f):
  S.Qm c (Qx S c ψ zz) f=(l.flatMap (Qv S c ψ zz)).toFinset:=by
 ext a
 simp only[Qb.Qm,mem_biUnion,List.mem_toFinset,List.mem_flatMap]
 constructor
 · rintro⟨α,hα,ha⟩
   refine⟨α,(hl α).2 hα, ?_⟩
   rcases α with p | r<;>simpa[Qv] using ha
 · rintro⟨α,hα,ha⟩
   refine⟨α,(hl α).1 hα, ?_⟩
   rcases α with p | r<;>simpa[Qv] using ha
lemma Qcu (hI:QN S c ψ zz Q c.nR) {α β':DA (S.Qc E C')⊕Fin c.nR} (h:α≠β'):
  ∀x∈Qv S c ψ zz α,∀y∈Qv S c ψ zz β',x≠y:=
 λ x hx y hy e=>QfH hI h hx (e▸hy)
lemma Qin (hG:c.Qn μ m β C) (hψ:Qb.ZW S c ψ) (hI:QN S c ψ zz Q c.nR) (f:Fin c.nF):
  ∃cyc:List (FV V S.Δ×FV V S.Δ),cyc.toFinset=S.Qm c (Qx S c ψ zz) f/\cyc.Nodup/\
   cyc.IsChain (λ a b=>a.2=b.1)/\
   (∀x y,cyc.head? =some x->cyc.getLast? =some y->y.2=x.1)/\
   ∀a∈cyc,∀a'∈cyc,a≠a'->Disjoint (S.ZC a) (S.ZC a'):=by
 obtain⟨l,hl1,hl2,hl3,hl4,hl5,hl6,hl7⟩:=Ws hG f
 have hmemf: ∀a∈l.flatMap (Qv S c ψ zz),∃α∈c.mem f,a∈Qv S c ψ zz α:=by
  intro a ha;rw[List.mem_flatMap] at ha;obtain⟨α,hα,ha⟩:=ha;exact⟨α,(hl1 α).1 hα,ha⟩
 have hne:=λ α=>Qek (S:=S) (c:=c) (ψ:=ψ) (zz:=zz) α
 rcases hl7 with⟨a,b,d,rfl⟩ | ⟨a,b,rfl⟩
 · have hab:a≠b:=by intro e;subst e;simp at hl2
   have had:a≠d:=by intro e;subst e;simp at hl2
   have hbd:b≠d:=by intro e;subst e;simp at hl2
   have hc1:c.tgt a=c.src b:=(List.isChain_cons_cons.1 hl3).1
   have hc2:c.tgt b=c.src d:=(List.isChain_cons_cons.1 (List.isChain_cons_cons.1 hl3).2).1
   have hc3:c.tgt d=c.src a:=hl4 a d rfl (by simp)
   have hcyc:[a,b,d].flatMap (Qv S c ψ zz)=Qv S c ψ zz a++Qv S c ψ zz b++Qv S c ψ zz d:=by
    simp[List.flatMap_cons,List.append_assoc]
   have hch:(Qv S c ψ zz a++Qv S c ψ zz b++Qv S c ψ zz d).IsChain (λ a b=>a.2=b.1):=by
    refine List.IsChain.append (List.IsChain.append (WG a) (WG b)
     (Jb hI hc1)) (WG d) ?_
    intro x hx y hy;rw[List.getLast?_append_of_ne_nil _ (hne b)] at hx;exact Jb hI hc2 x hx y hy
   have hcl: ∀x y,(Qv S c ψ zz a++Qv S c ψ zz b++Qv S c ψ zz d).head? =some x->
     (Qv S c ψ zz a++Qv S c ψ zz b++Qv S c ψ zz d).getLast? =some y->y.2=x.1:=by
    intro x y hx hy
    rw[List.head?_append_of_ne_nil _ (by simp[hne a]),List.head?_append_of_ne_nil _ (hne a)] at hx
    rw[List.getLast?_append_of_ne_nil _ (hne d)] at hy
    exact(Jb hI hc3 y hy x hx)
   rw[hcyc] at hmemf
   refine⟨Qv S c ψ zz a++Qv S c ψ zz b++Qv S c ψ zz d, ?_, ?_,hch,hcl,
    QcC hG hψ hI hmemf hch hcl⟩
   ·rw[QcW f [a,b,d] hl1,hcyc]
   · rw[List.nodup_append,List.nodup_append]
     refine⟨⟨WC a hI,WC b hI,Qcu hI hab⟩,WC d hI, ?_⟩
     intro x hx y hy
     simp only[List.mem_append] at hx
     rcases hx with hx | hx
     ·exact Qcu hI had x hx y hy
     ·exact Qcu hI hbd x hx y hy
 · have hab:a≠b:=by intro e;subst e;simp at hl2
   have hc1:c.tgt a=c.src b:=(List.isChain_cons_cons.1 hl3).1
   have hc2:c.tgt b=c.src a:=hl4 a b rfl (by simp)
   have hcyc:[a,b].flatMap (Qv S c ψ zz)=Qv S c ψ zz a++Qv S c ψ zz b:=by
    simp[List.flatMap_cons]
   have hch:(Qv S c ψ zz a++Qv S c ψ zz b).IsChain (λ a b=>a.2=b.1):=
    List.IsChain.append (WG a) (WG b) (Jb hI hc1)
   have hcl: ∀x y,(Qv S c ψ zz a++Qv S c ψ zz b).head? =some x->
     (Qv S c ψ zz a++Qv S c ψ zz b).getLast? =some y->y.2=x.1:=by
    intro x y hx hy
    rw[List.head?_append_of_ne_nil _ (hne a)] at hx
    rw[List.getLast?_append_of_ne_nil _ (hne b)] at hy
    exact(Jb hI hc2 y hy x hx)
   rw[hcyc] at hmemf
   refine⟨Qv S c ψ zz a++Qv S c ψ zz b, ?_, ?_,hch,hcl,QcC hG hψ hI hmemf hch hcl⟩
   ·rw[QcW f [a,b] hl1,hcyc]
   · rw[List.nodup_append]
     exact⟨WC a hI,WC b hI,Qcu hI hab⟩
end Qg8
section Qjv
variable {V : Type} [Fintype V]
variable {S : Qb V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : Qg (FV V S.Δ) (S.Qc E C')} {ψ : Fin c.nW -> FV V S.Δ}
variable {m : ℕ} {β C : ℝ} {μ : ℕ}
lemma Qey (hG:c.Qn μ m β C) (hψ:Qb.ZW S c ψ) (r:Fin c.nR):
  S.Valid (es S c ψ r)/\S.Valid (et S c ψ r):=by
 have hG':=hG
 obtain⟨-,-,-,-,-,-,-,-,-,h10⟩:=hG'
 have key: ∀x:FV V S.Δ,(∃p:DA (S.Qc E C'),p.1.1=x\/p.1.2=x)->S.Valid x:=by
  rintro x ⟨p,hp⟩;have:=(Qb.Q2 S (Q7 (p.2:S.lift E C' (p.1.1,p.1.2)))).2;rcases hp with rfl | rfl
  ·exact this.1
  ·exact this.2
 constructor
 · unfold es
   rcases h:c.rs r with x | w
   ·exact key x (h10 r x (Or.inl h))
   ·simp only[Qb.Qy,Sum.elim_inr];exact hψ.valid w
 · unfold et
   rcases h:c.rt r with x | w
   ·exact key x (h10 r x (Or.inr h))
   ·simp only[Qb.Qy,Sum.elim_inr];exact hψ.valid w
end Qjv
end T6A
section QiP
variable {V : Type} [Fintype V]
variable {S : Qb V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : Qg (FV V S.Δ) (S.Qc E C')} {ψ : Fin c.nW -> FV V S.Δ}
variable {zz : Fin c.nR -> ℕ -> FV V S.Δ} {Q : ℝ} {k : ℕ}
variable {m : ℕ} {β C : ℝ}
lemma Qc3 (g:FV V S.Δ⊕Fin c.nW):
  (#{r:Fin c.nR | c.rs r=g}:ℝ)+ #{r:Fin c.nR | c.rt r=g}<=
   #(univ.filter λ a:DA (S.Qc E C')⊕Fin c.nR=>c.src a=g)+
   #(univ.filter λ a:DA (S.Qc E C')⊕Fin c.nR=>c.tgt a=g):=by
 have a1: #{r:Fin c.nR | c.rs r=g}<=
   #(univ.filter λ a:DA (S.Qc E C')⊕Fin c.nR=>c.src a=g):=by
  refine card_le_card_of_injOn (λ r=>(Sum.inr r:DA (S.Qc E C')⊕Fin c.nR)) ?_ ?_
  · intro r hr
    simp only[Finset.mem_coe,mem_filter,mem_univ,true_and] at hr
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_univ _,hr⟩)
  ·intro a _ b _ h;simpa using h
 have a2: #{r:Fin c.nR | c.rt r=g}<=
   #(univ.filter λ a:DA (S.Qc E C')⊕Fin c.nR=>c.tgt a=g):=by
  refine card_le_card_of_injOn (λ r=>(Sum.inr r:DA (S.Qc E C')⊕Fin c.nR)) ?_ ?_
  · intro r hr
    simp only[Finset.mem_coe,mem_filter,mem_univ,true_and] at hr
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_univ _,hr⟩)
  ·intro a _ b _ h;simpa using h
 have a1':=(Nat.cast_le (α:=ℝ)).2 a1
 have a2':=(Nat.cast_le (α:=ℝ)).2 a2
 linarith
lemma Qcl (Gs:Finset (FV V S.Δ⊕Fin c.nW)) (e:V⊕Fin S.Δ)
  (hGs: ∀g,el (S.Qy c ψ g)=e->g∈Gs) (bd:FV V S.Δ⊕Fin c.nW->ℝ)
  (hbd: ∀g∈Gs,(#(univ.filter λ a:DA (S.Qc E C')⊕Fin c.nR=>c.src a=g):ℝ)+
   #(univ.filter λ a:DA (S.Qc E C')⊕Fin c.nR=>c.tgt a=g)<=bd g):
  (#{r:Fin c.nR | el (es S c ψ r)=e}:ℝ)+
   #{r:Fin c.nR | el (et S c ψ r)=e}<= ∑g∈Gs,bd g:=by
 have hs: #{r:Fin c.nR | el (es S c ψ r)=e}<=
   ∑g∈Gs,#{r:Fin c.nR | c.rs r=g}:=by
  rw[Finset.card_eq_sum_card_fiberwise (f:=λ r:Fin c.nR=>c.rs r) (t:=Gs)]
  ·exact sum_le_sum λ g _=>card_le_card (by intro r hr;simp only[mem_filter,mem_univ,true_and] at hr⊢;exact hr.2)
  · intro r hr
    simp only[mem_filter,mem_univ,true_and,Finset.mem_coe] at hr⊢
    exact hGs _ hr
 have ht: #{r:Fin c.nR | el (et S c ψ r)=e}<=
   ∑g∈Gs,#{r:Fin c.nR | c.rt r=g}:=by
  rw[Finset.card_eq_sum_card_fiberwise (f:=λ r:Fin c.nR=>c.rt r) (t:=Gs)]
  ·exact sum_le_sum λ g _=>card_le_card (by intro r hr;simp only[mem_filter,mem_univ,true_and] at hr⊢;exact hr.2)
  · intro r hr
    simp only[mem_filter,mem_univ,true_and,Finset.mem_coe] at hr⊢
    exact hGs _ hr
 have hs':(#{r:Fin c.nR | el (es S c ψ r)=e}:ℝ)<=
   ∑g∈Gs,(#{r:Fin c.nR | c.rs r=g}:ℝ):=by exact_mod_cast hs
 have ht':(#{r:Fin c.nR | el (et S c ψ r)=e}:ℝ)<=
   ∑g∈Gs,(#{r:Fin c.nR | c.rt r=g}:ℝ):=by exact_mod_cast ht
 have hsum: ∑g∈Gs,((#{r:Fin c.nR | c.rs r=g}:ℝ)+
   #{r:Fin c.nR | c.rt r=g})<= ∑g∈Gs,bd g:=
  sum_le_sum λ g hg=>(Qc3 g).trans (hbd g hg)
 rw[sum_add_distrib] at hsum
 linarith
lemma Qdy (hψ:Qb.ZW S c ψ) {BX B:ℝ}
  (ZA: ∀x:FV V S.Δ,(#(univ.filter λ a:DA (S.Qc E C')⊕Fin c.nR=>c.src a=Sum.inl x):ℝ)+
   #(univ.filter λ a:DA (S.Qc E C')⊕Fin c.nR=>c.tgt a=Sum.inl x)<=BX)
  (hB: ∀w:Fin c.nW,(#(univ.filter λ a:DA (S.Qc E C')⊕Fin c.nR=>c.src a=Sum.inr w):ℝ)+
   #(univ.filter λ a:DA (S.Qc E C')⊕Fin c.nR=>c.tgt a=Sum.inr w)<=B) (hB0:0<=B)
  (v:V):
  (#{r:Fin c.nR | el (es S c ψ r)=Sum.inl v}:ℝ)+
   #{r:Fin c.nR | el (et S c ψ r)=Sum.inl v}<=2*BX+B:=by
 set G1:Finset (FV V S.Δ⊕Fin c.nW):={Sum.inl (Sum.inl (v,false)),Sum.inl (Sum.inl (v,true))}
 set G2:Finset (FV V S.Δ⊕Fin c.nW):=(univ.filter λ w=>el (ψ w)=Sum.inl v).image Sum.inr
 have hG2: #G2<=1:=by
  refine card_image_le.trans ?_;rw[Finset.card_le_one];intro a ha b hb;exact hψ.inj a b ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
 have hdisj:Disjoint G1 G2:=by
  rw[disjoint_left];intro g h1 h2;simp only[G1,G2,mem_insert,mem_singleton,mem_image] at h1 h2;obtain⟨w,-,rfl⟩:=h2;rcases h1 with h | h<;>exact Sum.inr_ne_inl h
 let bd:FV V S.Δ⊕Fin c.nW->ℝ:=λ g=>Sum.elim (λ _=>BX) (λ _=>B) g
 have key:=Qcl (S:=S) (c:=c) (ψ:=ψ) (G1∪G2) (Sum.inl v) (by
  intro g hg;rcases g with x | w
  · apply mem_union_left
    simp only[Qb.Qy,Sum.elim_inl,id] at hg
    rcases x with⟨u,b⟩ | k
    · simp only[el,Sum.inl.injEq] at hg
      subst hg
      cases b<;>simp[G1]
    ·simp[el] at hg
  · apply mem_union_right
    simp only[Qb.Qy,Sum.elim_inr] at hg
    simp only[G2,mem_image,mem_filter,mem_univ,true_and]
    exact⟨w,hg,rfl⟩) bd (by
  intro g _;rcases g with x | w
  ·exact ZA x
  ·exact hB w)
 rw[sum_union hdisj] at key
 have s1: ∑g∈G1,bd g<=2*BX:=by
  have: ∑g∈G1,bd g<= #G1•BX:=by
   apply sum_le_card_nsmul;intro g hg;simp only[G1,mem_insert,mem_singleton] at hg;rcases hg with rfl | rfl<;>simp[bd]
  refine this.trans ?_;rw[nsmul_eq_mul];have hc:(#G1:ℝ)<=2:=by exact_mod_cast card_le_two
  have QeA:0<=BX:=le_trans (by positivity) (ZA (Sum.inl (v,false)))
  nlinarith
 have s2: ∑g∈G2,bd g<=B:=by
  have: ∑g∈G2,bd g<= #G2•B:=by
   apply sum_le_card_nsmul;intro g hg;simp only[G2,mem_image] at hg;obtain⟨w,-,rfl⟩:=hg;simp[bd]
  refine this.trans ?_;rw[nsmul_eq_mul];have hc:(#G2:ℝ)<=1:=by exact_mod_cast hG2
  nlinarith
 linarith
end QiP
section Qg7
variable {V : Type} [Fintype V]
lemma Qa6 (A:Finset V) (Forb:ℕ->Finset V) (M:ℕ):
  ∀n:ℕ,(∀i<n,#(Forb i)<=M)->M+n< #A->
  ∃g:ℕ->V,(∀i<n,g i∈A/\g i∉Forb i)/\ ∀i<n,∀j<n,g i=g j->i=j:=by
 intro n
 induction n with
 | zero=>
  intro _ hA;obtain⟨a,-⟩:=Finset.card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hA);exact⟨λ _=>a,λ i hi=>absurd hi (by omega),λ i hi=>absurd hi (by omega)⟩
 | succ n ih=>
  intro hF hA;obtain⟨g,hg1,hg2⟩:=ih (λ i hi=>hF i (by omega)) (by omega)
  have hlt: #(Forb n∪(range n).image g)< #A:=by
   have h1:=card_union_le (Forb n) ((range n).image g);have h2: #((range n).image g)<=n:=card_image_le.trans (by simp)
   have h3:=hF n (by omega)
   omega
  obtain⟨x,hxA,hx⟩:=Finset.exists_mem_notMem_of_card_lt_card hlt;simp only[mem_union,mem_image,mem_range,not_or,not_exists,not_and] at hx;refine⟨λ i=>if i=n then x else g i, ?_, ?_⟩
  · intro i hi
    by_cases h:i=n
    ·simp only[h,if_true];exact⟨hxA,hx.1⟩
    ·simp only[h,if_false];exact hg1 i (by omega)
  · intro i hi j hj hij
    by_cases h1:i=n<;>by_cases h2:j=n
    ·omega
    · simp only[h1,h2,if_true,if_false] at hij
      exact absurd hij.symm (hx.2 j (by omega))
    · simp only[h1,h2,if_true,if_false] at hij
      exact absurd hij (hx.2 i (by omega))
    · simp only[h1,h2,if_false] at hij
      exact hg2 i (by omega) j (by omega) hij
end Qg7
section Qjq
variable {V : Type} [Fintype V]
variable {S : Qb V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : Qg (FV V S.Δ) (S.Qc E C')}
def oel (g:FV V S.Δ⊕Fin c.nW):Option (V⊕Fin S.Δ):=Sum.elim (λ x=>some (el x)) (λ _=>none) g
def W0 (c:Qg (FV V S.Δ) (S.Qc E C')) (w:Fin c.nW):Finset V:=
 univ.filter λ v=> ∃f,Sum.inr w∈c.verts f/\ ∃x,Sum.inl x∈c.verts f/\el x=Sum.inl v
end Qjq
end A2
end T8
end
end Qa.Qd
end
section
namespace Qa.Qd
open Finset
open scoped Classical
noncomputable section
namespace T8
namespace A2
section Qdl
variable {V : Type} [Fintype V] {S : Qb V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : Qg (FV V S.Δ) (S.Qc E C')} {ψ : Fin c.nW -> FV V S.Δ}
variable {tr : Fin c.nR -> List (FV V S.Δ × FV V S.Δ)} {m : ℕ} {β C : ℝ} {μ : ℕ}
lemma Zg {f:Fin c.nF} {a:FV V S.Δ×FV V S.Δ}:
  a∈S.Qm c tr f↔ ∃α∈c.mem f,(match α with | Sum.inl p=>a=p.1 | Sum.inr r=>a∈tr r):=by
 unfold Qb.Qm
 rw[mem_biUnion]
 constructor
 · rintro⟨α,hα,h⟩
   refine⟨α,hα, ?_⟩
   rcases α with p | r<;>simpa using h
 · rintro⟨α,hα,h⟩
   refine⟨α,hα, ?_⟩
   rcases α with p | r<;>simpa using h
lemma lift_base (hS:S.Sub E C') {a a':FV V S.Δ×FV V S.Δ} (h:S.Qe a) (h':S.Qe a')
  (hb:S.base a=S.base a') (hl:S.lift E C' a):S.lift E C' a':=by
 rcases a with⟨(⟨u,(_ | _)⟩ | d),(⟨v,(_ | _)⟩ | e)⟩<;>
  rcases a' with⟨(⟨u',(_ | _)⟩ | d'),(⟨v',(_ | _)⟩ | e')⟩<;>
  simp only[Qb.base,reduceCtorEq,Option.some.injEq,Sum.inl.injEq,Sum.inr.injEq,
   Prod.mk.injEq,Sym2.eq_iff] at hb<;>
  simp only[Qb.lift,Qb.Qe] at hl h'⊢ <;>(try simp only[Qb.Qe] at h)
 · rcases hb with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   ·exact⟨h',hl.2⟩
   ·exact⟨h',(hS.1 _ _ hl.2).2⟩
 ·obtain⟨rfl,rfl⟩:=hb;exact⟨h',hl.2⟩
 ·obtain⟨rfl,rfl⟩:=hb;exact⟨h',hl.2⟩
 ·obtain⟨rfl,rfl⟩:=hb;exact⟨h',hl.2⟩
 ·obtain⟨rfl,rfl⟩:=hb;exact⟨h',hl.2⟩
lemma Qf5 (hG:c.Qn μ m β C) {f:Fin c.nF} {p q:DA (S.Qc E C')}
  (hp:Sum.inl p∈c.mem f) (hq:Sum.inl q∈c.mem f):p=q:=by
 by_contra hne
 have hne':(Sum.inl p:DA (S.Qc E C')⊕Fin c.nR)≠Sum.inl q:=λ e=>hne (Sum.inl.inj e)
 obtain⟨l,hl1,-,-,-,hl5,-,-⟩:=Ws hG f
 obtain⟨hs,ht⟩:=hl5 _ ((hl1 _).2 hp) _ ((hl1 _).2 hq) hne'
 simp only[Qg.src,Qg.tgt,ne_eq,Sum.inl.injEq] at hs ht
 have hG':=hG
 obtain⟨-,-,h3,-⟩:=hG'
 obtain⟨w,-,hvf⟩:=h3 f p hp
 have h1:=QP hq
 have h2:=QO hq
 simp only[Qg.src,Qg.tgt] at h1 h2
 rw[hvf] at h1 h2
 simp only[mem_insert,mem_singleton,Sum.inl.injEq,reduceCtorEq,or_false] at h1 h2
 have e1:(q.1).1=(p.1).2:=by tauto
 have e2:(q.1).2=(p.1).1:=by tauto
 have hp1:S.Qe (p.1.1,p.1.2):=Q7 (p.2:S.lift E C' (p.1.1,p.1.2))
 have hq1:S.Qe (q.1.1,q.1.2):=Q7 (q.2:S.lift E C' (q.1.1,q.1.2))
 rw[e1,e2] at hq1
 have a1:=(Qb.Q2 S hp1).1
 have a2:=(Qb.Q2 S hq1).1
 have:=Zm p.1.1
 have:=Zm p.1.2
 omega
lemma WT {α:Type} [DecidableEq α] {l:List α} {n:ℕ} (h:l.length<=n):
  #l.toFinset<=n:=(List.toFinset_card_le l).trans h
lemma Wg (hS:S.Sub E C') {gT:ℝ} (hT:S.Zw E C' gT c ψ tr) (hG:c.Qn μ m β C)
  (f:Fin c.nF):
  (∀a∈S.Qm c tr f,S.Qe a)/\
  (∀a∈S.Qm c tr f,∀a'∈S.Qm c tr f,S.base a=S.base a'->a=a')/\
  S.JO (S.Qm c tr f)/\
  (∀a∈S.Qm c tr f,∀a'∈S.Qm c tr f,a≠a'->Disjoint (S.ZC a) (S.ZC a'))/\
  #(S.Qm c tr f)<=15:=by
 obtain⟨hinj,h2,h3,h4,h5⟩:=hT
 obtain⟨cyc,hcyc,hnd,hch,hcl,hmat⟩:=h4 f
 have harc: ∀a∈S.Qm c tr f,S.Qe a:=by
  intro a ha;obtain⟨α,hα,h⟩:=Zg.1 ha;rcases α with p | r
  ·simp only at h;subst h;exact Q7 p.2
  ·exact((h2 r).2.2.2.2.2.2 a h).1
 refine⟨harc, ?_, ?_, ?_, ?_⟩
 · intro a ha a' ha' hb
   obtain⟨α,hα,h⟩:=Zg.1 ha
   obtain⟨α',hα',h'⟩:=Zg.1 ha'
   rcases α with p | r<;>rcases α' with q | r'
   · simp only at h h'
     subst h;subst h'
     have:=Qf5 hG hα hα'
     rw[this]
   · simp only at h h'
     subst h
     exfalso
     exact((h2 r').2.2.2.2.2.2 a' h').2 (lift_base hS (harc _ ha) (harc _ ha') hb (p.2:S.lift E C' _))
   · simp only at h h'
     subst h'
     exfalso
     exact((h2 r).2.2.2.2.2.2 a h).2 (lift_base hS (harc _ ha') (harc _ ha) hb.symm (q.2:S.lift E C' _))
   · by_contra hne
     exact h3 r r' a a' h h' (Or.inr hne) hb
 ·rw[<-hcyc];exact QfY hnd hch hcl
 · intro a ha a' ha' hne
   rw[<-hcyc] at ha ha'
   exact hmat a (List.mem_toFinset.1 ha) a' (List.mem_toFinset.1 ha') hne
 · unfold Qb.Qm
   refine card_biUnion_le.trans ((sum_le_sum (g:=λ _=>5) ?_).trans ?_)
   · intro α _
     rcases α with p | r
     ·simp
     ·exact WT ((h2 r).2.2.1)
   · rw[sum_const,smul_eq_mul]
     have:=Jt hG f
     omega
end Qdl
section Qet
variable {V : Type} [Fintype V] {S : Qb V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : Qg (FV V S.Δ) (S.Qc E C')} {ψ : Fin c.nW -> FV V S.Δ}
variable {tr : Fin c.nR -> List (FV V S.Δ × FV V S.Δ)} {m : ℕ} {β C : ℝ} {μ : ℕ}
lemma Qav:S.Zr c tr=JE S (QE c tr):=by
 ext u v;simp only[Qb.Zr,JE,QE,mem_biUnion,mem_univ,true_and,List.mem_toFinset];constructor
 ·rintro⟨r,a,ha,hb⟩;exact⟨a,⟨r,ha⟩,hb⟩
 ·rintro⟨a,⟨r,ha⟩,hb⟩;exact⟨r,a,ha,hb⟩
lemma Jv:S.QH c tr=JC S (QE c tr):=by
 ext u v;simp only[Qb.QH,JC,QE,mem_biUnion,mem_univ,true_and,List.mem_toFinset];constructor
 ·rintro⟨r,a,ha,hb⟩;exact⟨a,⟨r,ha⟩,hb⟩
 ·rintro⟨a,⟨r,ha⟩,hb⟩;exact⟨r,a,ha,hb⟩
lemma QbG (hS:S.Sub E C') {a:FV V S.Δ×FV V S.Δ} (h:S.lift E C' a) {u v:V}
  (hb:S.base a=some (Sum.inl s(u,v))):E u v:=by
 rcases a with⟨(⟨u',(_ | _)⟩ | d),(⟨v',(_ | _)⟩ | e)⟩<;>
  simp only[Qb.base,reduceCtorEq,Option.some.injEq,Sum.inl.injEq,Sym2.eq_iff] at hb<;>
  simp only[Qb.lift] at h
 rcases hb with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
 ·exact h.2
 ·exact(hS.1 _ _ h.2).2
lemma QbN {a:FV V S.Δ×FV V S.Δ} (h:S.lift E C' a) {v:V} {k:Fin S.Δ}
  (hb:S.base a=some (Sum.inr (v,k))):C' v k:=by
 rcases a with⟨(⟨u',(_ | _)⟩ | d),(⟨v',(_ | _)⟩ | e)⟩<;>
  simp only[Qb.base,reduceCtorEq,Option.some.injEq,Sum.inr.injEq,Prod.mk.injEq] at hb<;>
  simp only[Qb.lift] at h
 ·obtain⟨rfl,rfl⟩:=hb;exact h.2
 ·obtain⟨rfl,rfl⟩:=hb;exact h.2
lemma QfE (hS:S.Sub E C') {a:FV V S.Δ×FV V S.Δ} (hA:S.Qe a) (h: ¬S.lift E C' a)
  {u v:V} (hb:S.base a=some (Sum.inl s(u,v))): ¬E u v:=by
 intro hE
 apply h
 rcases a with⟨(⟨u',(_ | _)⟩ | d),(⟨v',(_ | _)⟩ | e)⟩<;>
  simp only[Qb.base,reduceCtorEq,Option.some.injEq,Sum.inl.injEq,Sym2.eq_iff] at hb<;>
  simp only[Qb.lift]
 rcases hb with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
 ·exact⟨hA,hE⟩
 ·exact⟨hA,(hS.1 _ _ hE).2⟩
lemma QfN {a:FV V S.Δ×FV V S.Δ} (hA:S.Qe a) (h: ¬S.lift E C' a)
  {v:V} {k:Fin S.Δ} (hb:S.base a=some (Sum.inr (v,k))): ¬C' v k:=by
 intro hE
 apply h
 rcases a with⟨(⟨u',(_ | _)⟩ | d),(⟨v',(_ | _)⟩ | e)⟩<;>
  simp only[Qb.base,reduceCtorEq,Option.some.injEq,Sum.inr.injEq,Prod.mk.injEq] at hb<;>
  simp only[Qb.lift]
 ·obtain⟨rfl,rfl⟩:=hb;exact⟨hA,hE⟩
 ·obtain⟨rfl,rfl⟩:=hb;exact⟨hA,hE⟩
lemma Jj {gT:ℝ} (hT:S.Zw E C' gT c ψ tr) {a:FV V S.Δ×FV V S.Δ}
  (ha:a∈QE c tr):S.Qe a/\ ¬S.lift E C' a:=by
 obtain⟨-,h2,-⟩:=hT
 simp only[QE,mem_biUnion,mem_univ,true_and,List.mem_toFinset] at ha
 obtain⟨r,hr⟩:=ha
 exact(h2 r).2.2.2.2.2.2 a hr
lemma Ze {f:ℕ} (h:f<c.nF):Q6 S c tr f=S.Qm c tr ⟨f,h⟩:=dif_pos h
lemma Qhi (A:Finset (FV V S.Δ×FV V S.Δ)):
  #{p:V×V | JE S A p.1 p.2}+
   #{p:V×Fin S.Δ | JC S A p.1 p.2}<=2* #A:=by
 classical
 have h1:(univ.filter λ p:V×V=>JE S A p.1 p.2)⊆
   A.biUnion (λ a=>univ.filter λ p:V×V=>S.base a=some (Sum.inl s(p.1,p.2))):=by
  intro p hp
  simp only[mem_filter,mem_univ,true_and,mem_biUnion] at hp⊢
  exact hp
 have h2:(univ.filter λ p:V×Fin S.Δ=>JC S A p.1 p.2)⊆
   A.biUnion (λ a=>univ.filter λ p:V×Fin S.Δ=>S.base a=some (Sum.inr (p.1,p.2))):=by
  intro p hp
  simp only[mem_filter,mem_univ,true_and,mem_biUnion] at hp⊢
  exact hp
 have h3:=card_le_card h1
 have h4:=card_le_card h2
 have h5:=card_biUnion_le (s:=A) (t:=λ a=>univ.filter λ p:V×V=>S.base a=some (Sum.inl s(p.1,p.2)))
 have h6:=card_biUnion_le (s:=A) (t:=λ a=>univ.filter λ p:V×Fin S.Δ=>S.base a=some (Sum.inr (p.1,p.2)))
 have key: ∀a:FV V S.Δ×FV V S.Δ,
   #{p:V×V | S.base a=some (Sum.inl s(p.1,p.2))}+
   #{p:V×Fin S.Δ | S.base a=some (Sum.inr (p.1,p.2))}<=2:=by
  intro a
  rcases hb:S.base a with _ | (z | ⟨v,k⟩)
  ·simp
  · induction z using Sym2.ind with
    | _ x y=>
     have e:(univ.filter λ p:V×V=>(some (Sum.inl s(x,y)):Option (Sym2 V⊕(V×Fin S.Δ)))=some (Sum.inl s(p.1,p.2))
       :Finset (V×V))⊆{(x,y),(y,x)}:=by
      intro p hp
      simp only[mem_filter,mem_univ,true_and,Option.some.injEq,Sum.inl.injEq,
       Sym2.eq_iff] at hp
      simp only[mem_insert,mem_singleton,Prod.ext_iff]
      tauto
     have e2:=card_le_card e;have e3: #({(x,y),(y,x)}:Finset (V×V))<=2:=card_le_two
     have hC:(univ.filter λ p:V×Fin S.Δ=>(some (Sum.inl s(x,y)):Option (Sym2 V⊕(V×Fin S.Δ)))=some (Sum.inr (p.1,p.2))
       :Finset (V×Fin S.Δ))=∅:=by
      ext p;simp
     rw[hC,card_empty,add_zero];exact e2.trans e3
  · have e:(univ.filter λ p:V×Fin S.Δ=>(some (Sum.inr (v,k)):Option (Sym2 V⊕(V×Fin S.Δ)))=some (Sum.inr (p.1,p.2))
      :Finset (V×Fin S.Δ))⊆{(v,k)}:=by
     intro p hp
     obtain⟨p1,p2⟩:=p
     simp only[mem_filter,mem_univ,true_and,Option.some.injEq,Sum.inr.injEq,
      Prod.mk.injEq] at hp
     simp only[mem_singleton,Prod.mk.injEq]
     exact⟨hp.1.symm,hp.2.symm⟩
    have e2:=card_le_card e
    have hC:(univ.filter λ p:V×V=>(some (Sum.inr (v,k)):Option (Sym2 V⊕(V×Fin S.Δ)))=some (Sum.inl s(p.1,p.2))
       :Finset (V×V))=∅:=by
     ext p;simp
    rw[hC,card_empty,zero_add]
    have: #({(v,k)}:Finset (V×Fin S.Δ))=1:=card_singleton _
    omega
 have h7: ∑a∈A,(#{p:V×V | S.base a=some (Sum.inl s(p.1,p.2))}+
   #{p:V×Fin S.Δ | S.base a=some (Sum.inr (p.1,p.2))})<= ∑a∈A,2:=
  sum_le_sum λ a _=>key a
 rw[sum_add_distrib,sum_const,smul_eq_mul] at h7
 omega
lemma Qbl {a:FV V S.Δ×FV V S.Δ} (h:S.Qe a) {v w:V}
  (hb:S.base a=some (Sum.inl s(v,w))):
  a.1=Sum.inl (v,false)\/a.2=Sum.inl (v,true):=by
 rcases a with⟨(⟨u',(_ | _)⟩ | d),(⟨v',(_ | _)⟩ | e)⟩<;>
  simp only[Qb.base,reduceCtorEq,Option.some.injEq,Sum.inl.injEq,Sym2.eq_iff] at hb<;>
  simp only
 rcases hb with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩<;>simp
lemma WY {a:FV V S.Δ×FV V S.Δ} {v:V} {k:Fin S.Δ}
  (hb:S.base a=some (Sum.inr (v,k))):
  (a.1=Sum.inl (v,true)\/a.2=Sum.inl (v,false))/\(a.1=Sum.inr k\/a.2=Sum.inr k):=by
 rcases a with⟨(⟨u',(_ | _)⟩ | d),(⟨v',(_ | _)⟩ | e)⟩<;>
  simp only[Qb.base,reduceCtorEq,Option.some.injEq,Sum.inr.injEq,Prod.mk.injEq] at hb<;>
  simp only
 ·obtain⟨rfl,rfl⟩:=hb;simp
 ·obtain⟨rfl,rfl⟩:=hb;simp
lemma QaM {f:Fin c.nF} {a:FV V S.Δ×FV V S.Δ} (ha:a∈S.Qm c tr f):
  S.lift E C' a\/a∈QE c tr:=by
 obtain⟨α,hα,hmatch⟩:=Zg.1 ha
 rcases α with p | r
 · left
   simp only at hmatch
   subst hmatch
   exact p.2
 · right
   simp only at hmatch
   simp only[QE,mem_biUnion,mem_univ,true_and,List.mem_toFinset]
   exact⟨r,hmatch⟩
lemma Ja (hS:S.Sub E C') (hG:c.Qn μ m β C) {gT:ℝ} (hT:S.Zw E C' gT c ψ tr)
  {f:ℕ} (hf:f<c.nF):
  S.Sub (JE S (Q6 S c tr f)) (JC S (Q6 S c tr f))/\S.Zb (JE S (Q6 S c tr f)) (JC S (Q6 S c tr f))/\
  (∀u v w,JE S (Q6 S c tr f) u v->JE S (Q6 S c tr f) u w->v=w)/\
  #{p:V×V | JE S (Q6 S c tr f) p.1 p.2}+
   #{p:V×Fin S.Δ | JC S (Q6 S c tr f) p.1 p.2}<=30/\
  (∀u v,JE S (Q6 S c tr f) u v->E u v\/S.Zr c tr u v)/\
  (∀v k,JC S (Q6 S c tr f) v k->C' v k\/S.QH c tr v k):=by
 rw[Ze hf]
 obtain⟨hA,hb,hF,hm,hsz⟩:=Wg hS hT hG ⟨f,hf⟩
 refine⟨Qgq hA,QiW hA hb hF,QfJ hA hm, ?_, ?_, ?_⟩
 · have:=Qhi (S:=S) (S.Qm c tr ⟨f,hf⟩)
   omega
 · rintro u v ⟨a,ha,hbs⟩
   rcases QaM ha with h | h
   ·exact Or.inl (QbG hS h hbs)
   ·right;rw[Qav];exact⟨a,h,hbs⟩
 · rintro v k ⟨a,ha,hbs⟩
   rcases QaM ha with h | h
   ·exact Or.inl (QbN h hbs)
   ·right;rw[Jv];exact⟨a,h,hbs⟩
lemma Qcp {a:FV V S.Δ×FV V S.Δ} (h:S.Qe a):S.base a≠none:=by
 rcases a with⟨(⟨u',(_ | _)⟩ | d),(⟨v',(_ | _)⟩ | e)⟩<;>
  simp_all[Qb.Qe,Qb.base]
lemma WO {a:FV V S.Δ×FV V S.Δ} {u v:V}:
  a∈S.WA u v↔S.Qe a/\S.base a=some (Sum.inl s(u,v)):=by
 unfold Qb.WA
 rw[mem_filter]
 rcases a with⟨(⟨u',(_ | _)⟩ | d),(⟨v',(_ | _)⟩ | e)⟩<;>
  simp[Qb.Qe,Qb.base,Sym2.eq_iff,Prod.ext_iff]<;>tauto
lemma WL {a:FV V S.Δ×FV V S.Δ} {v:V} {k:Fin S.Δ}:
  a∈S.WW v k↔S.Qe a/\S.base a=some (Sum.inr (v,k)):=by
 unfold Qb.WW
 rw[mem_filter]
 rcases a with⟨(⟨u',(_ | _)⟩ | d),(⟨v',(_ | _)⟩ | e)⟩<;>
  simp[Qb.Qe,Qb.base,Prod.ext_iff]<;>tauto
lemma QeC {J1:V->V->Prop} {J2:V->Fin S.Δ->Prop} (hS:S.Sub J1 J2)
  {A:Finset (FV V S.Δ×FV V S.Δ)} (hl: ∀a∈A,S.lift J1 J2 a)
  (hAE: ∀u v,J1 u v-> #(S.WA u v∩A)=1)
  (hAC: ∀v k,J2 v k-> #(S.WW v k∩A)=1):
  ∀a∈A,∀a'∈A,S.base a=S.base a'->a=a':=by
 intro a ha a' ha' hb
 have harc:=Q7 (hl a ha)
 have harc':=Q7 (hl a' ha')
 rcases h:S.base a with _ | (z | ⟨v,k⟩)
 ·exact absurd h (Qcp harc)
 · induction z using Sym2.ind with
   | _ x y=>
    have hJ:=QbG hS (hl a ha) h;have h1:=hAE x y hJ;have m1:a∈S.WA x y∩A:=mem_inter.2 ⟨WO.2 ⟨harc,h⟩,ha⟩
    have m2:a'∈S.WA x y∩A:=
     mem_inter.2 ⟨WO.2 ⟨harc',hb▸h⟩,ha'⟩
    exact card_le_one.1 h1.le a m1 a' m2
 · have hJ:=QbN (hl a ha) h
   have h1:=hAC v k hJ
   have m1:a∈S.WW v k∩A:=mem_inter.2 ⟨WL.2 ⟨harc,h⟩,ha⟩
   have m2:a'∈S.WW v k∩A:=
    mem_inter.2 ⟨WL.2 ⟨harc',hb▸h⟩,ha'⟩
   exact card_le_one.1 h1.le a m1 a' m2
lemma QcV {G:Finset (Fin c.nF)} {x:DA (S.Qc E C')⊕Fin c.nR}
  (h: #(G.filter λ f=>x∈c.mem f)<=1) {i j:Fin c.nF} (hi:i∈G) (hj:j∈G)
  (hxi:x∈c.mem i) (hxj:x∈c.mem j):i=j:=
 card_le_one.1 h i (mem_filter.2 ⟨hi,hxi⟩) j (mem_filter.2 ⟨hj,hxj⟩)
lemma QcP {G:Finset (Fin c.nF)} {JJ:Finset (DA (S.Qc E C'))}
  (hGc: ∀x:DA (S.Qc E C')⊕Fin c.nR,#(G.filter λ f=>x∈c.mem f)=
   (if(∃r,x=Sum.inr r)\/(∃p∈JJ,x=Sum.inl p) then 1 else 0))
  (x:DA (S.Qc E C')⊕Fin c.nR): #(G.filter λ f=>x∈c.mem f)<=1:=by
 rw[hGc x];split_ifs<;>simp
lemma Qac {G:Finset (Fin c.nF)} {JJ:Finset (DA (S.Qc E C'))}
  (hGc: ∀x:DA (S.Qc E C')⊕Fin c.nR,#(G.filter λ f=>x∈c.mem f)=
   (if(∃r,x=Sum.inr r)\/(∃p∈JJ,x=Sum.inl p) then 1 else 0))
  {i:Fin c.nF} (hi:i∈G) {p:DA (S.Qc E C')} (hp:Sum.inl p∈c.mem i):p∈JJ:=by
 have h:=hGc (Sum.inl p)
 have hpos:0< #(G.filter λ f=>Sum.inl p∈c.mem f):=
  card_pos.2 ⟨i,mem_filter.2 ⟨hi,hp⟩⟩
 by_contra hn
 have hcn: ¬((∃r,(Sum.inl p:DA (S.Qc E C')⊕Fin c.nR)=Sum.inr r)\/
   ∃q∈JJ,(Sum.inl p:DA (S.Qc E C')⊕Fin c.nR)=Sum.inl q):=by
  rintro(⟨r,hr⟩ | ⟨q,hq,hqe⟩)
  ·exact absurd hr (by simp)
  ·exact hn (by rw[Sum.inl.inj hqe];exact hq)
 rw[h,if_neg hcn] at hpos
 exact lt_irrefl _ hpos
lemma Qba (hS:S.Sub E C') {gT:ℝ} (hT:S.Zw E C' gT c ψ tr)
  {G:Finset (Fin c.nF)} {JJ:Finset (DA (S.Qc E C'))}
  (hGc: ∀x:DA (S.Qc E C')⊕Fin c.nR,#(G.filter λ f=>x∈c.mem f)=
   (if(∃r,x=Sum.inr r)\/(∃p∈JJ,x=Sum.inl p) then 1 else 0))
  (hJJ: ∀p∈JJ,∀q∈JJ,S.base p.1=S.base q.1->p=q)
  {i j:Fin c.nF} (hi:i∈G) (hj:j∈G) (hij:i≠j)
  {a a':FV V S.Δ×FV V S.Δ} (ha:a∈S.Qm c tr i) (ha':a'∈S.Qm c tr j):
  S.base a≠S.base a':=by
 obtain⟨-,h2,h3,-⟩:=hT
 intro hb
 obtain⟨α,hα,hm⟩:=Zg.1 ha
 obtain⟨α',hα',hm'⟩:=Zg.1 ha'
 rcases α with p | r<;>rcases α' with q | r'<;>simp only at hm hm'
 · subst hm;subst hm'
   have hp:=Qac hGc hi hα
   have hq:=Qac hGc hj hα'
   have:=hJJ p hp q hq hb
   subst this
   exact hij (QcV (QcP hGc _) hi hj hα hα')
 · subst hm
   exact(h2 r').2.2.2.2.2.2 a' hm' |>.2
    (lift_base hS (Q7 (p.2:S.lift E C' (p.1.1,p.1.2))) ((h2 r').2.2.2.2.2.2 a' hm').1 hb
     (p.2:S.lift E C' (p.1.1,p.1.2)))
 · subst hm'
   exact(h2 r).2.2.2.2.2.2 a hm |>.2
    (lift_base hS (Q7 (q.2:S.lift E C' (q.1.1,q.1.2))) ((h2 r).2.2.2.2.2.2 a hm).1 hb.symm
     (q.2:S.lift E C' (q.1.1,q.1.2)))
 · by_cases e:r=r'
   · subst e
     exact hij (QcV (QcP hGc _) hi hj hα hα')
   ·exact h3 r r' a a' hm hm' (Or.inl e) hb
lemma lift_mono {J1:V->V->Prop} {J2:V->Fin S.Δ->Prop}
  (h1: ∀u v,J1 u v->E u v) (h2: ∀v k,J2 v k->C' v k)
  {a:FV V S.Δ×FV V S.Δ} (h:S.lift J1 J2 a):S.lift E C' a:=by
 rcases a with⟨(⟨u',(_ | _)⟩ | d),(⟨v',(_ | _)⟩ | e)⟩<;>
  simp only[Qb.lift] at h⊢ <;>
  first | exact h | exact⟨h.1,h1 _ _ h.2⟩ | exact⟨h.1,h2 _ _ h.2⟩
lemma QgN {J1:V->V->Prop} {J2:V->Fin S.Δ->Prop}
  (h1: ∀u v,J1 u v->E u v) (h2: ∀v k,J2 v k->C' v k)
  {A:Finset (FV V S.Δ×FV V S.Δ)} (hl: ∀a∈A,S.lift J1 J2 a)
  {G:Finset (Fin c.nF)} {JJ:Finset (DA (S.Qc E C'))}
  (hJJ: ∀p:DA (S.Qc E C'),p∈JJ↔p.1∈A)
  (hGc: ∀x:DA (S.Qc E C')⊕Fin c.nR,#(G.filter λ f=>x∈c.mem f)=
   (if(∃r,x=Sum.inr r)\/(∃p∈JJ,x=Sum.inl p) then 1 else 0))
  (a:FV V S.Δ×FV V S.Δ):
  (∃i∈G,a∈S.Qm c tr i)↔(a∈A\/ ∃r,a∈tr r):=by
 constructor
 · rintro⟨i,hi,ha⟩
   obtain⟨α,hα,hm⟩:=Zg.1 ha
   rcases α with p | r
   · left
     simp only at hm
     subst hm
     exact(hJJ p).1 (Qac hGc hi hα)
   · right
     exact⟨r,hm⟩
 · rintro(ha | ⟨r,hr⟩)
   · have hlift:=lift_mono h1 h2 (hl a ha)
     set p:DA (S.Qc E C'):=⟨(a.1,a.2),hlift⟩ with hp
     have hpJ:p∈JJ:=(hJJ p).2 ha
     have h:=hGc (Sum.inl p)
     rw[if_pos (Or.inr ⟨p,hpJ,rfl⟩)] at h
     obtain⟨i,hi⟩:=card_eq_one.1 h
     have hi':i∈G.filter λ f=>Sum.inl p∈c.mem f:=by rw[hi];exact mem_singleton_self i
     rw[mem_filter] at hi'
     refine⟨i,hi'.1,Zg.2 ⟨Sum.inl p,hi'.2, ?_⟩⟩
     rfl
   · have h:=hGc (Sum.inr r)
     rw[if_pos (Or.inl ⟨r,rfl⟩)] at h
     obtain⟨i,hi⟩:=card_eq_one.1 h
     have hi':i∈G.filter λ f=>Sum.inr r∈c.mem f:=by rw[hi];exact mem_singleton_self i
     rw[mem_filter] at hi'
     exact⟨i,hi'.1,Zg.2 ⟨Sum.inr r,hi'.2,hr⟩⟩
lemma QgC (hS:S.Sub E C') (hG:c.Qn μ m β C) {gT:ℝ} (hT:S.Zw E C' gT c ψ tr)
  (c0:Fin S.Δ) {Re:ℕ->V->V->Prop} {Rc:ℕ->V->Fin S.Δ->Prop}
  (hsubR: ∀f<c.nF,S.Sub (Re f) (Rc f))
  (hDec: ∀f<c.nF,S.Wd (Re f) (Rc f)/\
   S.Wd (λ u v=>Re f u v\/JE S (Q6 S c tr f) u v) (λ v k=>Rc f v k\/JC S (Q6 S c tr f) v k))
  (hav: ∀f<c.nF,(∀u v,Re f u v-> ¬E u v/\ ¬S.Zr c tr u v)/\
   (∀v k,Rc f v k-> ¬C' v k/\ ¬S.QH c tr v k))
  (hdisj: ∀f<c.nF,∀f'<c.nF,f≠f'->
   (∀u v,Re f u v-> ¬Re f' u v)/\(∀v k,Rc f v k-> ¬Rc f' v k))
  {J1:V->V->Prop} {J2:V->Fin S.Δ->Prop} (hJS:S.Sub J1 J2) (hJB:S.Zb J1 J2)
  (hJ1: ∀u v,J1 u v->E u v) (hJ2: ∀v k,J2 v k->C' v k):
  S.Wd (λ u v=>(S.Zr c tr u v\/ ∃f<c.nF,Re f u v)\/J1 u v)
   (λ v k=>(S.QH c tr v k\/ ∃f<c.nF,Rc f v k)\/J2 v k):=by
 obtain⟨A,hAF,hAl,hAE,hAC⟩:=QgB S J1 J2 hJS hJB
 obtain⟨JJ,hJJ⟩: ∃JJ:Finset (DA (S.Qc E C')),∀p,p∈JJ↔p.1∈A:=
  ⟨univ.filter λ p=>p.1∈A,by simp⟩
 have hcard: ∀g:FV V S.Δ×FV V S.Δ->FV V S.Δ,∀x:FV V S.Δ,
   #(JJ.filter λ p=>g p.1=x)= #(A.filter λ a=>g a=x):=by
  intro g x
  refine card_bij (λ p _=>p.1) ?_ ?_ ?_
  · intro p hp
    simp only[mem_filter] at hp⊢
    exact⟨(hJJ p).1 hp.1,hp.2⟩
  · intro p _ q _ h
    exact Subtype.ext h
  · intro a ha
    simp only[mem_filter] at ha
    have hlift:=lift_mono hJ1 hJ2 (hAl a ha.1)
    refine⟨⟨(a.1,a.2),hlift⟩, ?_,rfl⟩
    simp only[mem_filter]
    exact⟨(hJJ _).2 ha.1,ha.2⟩
 have hbal: ∀x,#(JJ.filter λ p=>p.1.1=x)= #(JJ.filter λ p=>p.1.2=x):=by
  intro x;rw[hcard (λ a=>a.1) x,hcard (λ a=>a.2) x];exact hAF x
 have hG':=hG
 obtain⟨-,-,-,-,-,g6,-⟩:=hG'
 obtain⟨G,hGc0⟩:=g6 JJ (λ x=>by convert hbal x)
 have hGc: ∀x:DA (S.Qc E C')⊕Fin c.nR,#(G.filter λ f=>x∈c.mem f)=
   (if(∃r,x=Sum.inr r)\/(∃p∈JJ,x=Sum.inl p) then 1 else 0):=λ x=>by
  convert hGc0 x
 have hJJi: ∀p∈JJ,∀q∈JJ,S.base p.1=S.base q.1->p=q:=λ p hp q hq hb=>
  Subtype.ext (QeC hJS hAl hAE hAC p.1 ((hJJ p).1 hp) q.1 ((hJJ q).1 hq) hb)
 have Zk:=QgN (c:=c) (tr:=tr) hJ1 hJ2 hAl hJJ hGc
 obtain⟨EE,hEE⟩: ∃EE:ℕ->V->V->Prop,∀i u v,EE i u v↔(i<c.nF/\(Re i u v\/
   ((∃h:i<c.nF,(⟨i,h⟩:Fin c.nF)∈G)/\JE S (Q6 S c tr i) u v))):=
  ⟨λ i u v=>i<c.nF/\(Re i u v\/
   ((∃h:i<c.nF,(⟨i,h⟩:Fin c.nF)∈G)/\JE S (Q6 S c tr i) u v)),λ _ _ _=>Iff.rfl⟩
 obtain⟨CC,hCC⟩: ∃CC:ℕ->V->Fin S.Δ->Prop,∀i v k,CC i v k↔(i<c.nF/\(Rc i v k\/
   ((∃h:i<c.nF,(⟨i,h⟩:Fin c.nF)∈G)/\JC S (Q6 S c tr i) v k))):=
  ⟨λ i v k=>i<c.nF/\(Rc i v k\/
   ((∃h:i<c.nF,(⟨i,h⟩:Fin c.nF)∈G)/\JC S (Q6 S c tr i) v k)),λ _ _ _=>Iff.rfl⟩
 have hmain:=Qdz (S:=S) c0 (range c.nF) EE CC
  (λ i u v h=>by
   obtain⟨hi,h⟩:=(hEE i u v).1 h;refine(hEE i v u).2 ⟨hi, ?_⟩;rcases h with h | ⟨hg,h⟩
   ·exact Or.inl ((hsubR i hi).1 u v h).2
   ·exact Or.inr ⟨hg,QdX h⟩)
  (λ i hi=>by
   have hi':=mem_range.1 hi;by_cases hg: ∃h:i<c.nF,(⟨i,h⟩:Fin c.nF)∈G
   · have e1:EE i=λ u v=>Re i u v\/JE S (Q6 S c tr i) u v:=by
      funext u v;apply propext;rw[hEE];constructor
      ·rintro⟨-,h | ⟨-,h⟩⟩<;>tauto
      · rintro(h | h)
        ·exact⟨hi',Or.inl h⟩
        ·exact⟨hi',Or.inr ⟨hg,h⟩⟩
     have e2:CC i=λ v k=>Rc i v k\/JC S (Q6 S c tr i) v k:=by
      funext v k;apply propext;rw[hCC];constructor
      ·rintro⟨-,h | ⟨-,h⟩⟩<;>tauto
      · rintro(h | h)
        ·exact⟨hi',Or.inl h⟩
        ·exact⟨hi',Or.inr ⟨hg,h⟩⟩
     rw[e1,e2];exact(hDec i hi').2
   · have e1:EE i=Re i:=by
      funext u v;apply propext;rw[hEE];constructor
      · rintro⟨-,h | ⟨hg',-⟩⟩
        ·exact h
        ·exact absurd hg' hg
      ·intro h;exact⟨hi',Or.inl h⟩
     have e2:CC i=Rc i:=by
      funext v k;apply propext;rw[hCC];constructor
      · rintro⟨-,h | ⟨hg',-⟩⟩
        ·exact h
        ·exact absurd hg' hg
      ·intro h;exact⟨hi',Or.inl h⟩
     rw[e1,e2];exact(hDec i hi').1)
  (λ i hi j hj hij u v h h'=>by
   have hi':=mem_range.1 hi;have hj':=mem_range.1 hj;obtain⟨-,h⟩:=(hEE i u v).1 h;obtain⟨-,h'⟩:=(hEE j u v).1 h';rcases h with h | ⟨⟨hgi,hgi'⟩,h⟩<;>rcases h' with h' | ⟨⟨hgj,hgj'⟩,h'⟩
   ·exact(hdisj i hi' j hj' hij).1 u v h h'
   · obtain⟨-,-,-,-,hF,-⟩:=Ja hS hG hT hj'
     rcases hF u v h' with h'' | h''
     ·exact(hav i hi').1 u v h |>.1 h''
     ·exact(hav i hi').1 u v h |>.2 h''
   · obtain⟨-,-,-,-,hF,-⟩:=Ja hS hG hT hi'
     rcases hF u v h with h'' | h''
     ·exact(hav j hj').1 u v h' |>.1 h''
     ·exact(hav j hj').1 u v h' |>.2 h''
   · obtain⟨a,ha,hb⟩:=h
     obtain⟨a',ha',hb'⟩:=h'
     rw[Ze hi'] at ha
     rw[Ze hj'] at ha'
     have hne:(⟨i,hi'⟩:Fin c.nF)≠⟨j,hj'⟩:=λ e=>hij (Fin.mk.inj e)
     exact Qba hS hT hGc hJJi hgi' hgj' hne ha ha' (hb.trans hb'.symm))
  (λ i hi j hj hij v k h h'=>by
   have hi':=mem_range.1 hi;have hj':=mem_range.1 hj;obtain⟨-,h⟩:=(hCC i v k).1 h;obtain⟨-,h'⟩:=(hCC j v k).1 h';rcases h with h | ⟨⟨hgi,hgi'⟩,h⟩<;>rcases h' with h' | ⟨⟨hgj,hgj'⟩,h'⟩
   ·exact(hdisj i hi' j hj' hij).2 v k h h'
   · obtain⟨-,-,-,-,-,hF⟩:=Ja hS hG hT hj'
     rcases hF v k h' with h'' | h''
     ·exact(hav i hi').2 v k h |>.1 h''
     ·exact(hav i hi').2 v k h |>.2 h''
   · obtain⟨-,-,-,-,-,hF⟩:=Ja hS hG hT hi'
     rcases hF v k h with h'' | h''
     ·exact(hav j hj').2 v k h' |>.1 h''
     ·exact(hav j hj').2 v k h' |>.2 h''
   · obtain⟨a,ha,hb⟩:=h
     obtain⟨a',ha',hb'⟩:=h'
     rw[Ze hi'] at ha
     rw[Ze hj'] at ha'
     have hne:(⟨i,hi'⟩:Fin c.nF)≠⟨j,hj'⟩:=λ e=>hij (Fin.mk.inj e)
     exact Qba hS hT hGc hJJi hgi' hgj' hne ha ha' (hb.trans hb'.symm))
 have eE:(λ u v=>(S.Zr c tr u v\/ ∃f<c.nF,Re f u v)\/J1 u v)=
   λ u v=> ∃i∈range c.nF,EE i u v:=by
  funext u v;apply propext;constructor
  · rintro((h | ⟨f,hf,h⟩) | h)
    · obtain⟨r,a,har,hb⟩:=h
      obtain⟨i,hi,ha⟩:=(Zk a).2 (Or.inr ⟨r,har⟩)
      refine⟨i.val,mem_range.2 i.2,(hEE _ _ _).2 ⟨i.2,Or.inr ⟨⟨i.2,hi⟩,a, ?_,hb⟩⟩⟩
      rw[Ze i.2];exact ha
    ·exact⟨f,mem_range.2 hf,(hEE _ _ _).2 ⟨hf,Or.inl h⟩⟩
    · obtain⟨a,ha⟩:=card_eq_one.1 (hAE u v h)
      have ha':a∈S.WA u v∩A:=by rw[ha];exact mem_singleton_self a
      obtain⟨ha1,ha2⟩:=mem_inter.1 ha'
      obtain⟨i,hi,hai⟩:=(Zk a).2 (Or.inl ha2)
      refine⟨i.val,mem_range.2 i.2,(hEE _ _ _).2 ⟨i.2,Or.inr ⟨⟨i.2,hi⟩,a, ?_,(WO.1 ha1).2⟩⟩⟩
      rw[Ze i.2];exact hai
  · rintro⟨i,hi,h⟩
    obtain⟨hi',h⟩:=(hEE _ _ _).1 h
    rcases h with h | ⟨⟨hh,hg⟩,a,ha,hb⟩
    ·exact Or.inl (Or.inr ⟨i,hi',h⟩)
    · rw[Ze hh] at ha
      rcases (Zk a).1 ⟨⟨i,hh⟩,hg,ha⟩ with haA | ⟨r,hr⟩
      ·exact Or.inr (QbG hJS (hAl a haA) hb)
      ·exact Or.inl (Or.inl ⟨r,a,hr,hb⟩)
 have eC:(λ v k=>(S.QH c tr v k\/ ∃f<c.nF,Rc f v k)\/J2 v k)=
   λ v k=> ∃i∈range c.nF,CC i v k:=by
  funext v k;apply propext;constructor
  · rintro((h | ⟨f,hf,h⟩) | h)
    · obtain⟨r,a,har,hb⟩:=h
      obtain⟨i,hi,ha⟩:=(Zk a).2 (Or.inr ⟨r,har⟩)
      refine⟨i.val,mem_range.2 i.2,(hCC _ _ _).2 ⟨i.2,Or.inr ⟨⟨i.2,hi⟩,a, ?_,hb⟩⟩⟩
      rw[Ze i.2];exact ha
    ·exact⟨f,mem_range.2 hf,(hCC _ _ _).2 ⟨hf,Or.inl h⟩⟩
    · obtain⟨a,ha⟩:=card_eq_one.1 (hAC v k h)
      have ha':a∈S.WW v k∩A:=by rw[ha];exact mem_singleton_self a
      obtain⟨ha1,ha2⟩:=mem_inter.1 ha'
      obtain⟨i,hi,hai⟩:=(Zk a).2 (Or.inl ha2)
      refine⟨i.val,mem_range.2 i.2,(hCC _ _ _).2 ⟨i.2,Or.inr ⟨⟨i.2,hi⟩,a, ?_,(WL.1 ha1).2⟩⟩⟩
      rw[Ze i.2];exact hai
  · rintro⟨i,hi,h⟩
    obtain⟨hi',h⟩:=(hCC _ _ _).1 h
    rcases h with h | ⟨⟨hh,hg⟩,a,ha,hb⟩
    ·exact Or.inl (Or.inr ⟨i,hi',h⟩)
    · rw[Ze hh] at ha
      rcases (Zk a).1 ⟨⟨i,hh⟩,hg,ha⟩ with haA | ⟨r,hr⟩
      ·exact Or.inr (QbN (hAl a haA) hb)
      ·exact Or.inl (Or.inl ⟨r,a,hr,hb⟩)
 rw[eE,eC]
 exact hmain
lemma J7 {gT:ℝ} (hT:S.Zw E C' gT c ψ tr): #(QE c tr)<=5*c.nR:=by
 unfold QE;refine card_biUnion_le.trans ?_
 calc ∑r,#((tr r).toFinset)<= ∑_r:Fin c.nR,5:=
       sum_le_sum λ r _=>(List.toFinset_card_le _).trans (hT.2.1 r).2.2.1
  _=5*c.nR:=by simp[mul_comm]
lemma QeP (A:Finset (FV V S.Δ×FV V S.Δ)):tot (JE S A)<=2* #A:=by
 unfold tot
 have hsub:(univ.filter λ p:V×V=>JE S A p.1 p.2)⊆
   A.biUnion (λ a=>univ.filter λ p:V×V=>S.base a=some (Sum.inl s(p.1,p.2))):=by
  intro p hp
  rw[mem_filter] at hp
  rw[mem_biUnion]
  obtain⟨a,ha,hb⟩:=hp.2
  exact⟨a,ha,mem_filter.2 ⟨mem_univ _,hb⟩⟩
 refine(card_le_card hsub).trans (card_biUnion_le.trans ?_)
 calc ∑a∈A,#{p:V×V | S.base a=some (Sum.inl s(p.1,p.2))}<= ∑_a∈A,2:=by
       apply sum_le_sum;intro a _
       cases h:S.base a with
       | none=>simp
       | some z=>
        cases z with
        | inr q=>simp
        | inl e=>
         clear h
         induction e using Sym2.ind with
         | h x y=>
          refine(card_le_card (t:=({(x,y),(y,x)}:Finset (V×V))) ?_).trans card_le_two;intro p hp
          simp only[mem_filter,mem_univ,true_and,Option.some.injEq,Sum.inl.injEq,
           Sym2.eq_iff] at hp
          simp only[mem_insert,mem_singleton];rcases hp with⟨h1,h2⟩ | ⟨h1,h2⟩
          ·left;first | exact Prod.ext h1 h2 | exact Prod.ext h1.symm h2.symm
          ·right;first | exact Prod.ext h2.symm h1.symm | exact Prod.ext h1 h2 | exact Prod.ext h1.symm h2.symm
  _=2* #A:=by rw[sum_const,smul_eq_mul];ring
lemma QeI {gT:ℝ} (hT:S.Zw E C' gT c ψ tr):tot (S.Zr c tr)<=10*c.nR:=by
 rw[Qav];have:=J7 hT;have:=QeP (S:=S) (QE c tr);omega
end Qet
end A2
end T8
end
end Qa.Qd
end
section
namespace Qa.Qd.Cut
open Finset
variable {V : Type} [Fintype V]
open Classical in
def ShoreCutΔ (H:SimpleGraph V) (Qj:Bool) (side:V->Bool) (Δ τ:ℝ):Prop:=
 ∀X⊆CovW Qj side,Δ/4<=X.card->Δ/4<=(CovW Qj side\X).card->
  τ*Δ^2<=eC H X (CovW Qj side\X)
def QjJ (N:ℕ) (δ τ γ s:ℝ) (V:Type) [Fintype V] [DecidableEq V] (H:SimpleGraph V)
  [DecidableRel H.Adj] (Δ:ℕ) (P:V->Finset (Fin Δ)) (Qj:Bool) (side:V->Bool):Prop:=
  2^N<=Δ->(Fintype.card V:ℝ)<3*Δ->
  (Qj-> ∀u v,H.Adj u v->side u≠side v)->
  ShoreCutΔ H Qj side Δ τ->
  ((CovW Qj side).card:ℝ)<=s*Δ->
  (∀v,(P v).card=H.degree v/\(Δ:ℝ)<=(P v).card+δ*Δ)->
  (∀c,if Qj then{v | side v/\c∈P v}.ncard={v | side v=false/\c∈P v}.ncard/\
    ({v | side v/\c∉P v}.ncard:ℝ)<=γ*Δ/\
    ({v | side v=false/\c∉P v}.ncard:ℝ)<=γ*Δ
   else Even {v | c∈P v}.ncard/\({v | c∉P v}.ncard:ℝ)<=γ*Δ)->
  ∃f:V->V->Fin Δ,(∀u v,H.Adj u v->f u v=f v u)/\
   (∀u v w,H.Adj u v->H.Adj u w->f u v=f u w->v=w)/\
   ∀v c,c∈P v↔ ∃w,H.Adj v w/\f v w=c
open Q8.QF (Zb Wd Dg)
open Classical in
noncomputable def arcs {V:Type} [Fintype V] {Δ:ℕ} (De:V->V->Prop) (Dc:V->Fin Δ->Prop):ℝ:=
 ((Finset.univ.filter λ p:V×V=>De p.1 p.2).card+
  (Finset.univ.filter λ q:V×Fin Δ=>Dc q.1 q.2).card:ℝ)
def Qjp (N:ℕ) (δ τ γ s:ℝ) (gD nA rV rC rT:ℕ->ℝ) (V:Type) [Fintype V] [DecidableEq V]
  (H:SimpleGraph V) [DecidableRel H.Adj] (Δ:ℕ) (P:V->Finset (Fin Δ)) (Qj:Bool)
  (side:V->Bool):Prop:=
  2^N<=Δ->(Fintype.card V:ℝ)<3*Δ->
  (Qj-> ∀u v,H.Adj u v->side u≠side v)->
  ShoreCutΔ H Qj side Δ τ->((CovW Qj side).card:ℝ)<=s*Δ->
  Zb Qj side H.Adj (λ v c=>c∈P v)->
  (∀v,(P v).card=H.degree v/\(Δ:ℝ)<=(P v).card+δ*Δ)->
  (∀c,(({v | (Qj->side v)/\c∉P v}.ncard:ℕ):ℝ)<=γ*Δ/\
   (({v | (Qj->side v=false)/\c∉P v}.ncard:ℕ):ℝ)<=γ*Δ)->
  ∀(De:V->V->Prop) (Dc:V->Fin Δ->Prop),
  (∀u v,De u v->De v u/\H.Adj u v)->(∀v c,Dc v c->c∈P v)->Dg De Dc (gD Δ)->
  Zb Qj side De Dc->arcs De Dc<=nA Δ->
  ∃(Re:V->V->Prop) (Rc:V->Fin Δ->Prop),
  (∀u v,Re u v->Re v u/\H.Adj u v/\ ¬De u v)/\(∀v c,Rc v c->c∈P v/\ ¬Dc v c)/\
  Zb Qj side Re Rc/\
  (∀v,({w | Re v w}.ncard+{c | Rc v c}.ncard:ℝ)<=rV Δ)/\
  (∀c,({v | Rc v c}.ncard:ℝ)<=rC Δ)/\
  ({p:V×V | Re p.1 p.2}.ncard:ℝ)<=rT Δ/\
  ∀(Je:V->V->Prop) (Jc:V->Fin Δ->Prop),(∀u v,Je u v->Je v u/\De u v)->
   (∀v c,Jc v c->Dc v c)->Zb Qj side Je Jc->
   Wd (λ u v=>Re u v\/Je u v) (λ v c=>Rc v c\/Jc v c)
def AbsEBn (N:ℕ) (δ τ γ s:ℝ) (gD nA rV rC rT:ℕ->ℝ):Prop:=
 ∀(V:Type) [Fintype V] [DecidableEq V] (H:SimpleGraph V) [DecidableRel H.Adj] (Δ:ℕ)
  (P:V->Finset (Fin Δ)) (Qj:Bool) (side:V->Bool),Qjp N δ τ γ s gD nA rV rC rT V H Δ P Qj side
end Qa.Qd.Cut
namespace Qa.Qd.Q8
open Finset
namespace QF
section Qfx
open Cut
open scoped Classical
variable {V : Type} [Fintype V]
end Qfx
end QF
end Qa.Qd.Q8
namespace Qa.Qd.Q8
open Finset
namespace QF
section QfK
open Cut
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}
end QfK
end QF
end Qa.Qd.Q8
end
section
namespace Qa.Qd.P9G
open Finset
section P9G
variable {V : Type} [Fintype V] [DecidableEq V]
structure Qfu (a:V->V->ℝ) (W:Finset V) (side:V->Bool) (m d sh cv:ℝ):Prop where
 a01: ∀x y,a x y=0\/a x y=1
 symm: ∀x y,a x y=a y x
 supp: ∀x y,a x y≠0->x∈W/\y∈W/\side x≠side y
 QgW: ∀b,((W.filter λ x=>side x=b).card:ℝ)<=m
 Qjo: ∀v∈W,d<= ∑y,a v y
 m0:0< m
 cut: ∀X⊆W,sh<=X.card->sh<=(W\X).card->cv<= ∑p∈X,∑q∈W\X,a p q
variable {a : V -> V -> ℝ} {W : Finset V} {side : V -> Bool} {m d sh cv : ℝ}
end P9G
end Qa.Qd.P9G
end
section
namespace Qa.Qd.P9G
open Finset
section P9G
variable {V : Type} [Fintype V] [DecidableEq V]
variable {a : V -> V -> ℝ} {W : Finset V} {side : V -> Bool} {m d sh cv t : ℝ}
theorem Qfu.Qej (E:Qfu a W side m d sh cv) {β:Type} [DecidableEq β] (π:V->β)
  (hinj: ∀p u u',a p u≠0->a p u'≠0->π u=π u'->u=u')
  {θ Δ Es:ℝ} (hθ0:0<θ) (hΔ: ∀v,∑y,a v y<=Δ) (hΔ0:0<=Δ) (hEs0:0<Es)
  (hEs:Es+2*θ*m<=cv) (JS:θ+sh<=d) (hd0:0<=d)
  {kcs:ℝ} (hk0:0<=kcs) (hkc:kcs^2<=4*d^2-8*θ*m) (hsh:sh<=kcs)
  (n:ℕ) (Zk:2*m<kcs+n*(2*(d-θ)-Δ*(2*θ*m)/Es)+(d-θ))
  (L:ℕ) (hL:Odd L) (hLn:4*n+2<=L) (x y:V) (hx:x∈W) (hy:y∈W)
  (hxy:side x≠side y) (hπxy:π x≠π y) (Fb:Finset β)
  (hF:(Fb.card:ℝ)+L+1<θ):
  ∃q:ℕ->V,q 0=x/\q L=y/\(∀i<L,a (q i) (q (i+1))=1)/\
   (∀i j,i<=L->j<=L->π (q i)=π (q j)->i=j)/\
   ∀i,0< i->i<L->π (q i)∉Fb:=by exact OMA.R_wp_overfull_conjecture_R3_H1_R1_H2_R1_H2_R1.P_pathb ⟨E.a01,E.symm,E.supp,E.QgW,E.Qjo,E.m0,E.cut⟩ π hinj hθ0 hΔ hΔ0 hEs0 hEs JS hd0 hk0 hkc hsh n Zk L hL hLn x y hx hy hxy hπxy Fb hF
end P9G
end Qa.Qd.P9G
namespace Qa.Qd.P9V
open Qa.Qd.P9G
variable {V : Type} [Fintype V] [DecidableEq V]
variable {a : V -> V -> ℝ} {W : Finset V} {side : V -> Bool} {m d t : ℝ}
end Qa.Qd.P9V
end
section
namespace Qa.Qd.Flow
open Finset
section Defs
variable {V α : Type} [DecidableEq V]
def Qi9 (tl hd:α->V) (E:Finset α) (w:α->ℤ) (S:Finset V):ℤ:=
 ∑a∈E,if tl a∈S/\hd a∉S then w a else 0
def QhR (tl hd:α->V) (E:Finset α) (w:α->ℤ) (z:V):ℤ:=
 ∑a∈E,((if tl a=z then w a else 0)-(if hd a=z then w a else 0))
def cut (tl hd:α->V) (E:Finset α) (S:Finset V):ℤ:=Qi9 tl hd E (λ _=>1) S
def net (tl hd:α->V) (F:Finset α) (z:V):ℤ:=QhR tl hd F (λ _=>1) z
variable (tl hd : α -> V)
variable [DecidableEq α]
omit [DecidableEq α] in
theorem net_eq_card (F:Finset α) (z:V):
  net tl hd F z=
   ((F.filter λ a=>tl a=z).card:ℤ)-((F.filter λ a=>hd a=z).card:ℤ):=by
 unfold net QhR
 rw[Finset.sum_sub_distrib,Finset.sum_ite,Finset.sum_ite];simp
end Defs
section Qi7
variable {V α : Type} [Fintype V] [DecidableEq V] [DecidableEq α] (tl hd : α -> V)
end Qi7
section Expansion
variable {V α : Type} [Fintype V] [DecidableEq V] [DecidableEq α] (tl hd : α -> V)
end Expansion
section Qg
variable {V α : Type} [Fintype V] [DecidableEq V] [DecidableEq α] (tl hd : α -> V)
end Qg
section QiK
variable {V α : Type} [Fintype V] [DecidableEq V] [DecidableEq α] (tl hd : α -> V)
theorem route_expander {ι κ:Type} [DecidableEq ι] [DecidableEq κ] (E:Finset α)
  (hE: ∀z,net tl hd E z=0)
  (hexp: ∀S:Finset V,2*S.card<=Fintype.card V->(S.card:ℤ)<=cut tl hd E S)
  (R:Finset ι) (D:Finset κ) (hRD:R.card<=D.card) (b:ι->V->ℤ)
  (hb: ∀l∈R,∀z, |b l z| <=1) (hsum: ∀l∈R,∑z,b l z=0)
  (hbal: ∀z,∑l∈R,b l z=0):
  ∃f:ι->Finset α,∃g:κ->Finset α,
   (∀l,f l⊆E)/\(∀l∈R,∀z,net tl hd (f l) z=b l z)/\
   (∀j,g j⊆E)/\(∀j z,net tl hd (g j) z=0)/\
   ∀a∈E,(D.filter λ j=>a∈g j).card=(R.filter λ l=>a∈f l).card:=by exact OMA.R_wp_overfull_conjecture_R3_H1_R1_H2_R1_H2_R1.P_route tl hd E hE hexp R D hRD b hb hsum hbal
end QiK
end Qa.Qd.Flow
end
section
namespace Qa.Qd.HallGadget
open Finset
section PM
variable {P Q : Type} [DecidableEq P] [DecidableEq Q]
def nbr (E:Finset (P×Q)) (S:Finset P):Finset Q:=
 (E.filter λ e=>e.1∈S).image Prod.snd
lemma Qby {E:Finset (P×Q)} {S:Finset P} {b:Q}:
  b∈nbr E S↔ ∃a∈S,(a,b)∈E:=by
 simp only[nbr,mem_image,mem_filter]
 constructor
 ·rintro⟨⟨a,b'⟩,⟨h1,h2⟩,rfl⟩;exact⟨a,h2,h1⟩
 ·rintro⟨a,ha,h⟩;exact⟨(a,b),⟨h,ha⟩,rfl⟩
structure QcN (E:Finset (P×Q)) (A:Finset P) (B:Finset Q) (G:Finset (P×Q)):
  Prop where
 sub:G⊆E
 left: ∀a,#(G.filter λ e=>e.1=a)=if a∈A then 1 else 0
 right: ∀b,#(G.filter λ e=>e.2=b)=if b∈B then 1 else 0
lemma Qdk (E:Finset (P×Q)) (A:Finset P) (B:Finset Q) (hAB: #A= #B)
  (f:A->Q) (hinj:Function.Injective f) (hf: ∀a:A,f a∈B/\((a:P),f a)∈E):
  QcN E A B (A.attach.image λ a:A=>((a:P),f a)):=by
 have himg:A.attach.image f=B:=by
  refine eq_of_subset_of_card_le (λ b hb=> ?_) ?_
  ·obtain⟨a,_,rfl⟩:=mem_image.mp hb;exact(hf a).1
  ·rw[card_image_of_injective _ hinj,card_attach,hAB]
 refine⟨λ e he=> ?_,λ a=> ?_,λ b=> ?_⟩
 ·obtain⟨a,_,rfl⟩:=mem_image.mp he;exact(hf a).2
 · by_cases ha:a∈A
   · rw[if_pos ha,card_eq_one]
     refine⟨(a,f ⟨a,ha⟩), ?_⟩
     ext e
     simp only[mem_filter,mem_image,mem_attach,true_and,mem_singleton]
     constructor
     · rintro⟨⟨a',rfl⟩,h⟩
       obtain⟨a',ha'⟩:=a'
       simp only at h
       subst h;rfl
     ·rintro rfl;exact⟨⟨⟨a,ha⟩,rfl⟩,rfl⟩
   · rw[if_neg ha,card_eq_zero,filter_eq_empty_iff]
     intro e he h
     obtain⟨a',_,rfl⟩:=mem_image.mp he
     exact ha (h▸a'.2)
 · by_cases hb:b∈B
   · rw[if_pos hb,card_eq_one]
     rw[<-himg] at hb
     obtain⟨a,_,rfl⟩:=mem_image.mp hb
     refine⟨((a:P),f a), ?_⟩
     ext e
     simp only[mem_filter,mem_image,mem_attach,true_and,mem_singleton]
     constructor
     · rintro⟨⟨a',rfl⟩,h⟩
       simp only at h
       rw[hinj h]
     ·rintro rfl;exact⟨⟨a,rfl⟩,rfl⟩
   · rw[if_neg hb,card_eq_zero,filter_eq_empty_iff]
     intro e he h
     obtain⟨a',_,rfl⟩:=mem_image.mp he
     exact hb (h▸(hf a').1)
theorem Qe5 (E:Finset (P×Q)) (A:Finset P) (B:Finset Q) (hAB: #A= #B)
  (hall: ∀S⊆A,#S<= #(nbr E S∩B)): ∃G,QcN E A B G:=by
 let t:A->Finset Q:=λ a=>nbr E {(a:P)}∩B
 have hH: ∀s:Finset A,#s<= #(s.biUnion t):=by
  intro s
  have hsub:s.map (Function.Embedding.subtype _)⊆A:=by
   intro x hx;obtain⟨a,_,rfl⟩:=mem_map.mp hx;exact a.2
  have heq:s.biUnion t=nbr E (s.map (Function.Embedding.subtype _))∩B:=by
   ext b
   simp only[t,mem_biUnion,mem_inter,Qby,mem_singleton,mem_map,
    Function.Embedding.coe_subtype]
   constructor
   ·rintro⟨a,ha,⟨a',rfl,h⟩,hb⟩;exact⟨⟨a,⟨a,ha,rfl⟩,h⟩,hb⟩
   ·rintro⟨⟨_,⟨a,ha,rfl⟩,h⟩,hb⟩;exact⟨a,ha,⟨a,rfl,h⟩,hb⟩
  rw[heq];have:=hall _ hsub;rwa[card_map] at this
 obtain⟨f,hinj,hf⟩:=(Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hH
 refine⟨_,Qdk E A B hAB f hinj λ a=> ?_⟩
 have:=hf a
 simp only[t,mem_inter,Qby,mem_singleton] at this
 obtain⟨⟨a',rfl,h⟩,hb⟩:=this
 exact⟨hb,h⟩
end PM
section Delete
variable {M : ℕ}
end Delete
end Qa.Qd.HallGadget
end
section
namespace Qa.Qd.T4FLink
open Finset HallGadget
namespace Build
open T8 T8.WP
open scoped Classical
noncomputable section
variable {X W : Type} [Fintype X] [Fintype W] {D : X -> X -> Prop}
structure Qc6 (c:Zp X W D) (μ:ℕ):Prop where
 mult: ∀a,#{f | a∈c.mem f}<=μ
 uniq: ∀p:DA D,∃! f,Sum.inl p∈c.mem f
 Qhf: ∀f (p:DA D),Sum.inl p∈c.mem f-> ∃w:W,#(c.mem f)=3/\
   c.verts f={Sum.inl p.1.1,Sum.inl p.1.2,Sum.inr w}
 one: ∀f,(∀a∈c.mem f,∃r,a=Sum.inr r)->
   #((c.verts f).filter λ x=> ∃y,x=Sum.inl y)<=1
 cyc: ∀f,Qd8 c.src c.tgt (c.mem f)
 Qgm: ∀f,#(c.verts f)= #(c.mem f)
 Qa0: ∀(a:c.A) (x:X),(c.Qex a=Sum.inl x\/c.QeH a=Sum.inl x)->
  ∃p:DA D,p.1.1=x\/p.1.2=x
open QY in
theorem Qbm (c:Zp X W D) (μ:ℕ) (hS:Qc6 c μ)
  (Zk: ∀J:Finset (DA D),(∀x,#(J.filter λ p=>p.1.1=x)= #(J.filter λ p=>p.1.2=x))->
   ∃G:Finset c.Fm,∀a:DA D⊕c.A,#(G.filter λ f=>a∈c.mem f)=
    (if(∃r,a=Sum.inr r)\/(∃p∈J,a=Sum.inl p) then 1 else 0))
  (m:ℕ) (β C:ℝ)
  (ZR: ∀x:X⊕W,(#{a:DA D⊕c.A | c.src a=x}+
   #{a:DA D⊕c.A | c.tgt a=x}:ℝ)<=C*(m:ℝ)^(1-β/4))
  (hW:(Fintype.card W:ℝ)<=C*(m:ℝ)^(1-β/4)):
  (QJ c).Qn μ m β C:=by
 have hmem: ∀(f:Fin (Fintype.card c.Fm)) (a':DA D⊕Fin (Fintype.card c.A)),
   a'∈(QJ c).mem f↔(phi c).symm a'∈c.mem ((eF c).symm f):=by
  intro f a'
  rw[Z4,Finset.mem_map_equiv]
 refine⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
 · intro a'
   have:=hS.mult ((phi c).symm a')
   calc _= #(univ.filter λ f:Fin (Fintype.card c.Fm)=>(phi c).symm a'∈c.mem ((eF c).symm f)):=by
         congr 1;ext f;simp[hmem]
    _= #{f:c.Fm | (phi c).symm a'∈c.mem f}:=by
         convert QaI (eF c) (λ f=>(phi c).symm a'∈c.mem f)
    _<=μ:=this
 · intro p
   obtain⟨f,hf,hu⟩:=hS.uniq p
   refine⟨(eF c) f, ?_, ?_⟩
   · show Sum.inl p∈(QJ c).mem ((eF c) f)
     rw[hmem];simpa[phi] using hf
   · intro f' hf'
     rw[hmem] at hf'
     have:=hu ((eF c).symm f') (by simpa[phi] using hf')
     rw[<-this];simp
 · intro f' p hf'
   rw[hmem] at hf'
   obtain⟨w,hc,hv⟩:=hS.Qhf ((eF c).symm f') p (by simpa[phi] using hf')
   refine⟨(eW:W ≃Fin (Fintype.card W)) w, ?_, ?_⟩
   ·rw[Z4,Finset.card_map];exact hc
   · rw[Jf,hv]
     simp[psi]
 · intro f' hf
   have hall: ∀a∈c.mem ((eF c).symm f'),∃r,a=Sum.inr r:=by
    intro a ha;have:=hf (phi c a) (by rw[hmem];simpa using ha)
    exact(QdQ c a).mp this
   have h1:=hS.one ((eF c).symm f') hall
   rw[Jf,Finset.filter_map,Finset.card_map]
   refine le_trans (le_of_eq ?_) h1
   congr 1
   ext x
   simp only[Finset.mem_filter,Function.comp,Equiv.coe_toEmbedding]
   apply and_congr_right
   intro _
   constructor
   · rintro⟨y,hy⟩
     cases x with
     | inl x=>exact⟨x,rfl⟩
     | inr x=>simp[psi] at hy
   · rintro⟨y,rfl⟩
     exact⟨y,by simp[psi]⟩
 · intro f'
   have h:=hS.cyc ((eF c).symm f')
   rw[Z4]
   rcases h with⟨a,b,c₀,hab,hbc,hac,hS',h1,h2,h3⟩ | ⟨a,b,hab,hS',h1,h2⟩
   · left
     refine⟨phi c a,phi c b,phi c c₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
     ·exact λ h=>hab ((phi c).injective h)
     ·exact λ h=>hbc ((phi c).injective h)
     ·exact λ h=>hac ((phi c).injective h)
     ·rw[hS'];ext y;simp[Finset.mem_insert]
     ·rw[Wl,Wk,h1]
     ·rw[Wl,Wk,h2]
     ·rw[Wl,Wk,h3]
   · right
     refine⟨phi c a,phi c b, ?_, ?_, ?_, ?_⟩
     ·exact λ h=>hab ((phi c).injective h)
     ·rw[hS'];ext y;simp[Finset.mem_insert]
     ·rw[Wl,Wk,h1]
     ·rw[Wl,Wk,h2]
 · intro J hJ
   obtain⟨G,hG⟩:=Zk J hJ
   refine⟨G.map (eF c).toEmbedding,λ a'=> ?_⟩
   have e1: #((G.map (eF c).toEmbedding).filter λ f'=>a'∈(QJ c).mem f')=
     #(G.filter λ f=>(phi c).symm a'∈c.mem f):=by
    rw[Finset.filter_map,Finset.card_map]
    congr 1
    apply Finset.filter_congr
    intro f _
    simp[hmem]
   rw[e1,hG]
   have e2:(∃r,a'=Sum.inr r)↔(∃r,(phi c).symm a'=Sum.inr r):=by
    rw[<-QdQ c ((phi c).symm a')];simp
   have e3:(∃p∈J,a'=Sum.inl p)↔(∃p∈J,(phi c).symm a'=Sum.inl p):=by
    constructor
    ·rintro⟨p,hp,rfl⟩;exact⟨p,hp,by simp[phi]⟩
    ·rintro⟨p,hp,h⟩;exact⟨p,hp,by have:=congrArg (phi c) h;simpa[phi] using this⟩
   simp only[e2,e3]
 · intro x'
   have:=ZR ((psi X W).symm x')
   have e1: #(univ.filter λ a':DA D⊕Fin (Fintype.card c.A)=>(QJ c).src a'=x')=
     #{a:DA D⊕c.A | c.src a=(psi X W).symm x'}:=by
    apply Finset.card_equiv (phi c).symm
    intro a'
    simp only[mem_filter,mem_univ,true_and]
    rw[<-(phi c).apply_symm_apply a',Wk]
    simp only[Equiv.symm_apply_apply,Equiv.apply_symm_apply]
    exact(Equiv.eq_symm_apply _).symm
   have e2: #(univ.filter λ a':DA D⊕Fin (Fintype.card c.A)=>(QJ c).tgt a'=x')=
     #{a:DA D⊕c.A | c.tgt a=(psi X W).symm x'}:=by
    apply Finset.card_equiv (phi c).symm
    intro a'
    simp only[mem_filter,mem_univ,true_and]
    rw[<-(phi c).apply_symm_apply a',Wl]
    simp only[Equiv.symm_apply_apply,Equiv.apply_symm_apply]
    exact(Equiv.eq_symm_apply _).symm
   rw[e1,e2];exact this
 ·exact hW
 · intro f'
   rw[Jf,Finset.card_map,Z4,Finset.card_map]
   exact hS.Qgm _
 · intro r x h
   apply hS.Qa0 ((eA c).symm r) x
   rcases h with h | h
   ·left;exact(Qbd _ x).mp h
   ·right;exact(Qbd _ x).mp h
structure JU (T:Zo X W D) where
 S:Type
 [fS:Fintype S]
 ss:S->X⊕W
 st:S->X⊕W
 name:T.U->S
 Qcz:Function.Injective name
 Qd1: ∀u,ss (name u)=T.us u
 Qd2: ∀u,st (name u)=T.ut u
 Dg:Finset (S×S)
 dg: ∀d∈Dg,st d.1=ss d.2/\st d.2=ss d.1
 ne: ∀s,ss s≠st s
 Qbz: ∀s,¬((∃x,ss s=Sum.inl x)/\(∃y,st s=Sum.inl y))
 Qa0: ∀s (x:X),(ss s=Sum.inl x\/st s=Sum.inl x)-> ∃p:DA D,p.1.1=x\/p.1.2=x
instance Qix {X W:Type} {D:X->X->Prop} {T:Zo X W D} (G:JU T):Fintype G.S:=G.fS
namespace JU
variable {T : Zo X W D} (G : JU T)
def ref:DA D⊕T.U->DA D⊕G.S
 | .inl p=> .inl p
 | .inr u=> .inr (G.name u)
def Qq (τ:T.QZ):Finset (DA D⊕G.S):=univ.image λ j=>G.ref (T.Qo τ j)
def QL (d:{d//d∈G.Dg}):Finset (DA D⊕G.S):={Sum.inr d.1.1,Sum.inr d.1.2}
abbrev build:Zp X W D where
 A:=G.S
 Fm:=T.QZ⊕{d//d∈G.Dg}
 Qex:=G.ss
 QeH:=G.st
 mem:=λ f=>match f with
  | .inl τ=>G.Qq τ
  | .inr d=>G.QL d
variable {G}
omit [Fintype X] [Fintype W] in
lemma QaA:Function.Injective G.ref:=by
 intro r r' h
 cases r<;>cases r'<;>simp[ref] at h
 ·exact congrArg _ h
 ·exact congrArg _ (G.Qcz h)
omit [Fintype X] [Fintype W] in
lemma W4 (r:DA D⊕T.U):G.build.src (G.ref r)=T.rs r:=by
 cases r with
 | inl p=>rfl
 | inr u=>exact G.Qd1 u
omit [Fintype X] [Fintype W] in
lemma JB (r:DA D⊕T.U):G.build.tgt (G.ref r)=T.rt r:=by
 cases r with
 | inl p=>rfl
 | inr u=>exact G.Qd2 u
omit [Fintype X] [Fintype W] in
lemma JW {r:DA D⊕T.U} {p:DA D} (h:G.ref r= .inl p):r= .inl p:=by
 cases r with
 | inl q=>simpa[ref] using h
 | inr u=>simp[ref] at h
omit [Fintype X] [Fintype W] in
lemma QdI (τ:T.QZ) (j:Fin 3):G.Qq τ=
  {G.ref (T.Qo τ j),G.ref (T.Qo τ (j+1)),G.ref (T.Qo τ (j+1+1))}:=by
 rw[Qq,Zo.QeS j]
 ext a
 simp only[Finset.mem_image,Finset.mem_insert,Finset.mem_singleton,exists_eq_or_imp,
  exists_eq_left]
 tauto
omit [Fintype X] [Fintype W] in
lemma Qfe (d:{d//d∈G.Dg}):d.1.1≠d.1.2:=by
 intro h;have:=(G.dg _ d.2).1;rw[h] at this;exact G.ne _ this.symm
omit [Fintype X] [Fintype W] in
lemma Qa3 (hT:T.Valid) (a:DA D⊕G.S):
  #{τ:T.QZ | a∈G.Qq τ}<=1:=by
 apply Finset.card_le_one.mpr
 intro τ hτ τ' hτ'
 simp only[mem_filter,mem_univ,true_and,Qq,mem_image] at hτ hτ'
 obtain⟨j,hj⟩:=hτ
 obtain⟨j',hj'⟩:=hτ'
 exact(hT.inj _ _ _ _ (QaA (hj.trans hj'.symm))).1
omit [Fintype X] [Fintype W] in
lemma Qb4 (hT:T.Valid) (s:G.S):
  #{f:G.build.Fm | Sum.inr s∈G.build.mem f}<=
   (if ∃u,G.name u=s then 1 else 0)+ #(G.Dg.filter λ d=>d.1=s\/d.2=s):=by
 have e: #{f:G.build.Fm | Sum.inr s∈G.build.mem f}=
   #{τ:T.QZ | Sum.inr s∈G.Qq τ}+
   #{d:{d//d∈G.Dg} | Sum.inr s∈G.QL d}:=by
  rw[Finset.card_filter,Finset.card_filter,Finset.card_filter,Fintype.sum_sum_type]
 rw[e]
 refine Nat.add_le_add ?_ (le_of_eq ?_)
 · split_ifs with h
   ·exact Qa3 hT _
   · refine Nat.le_zero.mpr ?_
     rw[card_eq_zero,filter_eq_empty_iff]
     intro τ _ hτ
     simp only[Qq,mem_image,mem_univ,true_and] at hτ
     obtain⟨j,hj⟩:=hτ
     cases hr:T.Qo τ j with
     | inl p=>rw[hr] at hj;simp[ref] at hj
     | inr u=>rw[hr] at hj;simp only[ref,Sum.inr.injEq] at hj;exact h ⟨u,hj⟩
 · rw[<-Finset.card_map (Function.Embedding.subtype _)]
   congr 1
   ext d
   simp only[mem_map,mem_filter,mem_univ,true_and,Function.Embedding.coe_subtype,QL,
    mem_insert,mem_singleton,Sum.inr.injEq]
   constructor
   ·rintro⟨d',h,rfl⟩;exact⟨d'.2,by tauto⟩
   ·rintro⟨hd,h⟩;exact⟨⟨d,hd⟩,by tauto,rfl⟩
omit [Fintype X] [Fintype W] in
lemma QfZ (hT:T.Valid) (p:DA D):
  #{f:G.build.Fm | Sum.inl p∈G.build.mem f}<=1:=by
 have e: #{f:G.build.Fm | Sum.inl p∈G.build.mem f}=
   #{τ:T.QZ | Sum.inl p∈G.Qq τ}+
   #{d:{d//d∈G.Dg} | (Sum.inl p:DA D⊕G.S)∈G.QL d}:=by
  rw[Finset.card_filter,Finset.card_filter,Finset.card_filter,Fintype.sum_sum_type]
 rw[e]
 have h0: #{d:{d//d∈G.Dg} | (Sum.inl p:DA D⊕G.S)∈G.QL d}=0:=by
  rw[card_eq_zero,filter_eq_empty_iff];intro d _ hd;simp[QL] at hd
 rw[h0,add_zero];exact Qa3 hT _
omit [Fintype X] [Fintype W] in
lemma Qds (hT:T.Valid) (p:DA D): ∃! f:G.build.Fm,Sum.inl p∈G.build.mem f:=by
 obtain⟨τ,j,hj⟩:=hT.Qgt p;refine⟨Sum.inl τ, ?_, ?_⟩
 · show Sum.inl p∈G.Qq τ
   simp only[Qq,mem_image,mem_univ,true_and]
   exact⟨j,by simp[ref,hj]⟩
 · intro f hf
   rcases f with τ' | d
   · have hf':Sum.inl p∈G.Qq τ':=hf
     simp only[Qq,mem_image,mem_univ,true_and] at hf'
     obtain⟨j',hj'⟩:=hf'
     have:=JW hj'
     exact congrArg Sum.inl (hT.inj _ _ _ _ (this.trans hj.symm)).1
   · have hf':Sum.inl p∈G.QL d:=hf
     simp[QL] at hf'
omit [Fintype X] [Fintype W] in
lemma Qdv (hT:T.Valid) (f:G.build.Fm) (p:DA D) (hf:Sum.inl p∈G.build.mem f):
  ∃w:W,#(G.build.mem f)=3/\G.build.verts f={Sum.inl p.1.1,Sum.inl p.1.2,Sum.inr w}:=by
 rcases f with τ | d
 · have hf':Sum.inl p∈G.Qq τ:=hf
   simp only[Qq,mem_image,mem_univ,true_and] at hf'
   obtain⟨j,hj⟩:=hf'
   have hj':=JW hj
   obtain⟨w,hw⟩:=hT.Qgu τ j p hj'
   refine⟨w, ?_, ?_⟩
   · show #(G.Qq τ)=3
     rw[Qq,Finset.card_image_of_injective]
     ·simp
     · intro j1 j2 h
       exact(hT.inj _ _ _ _ (QaA h)).2
   · have Wu:T.rs (T.Qo τ j)=Sum.inl p.1.1:=by rw[hj'];rfl
     have ht0:T.rt (T.Qo τ j)=Sum.inl p.1.2:=by rw[hj'];rfl
     have hs1:T.rs (T.Qo τ (j+1))=Sum.inl p.1.2:=by rw[<-hT.cyc,ht0]
     have hs2:T.rs (T.Qo τ (j+1+1))=Sum.inr w:=by rw[<-hT.cyc,hw]
     have ht2:T.rt (T.Qo τ (j+1+1))=Sum.inl p.1.1:=by
      rw[hT.cyc,Zo.QeZ,Wu]
     unfold Zp.verts
     show (G.Qq τ).image G.build.src∪(G.Qq τ).image G.build.tgt=_
     rw[QdI τ j]
     simp only[Finset.image_insert,Finset.image_singleton,W4,JB,Wu,ht0,hs1,hw,
      hs2,ht2]
     ext x
     simp only[Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
     tauto
 · have hf':Sum.inl p∈G.QL d:=hf
   simp[QL] at hf'
omit [Fintype X] [Fintype W] in
lemma J9 (hT:T.Valid) (τ:T.QZ) (x:X⊕W) (hx:x∈G.build.verts (Sum.inl τ)):
  ∃a:Fin 3,T.rs (T.Qo τ a)=x:=by
 unfold Zp.verts at hx
 change x∈(G.Qq τ).image G.build.src∪(G.Qq τ).image G.build.tgt at hx
 simp only[Qq,Finset.mem_union,Finset.mem_image,mem_univ,true_and] at hx
 rcases hx with⟨r,⟨j,rfl⟩,rfl⟩ | ⟨r,⟨j,rfl⟩,rfl⟩
 ·exact⟨j,(W4 _).symm⟩
 ·exact⟨j+1,by rw[JB,hT.cyc]⟩
omit [Fintype X] [Fintype W] in
lemma Qb3 (d:{d//d∈G.Dg}):G.build.verts (Sum.inr d)={G.ss d.1.1,G.st d.1.1}:=by
 have h:=G.dg _ d.2;unfold Zp.verts;change (G.QL d).image G.build.src∪(G.QL d).image G.build.tgt=_;simp only[QL,image_insert,image_singleton,Zp.src,Zp.tgt,h.1,h.2];ext y;simp only[mem_union,mem_insert,mem_singleton];tauto
omit [Fintype W] in
lemma Qd5 (hT:T.Valid) (f:G.build.Fm) (hf: ∀a∈G.build.mem f,∃r,a=Sum.inr r):
  #((G.build.verts f).filter λ x=> ∃y,x=Sum.inl y)<=1:=by
 apply Finset.card_le_one.mpr
 intro x hx y hy
 simp only[mem_filter] at hx hy
 obtain⟨hxv,x',rfl⟩:=hx
 obtain⟨hyv,y',rfl⟩:=hy
 rcases f with τ | d
 · obtain⟨a,ha⟩:=J9 hT τ _ hxv
   obtain⟨b,hb⟩:=J9 hT τ _ hyv
   have hu: ∀c:Fin 3,∃u,T.Qo τ c=Sum.inr u:=by
    intro c
    have hm:G.ref (T.Qo τ c)∈G.build.mem (Sum.inl τ):=by
     show _∈G.Qq τ;simp only[Qq,mem_image,mem_univ,true_and];exact⟨c,rfl⟩
    obtain⟨r,hr⟩:=hf _ hm
    cases h:T.Qo τ c with
    | inl p=>rw[h] at hr;simp[ref] at hr
    | inr u=>exact⟨u,rfl⟩
   by_cases hab:a=b
   ·subst hab;exact ha.symm.trans hb
   · exfalso
     rcases Zo.QcT a b hab with h | h
     · obtain⟨u,hua⟩:=hu a
       have h1:=hT.cyc τ a
       rw[<-h,hua] at h1
       rw[hua] at ha
       rw[hb] at h1
       apply hT.Qbz u
       exact⟨⟨x',ha⟩,⟨y',h1⟩⟩
     · obtain⟨u,hub⟩:=hu b
       have h1:=hT.cyc τ b
       rw[<-h,hub] at h1
       rw[hub] at hb
       rw[ha] at h1
       apply hT.Qbz u
       exact⟨⟨y',hb⟩,⟨x',h1⟩⟩
 · rw[Qb3] at hxv hyv
   have hn:=G.Qbz d.1.1
   simp only[mem_insert,mem_singleton] at hxv hyv
   rcases hxv with hx' | hx'<;>rcases hyv with hy' | hy'
   ·rw[hx',hy']
   ·exact absurd ⟨⟨x',hx'.symm⟩,⟨y',hy'.symm⟩⟩ hn
   ·exact absurd ⟨⟨y',hy'.symm⟩,⟨x',hx'.symm⟩⟩ hn
   ·rw[hx',hy']
omit [Fintype X] [Fintype W] in
lemma Qee (hT:T.Valid) (f:G.build.Fm):Qd8 G.build.src G.build.tgt (G.build.mem f):=by
 rcases f with τ | d
 · left
   have c0:T.rt (T.Qo τ 0)=T.rs (T.Qo τ 1):=hT.cyc τ 0
   have c1:T.rt (T.Qo τ 1)=T.rs (T.Qo τ 2):=hT.cyc τ 1
   have c2:T.rt (T.Qo τ 2)=T.rs (T.Qo τ 0):=hT.cyc τ 2
   have hne: ∀i j:Fin 3,i≠j->G.ref (T.Qo τ i)≠G.ref (T.Qo τ j):=by
    intro i j hij h;exact hij (hT.inj _ _ _ _ (QaA h)).2
   refine⟨G.ref (T.Qo τ 0),G.ref (T.Qo τ 1),G.ref (T.Qo τ 2),hne _ _ (by decide),
    hne _ _ (by decide),hne _ _ (by decide), ?_, ?_, ?_, ?_⟩
   · ext x
     change x∈G.Qq τ↔_
     rw[QdI τ 0]
     simp only[mem_insert,mem_singleton]
     rfl
   ·rw[JB,W4];exact c0
   ·rw[JB,W4];exact c1
   ·rw[JB,W4];exact c2
 · right
   have h:=G.dg _ d.2
   refine⟨Sum.inr d.1.1,Sum.inr d.1.2,by simpa using Qfe d, ?_, ?_, ?_⟩
   · ext x
     change x∈G.QL d↔_
     simp only[QL,mem_insert,mem_singleton]
   ·exact h.1
   ·exact h.2
omit [Fintype X] [Fintype W] in
lemma QcQ (hT:T.Valid) (r:DA D⊕T.U):T.rs r≠T.rt r:=by
 cases r with
 | inl p=>intro h;exact hT.neE p (by simpa[Zo.rs,Zo.rt] using h)
 | inr u=>exact hT.ne u
omit [Fintype X] [Fintype W] in
lemma QcI (hT:T.Valid) (f:G.build.Fm): #(G.build.verts f)= #(G.build.mem f):=by
 rcases f with τ | d
 · have hv:G.build.verts (Sum.inl τ)=univ.image (λ a:Fin 3=>T.rs (T.Qo τ a)):=by
    ext x;constructor
    · intro hx
      obtain⟨a,ha⟩:=J9 hT τ x hx
      exact mem_image.mpr ⟨a,mem_univ _,ha⟩
    · intro hx
      obtain⟨a,_,rfl⟩:=mem_image.mp hx
      unfold Zp.verts
      change _∈(G.Qq τ).image G.build.src∪(G.Qq τ).image G.build.tgt
      simp only[Qq,Finset.mem_union,Finset.mem_image,mem_univ,true_and]
      left
      exact⟨G.ref (T.Qo τ a),⟨a,rfl⟩,W4 _⟩
   rw[hv]
   have h1: #(G.build.mem (Sum.inl τ))=3:=by
    show #(G.Qq τ)=3;rw[Qq,Finset.card_image_of_injective]
    ·simp
    · intro j1 j2 h
      exact(hT.inj _ _ _ _ (QaA h)).2
   rw[h1,Finset.card_image_of_injective]
   ·simp
   · intro a b hab
     by_contra hne
     rcases Zo.QcT a b hne with h | h
     · have hab':T.rs (T.Qo τ a)=T.rs (T.Qo τ b):=hab
       apply QcQ hT (T.Qo τ a)
       rw[hT.cyc,<-h];exact hab'
     · have hab':T.rs (T.Qo τ a)=T.rs (T.Qo τ b):=hab
       apply QcQ hT (T.Qo τ b)
       rw[hT.cyc,<-h];exact hab'.symm
 · rw[Qb3,Finset.card_pair (G.ne _)]
   show _= #(G.QL d)
   rw[QL,Finset.card_pair (by simpa using Qfe d)]
omit [Fintype W] in
theorem QbB (hT:T.Valid) (μ:ℕ) (W7:1<=μ)
  (hmult: ∀s:G.S,(if ∃u,G.name u=s then 1 else 0)+
   #(G.Dg.filter λ d=>d.1=s\/d.2=s)<=μ):Qc6 G.build μ where
 mult:=λ a=>by
  rcases a with p | s
  ·exact(QfZ hT p).trans W7
  ·exact(Qb4 hT s).trans (hmult s)
 uniq:=λ p=>Qds hT p
 Qhf:=λ f p hf=>Qdv hT f p hf
 one:=λ f hf=>Qd5 hT f hf
 cyc:=λ f=>Qee hT f
 Qgm:=λ f=>QcI hT f
 Qa0:=λ a x h=>G.Qa0 a x h
omit [Fintype W] in
theorem cover (hT:T.Valid) (Sel:Finset T.QZ) (Mt:Finset (G.S×G.S)) (hM:Mt⊆G.Dg)
  (hPM: ∀s,#(Mt.filter λ d=>d.1=s\/d.2=s)=
   if ∃u,G.name u=s/\T.Z2 Sel u then 0 else 1):
  ∃F:Finset G.build.Fm,∀a:DA D⊕G.S,
   #(F.filter λ f=>a∈G.build.mem f)=
   (if(∃r,a=Sum.inr r)\/(∃p,(∃τ∈Sel,∃j,T.Qo τ j= .inl p)/\a=Sum.inl p)
    then 1 else 0):=by
 let Md:Finset {d//d∈G.Dg}:=G.Dg.attach.filter λ d=>d.1∈Mt
 refine⟨Sel.map ⟨Sum.inl,Sum.inl_injective⟩∪Md.map ⟨Sum.inr,Sum.inr_injective⟩,λ a=> ?_⟩
 have hsplit: #((Sel.map ⟨Sum.inl,Sum.inl_injective⟩∪Md.map ⟨Sum.inr,Sum.inr_injective⟩).filter
   λ f=>a∈G.build.mem f)=
   #(Sel.filter λ τ=>a∈G.Qq τ)+ #(Md.filter λ d=>a∈G.QL d):=by
  rw[Finset.filter_union,Finset.card_union_of_disjoint,Finset.filter_map,Finset.filter_map,
   Finset.card_map,Finset.card_map]
  ·rfl
  · rw[Finset.disjoint_left]
    intro f hf1 hf2
    simp only[mem_filter,mem_map,Function.Embedding.coeFn_mk] at hf1 hf2
    obtain⟨⟨τ,_,rfl⟩,_⟩:=hf1
    obtain⟨⟨d,_,hd⟩,_⟩:=hf2
    exact absurd hd (by simp)
 rw[hsplit]
 have htri: #(Sel.filter λ τ=>a∈G.Qq τ)=
   if ∃τ∈Sel,∃j,G.ref (T.Qo τ j)=a then 1 else 0:=by
  have hle: #(Sel.filter λ τ=>a∈G.Qq τ)<=1:=
   (card_le_card (filter_subset_filter _ (subset_univ Sel))).trans (Qa3 hT a)
  split_ifs with h
  · obtain⟨τ,hτ,j,hj⟩:=h
    have:0< #(Sel.filter λ τ=>a∈G.Qq τ):=
     card_pos.mpr ⟨τ,mem_filter.mpr ⟨hτ,by
      simp only[Qq,mem_image,mem_univ,true_and];exact⟨j,hj⟩⟩⟩
    omega
  · rw[card_eq_zero,filter_eq_empty_iff]
    intro τ hτ ha
    simp only[Qq,mem_image,mem_univ,true_and] at ha
    obtain⟨j,hj⟩:=ha
    exact h ⟨τ,hτ,j,hj⟩
 rw[htri]
 rcases a with p | s
 · have hd0: #(Md.filter λ d=>(Sum.inl p:DA D⊕G.S)∈G.QL d)=0:=by
    rw[card_eq_zero,filter_eq_empty_iff];intro d _ hd;simp[QL] at hd
   rw[hd0,add_zero]
   have e:(∃τ∈Sel,∃j,G.ref (T.Qo τ j)=Sum.inl p)↔
     ∃τ∈Sel,∃j,T.Qo τ j=Sum.inl p:=by
    constructor
    ·rintro⟨τ,hτ,j,hj⟩;exact⟨τ,hτ,j,JW hj⟩
    ·rintro⟨τ,hτ,j,hj⟩;exact⟨τ,hτ,j,by rw[hj];rfl⟩
   by_cases hc: ∃τ∈Sel,∃j,T.Qo τ j=Sum.inl p
   ·rw[if_pos (e.mpr hc),if_pos (Or.inr ⟨p,hc,rfl⟩)]
   · rw[if_neg (λ h=>hc (e.mp h)),if_neg]
     rintro(⟨r,hr⟩ | ⟨p',hp',hpp⟩)
     ·simp at hr
     ·simp only[Sum.inl.injEq] at hpp;subst hpp;exact hc hp'
 · rw[if_pos (Or.inl ⟨s,rfl⟩)]
   have hdig: #(Md.filter λ d=>(Sum.inr s:DA D⊕G.S)∈G.QL d)=
     #(Mt.filter λ d=>d.1=s\/d.2=s):=by
    rw[<-Finset.card_map (Function.Embedding.subtype _)]
    congr 1
    ext d
    simp only[Md,mem_map,mem_filter,mem_attach,true_and,Function.Embedding.coe_subtype,
     QL,mem_insert,mem_singleton,Sum.inr.injEq]
    constructor
    ·rintro⟨d',⟨h1,h2⟩,rfl⟩;exact⟨h1,by tauto⟩
    ·rintro⟨h1,h2⟩;exact⟨⟨d,hM h1⟩,⟨h1,by tauto⟩,rfl⟩
   rw[hdig,hPM s]
   have e:(∃τ∈Sel,∃j,G.ref (T.Qo τ j)=Sum.inr s)↔
     ∃u,G.name u=s/\T.Z2 Sel u:=by
    constructor
    · rintro⟨τ,hτ,j,hj⟩
      cases hr:T.Qo τ j with
      | inl p=>rw[hr] at hj;simp[ref] at hj
      | inr u=>
       rw[hr] at hj;simp only[ref,Sum.inr.injEq] at hj;exact⟨u,hj,τ,hτ,j,hr⟩
    · rintro⟨u,rfl,τ,hτ,j,hj⟩
      exact⟨τ,hτ,j,by rw[hj];rfl⟩
   by_cases hc: ∃u,G.name u=s/\T.Z2 Sel u
   ·rw[if_pos (e.mpr hc),if_pos hc]
   ·rw[if_neg (λ h=>hc (e.mp h)),if_neg hc]
end JU
theorem Qb1 {T:Zo X W D} (hT:T.Valid) (G:JU T) (μ:ℕ) (W7:1<=μ)
  (hmult: ∀s:G.S,(if ∃u,G.name u=s then 1 else 0)+
   #(G.Dg.filter λ d=>d.1=s\/d.2=s)<=μ)
  (hsel: ∀J:Finset (DA D),
   (∀x,#(J.filter λ p=>p.1.1=x)= #(J.filter λ p=>p.1.2=x))->
   ∃Sel:Finset T.QZ,(∀p,(∃τ∈Sel,∃j,T.Qo τ j= .inl p)↔p∈J)/\
    ∃Mt⊆G.Dg,∀s,#(Mt.filter λ d=>d.1=s\/d.2=s)=
     if ∃u,G.name u=s/\T.Z2 Sel u then 0 else 1)
  (m:ℕ) (β C:ℝ)
  (ZR: ∀x:X⊕W,(#{a:DA D⊕G.S | G.build.src a=x}+
   #{a:DA D⊕G.S | G.build.tgt a=x}:ℝ)<=C*(m:ℝ)^(1-β/4))
  (hW:(Fintype.card W:ℝ)<=C*(m:ℝ)^(1-β/4)):
  (QY.QJ G.build).Qn μ m β C:=by
 refine Qbm G.build μ (JU.QbB hT μ W7 hmult) (λ J hJ=> ?_) m β C
  ZR hW
 obtain⟨Sel,hSJ,Mt,hM,hPM⟩:=hsel J hJ
 obtain⟨F,hF⟩:=JU.cover hT Sel Mt hM hPM
 refine⟨F,λ a=> ?_⟩
 rw[hF a]
 congr 1
 apply propext
 apply or_congr_right
 constructor
 ·rintro⟨p,hp,rfl⟩;exact⟨p,(hSJ p).mp hp,rfl⟩
 ·rintro⟨p,hp,rfl⟩;exact⟨p,(hSJ p).mpr hp,rfl⟩
end
end Build
end Qa.Qd.T4FLink
end
section
namespace Qa.Qd.T4F
open Finset Qa.Qd.T8
open scoped Classical
noncomputable section
section Qjl
abbrev ZO (r:ℕ):=Fin r⊕Fin r
structure FP (X:Type) (D:X->X->Prop) where
 H:ℕ
 r:ℕ
 g:X->Fin H
 col:DA D->Fin r
 π:Fin 6->Equiv.Perm (Fin H)
namespace FP
variable {X : Type} [Fintype X] {D : X -> X -> Prop} (P : FP X D)
abbrev V:=X⊕(Fin P.H⊕ZO P.r)
def Qz:Finset (Fin 6×Fin P.H):=Finset.univ.filter λ a=>a.2≠P.π a.1 a.2
abbrev Sk:={a:Fin 6×Fin P.H//a∈P.Qz}
variable {P}
def _root_.Qa.Qd.T4F.FP.tl (a:P.Sk):Fin P.H:=a.1.2
def _root_.Qa.Qd.T4F.FP.hd (a:P.Sk):Fin P.H:=P.π a.1.1 a.1.2
variable (P)
lemma Qf4 (a:P.Sk):FP.tl a≠FP.hd a:=by
 have:=a.2;simpa[Qz,FP.tl,FP.hd] using this
abbrev QZ:=(DA D×Fin 3)⊕(P.Sk×ZO P.r)
variable {P}
def ru (a:P.Sk):ZO P.r->Fin P.H
 | .inl _=>FP.tl a
 | .inr _=>FP.hd a
def rv (a:P.Sk):ZO P.r->Fin P.H
 | .inl _=>FP.hd a
 | .inr _=>FP.tl a
variable (P)
def ZG:P.QZ->Fin 3->P.V
 | .inl (p,κ),j=>
   (![![.inl p.1.1, .inl p.1.2, .inr (.inr (.inl (P.col p)))],
     ![.inl p.1.2, .inr (.inl (P.g p.1.2)), .inr (.inr (.inl (P.col p)))],
     ![.inr (.inl (P.g p.1.1)), .inl p.1.1, .inr (.inr (.inl (P.col p)))]] κ) j
 | .inr (a,l),j=> ![.inr (.inl (ru a l)), .inr (.inl (rv a l)), .inr (.inr l)] j
def isD:P.QZ×Fin 3->Prop
 | (.inl (_,κ),j)=>κ=0/\j=0
 | (.inr _,_)=>False
abbrev Tn:={q:P.QZ×Fin 3// ¬P.isD q}
def Wq (n:P.Tn):P.V:=P.ZG n.1.1 n.1.2
def Wi (n:P.Tn):P.V:=P.ZG n.1.1 (n.1.2+1)
def Qf (a b:P.V):ℕ:= #{n:P.Tn | P.Wq n=a/\P.Wi n=b}
def Qi (a b:P.V):ℕ:=
 if a=b then 0 else
 match a,b with
 | .inl _, .inr (.inl _)=>if 12<=P.Qf a b then P.Qf a b else 0
 | .inr (.inl _), .inl _=>if 12<=P.Qf a b then P.Qf a b else 0
 | .inr (.inl _), .inr (.inl _)=>if 12<=P.Qf a b then P.Qf a b else 0
 | .inr (.inl _), .inr (.inr _)=>max (P.Qf a b) (P.Qf b a)-P.Qf a b
 | .inr (.inr _), .inr (.inl _)=>max (P.Qf a b) (P.Qf b a)-P.Qf a b
 | _,_=>0
abbrev Ex:=(e:P.V×P.V)×Fin (P.Qi e.1 e.2)
abbrev U:=P.Tn⊕P.Ex
def us:P.U->P.V
 | .inl n=>P.Wq n
 | .inr e=>e.1.1
def ut:P.U->P.V
 | .inl n=>P.Wi n
 | .inr e=>e.1.2
def Qo (τ:P.QZ) (j:Fin 3):DA D⊕P.Tn:=
 match τ with
 | .inl (p,κ)=>if h:κ=0/\j=0 then .inl p else .inr ⟨(.inl (p,κ),j),h⟩
 | .inr (a,l)=> .inr ⟨(.inr (a,l),j),λ h=>h⟩
abbrev Zi:WP.Zo X (Fin P.H⊕ZO P.r) D where
 QZ:=P.QZ
 U:=P.Tn
 us:=P.Wq
 ut:=P.Wi
 Qo:=P.Qo
end FP
section Qio
variable {X : Type} [Fintype X] {D : X -> X -> Prop} (P : FP X D)
lemma Qb9 (p:DA D):P.Qo (.inl (p,0)) 0= .inl p:=by
 simp[FP.Qo]
lemma Qgy (τ:P.QZ) (j:Fin 3):
  P.Zi.rt (P.Zi.Qo τ j)=P.Zi.rs (P.Zi.Qo τ (j+1)):=by
 rcases τ with⟨p,κ⟩ | ⟨a,l⟩
 · fin_cases κ<;>fin_cases j<;>
    simp[FP.Zi,FP.Qo,WP.Zo.rs,WP.Zo.rt,FP.Wq,FP.Wi,FP.ZG]
 ·fin_cases j<;>simp[FP.Zi,FP.Qo,WP.Zo.rs,WP.Zo.rt,FP.Wq,FP.Wi,FP.ZG]
lemma QgZ (τ:P.QZ) (j:Fin 3) (τ':P.QZ) (j':Fin 3) (h:P.Qo τ j=P.Qo τ' j'):
  τ=τ'/\j=j':=by
 rcases τ with⟨p,κ⟩ | ⟨a,l⟩<;>rcases τ' with⟨p',κ'⟩ | ⟨a',l'⟩<;>simp only[FP.Qo] at h
 · by_cases h1:κ=0/\j=0<;>by_cases h2:κ'=0/\j'=0<;>simp[h1,h2,Subtype.ext_iff] at h⊢
   · obtain⟨rfl,rfl⟩:=h1
     obtain⟨rfl,rfl⟩:=h2
     exact h
   ·tauto
 ·by_cases h1:κ=0/\j=0<;>simp[h1,Subtype.ext_iff] at h
 ·by_cases h1:κ'=0/\j'=0<;>simp[h1,Subtype.ext_iff] at h
 · have h':=Subtype.mk.inj (Sum.inr.inj h)
   exact⟨(Prod.mk.inj h').1,(Prod.mk.inj h').2⟩
lemma Qgs (τ:P.QZ) (j:Fin 3) (p:DA D) (h:P.Qo τ j= .inl p):
  τ= .inl (p,0)/\j=0:=by
 rcases τ with⟨q,κ⟩ | ⟨a,l⟩<;>simp only[FP.Qo] at h
 · by_cases h1:κ=0/\j=0
   · simp[h1] at h
     obtain⟨rfl,rfl⟩:=h1
     simp[h]
   ·simp[h1] at h
 ·simp at h
lemma QeN (τ:P.QZ) (j:Fin 3) (p:DA D)
  (h:P.Zi.Qo τ j= .inl p):
  ∃w:Fin P.H⊕ZO P.r,P.Zi.rt (P.Zi.Qo τ (j+1))= .inr w:=by
 obtain⟨rfl,rfl⟩:=Qgs P τ j p h
 exact⟨.inr (.inl (P.col p)),by simp[FP.Zi,FP.Qo,WP.Zo.rt,FP.Wi,FP.ZG]⟩
lemma Qe4 (a:P.V):P.Qi a a=0:=by simp[FP.Qi]
lemma Qas (x y:X):P.Qi (.inl x) (.inl y)=0:=by
 unfold FP.Qi;split_ifs<;>rfl
lemma QfP {a b:P.V} (h:0<P.Qi a b):
  (∃n:P.Tn,P.Wq n=a\/P.Wi n=a)/\(∃n:P.Tn,P.Wq n=b\/P.Wi n=b):=by
 have h1:0<P.Qf a b\/0<P.Qf b a:=by
  by_cases hab:a=b
  ·subst hab;simp[FP.Qi] at h
  · simp only[FP.Qi,hab,if_false] at h
    rcases a with x | z | l<;>rcases b with y | z' | l'<;>
     first | (simp at h;done) | (left;simp at h;split_ifs at h<;>omega) | (left;simpa using h) | (right;simp at h;omega)
 rcases h1 with h1 | h1
 · obtain⟨n,hn⟩:=Finset.card_pos.mp h1
   simp only[mem_filter,mem_univ,true_and] at hn
   exact⟨⟨n,Or.inl hn.1⟩,⟨n,Or.inr hn.2⟩⟩
 · obtain⟨n,hn⟩:=Finset.card_pos.mp h1
   simp only[mem_filter,mem_univ,true_and] at hn
   exact⟨⟨n,Or.inr hn.2⟩,⟨n,Or.inl hn.1⟩⟩
lemma QdL (n:P.Tn): ¬((∃x,P.Wq n= .inl x)/\(∃y,P.Wi n= .inl y)):=by
 obtain⟨⟨τ,j⟩,hq⟩:=n;rintro⟨⟨x,hx⟩,⟨y,hy⟩⟩;rcases τ with⟨p,κ⟩ | ⟨a,l⟩
 · fin_cases κ<;>fin_cases j<;>
    first | exact hq ⟨rfl,rfl⟩ | simp[FP.Wq,FP.Wi,FP.ZG] at hx hy
 ·fin_cases j<;>simp[FP.Wq,FP.Wi,FP.ZG] at hx hy
lemma Qau (n:P.Tn) (x:X) (h:P.Wq n= .inl x\/P.Wi n= .inl x):
  ∃p:DA D,p.1.1=x\/p.1.2=x:=by
 obtain⟨⟨τ,j⟩,hq⟩:=n
 rcases τ with⟨p,κ⟩ | ⟨a,l⟩
 · refine⟨p, ?_⟩
   fin_cases κ<;>fin_cases j<;>
    simp[FP.Wq,FP.Wi,FP.ZG] at h⊢ <;>tauto
 ·fin_cases j<;>simp[FP.Wq,FP.Wi,FP.ZG] at h
lemma Qbk (u:P.U):P.us u≠P.ut u:=by
 rcases u with⟨⟨τ,j⟩,hq⟩ | ⟨e,i⟩
 · rcases τ with⟨p,κ⟩ | ⟨a,l⟩
   · fin_cases κ<;>fin_cases j<;>
      first | exact absurd ⟨rfl,rfl⟩ hq | simp[FP.us,FP.ut,FP.Wq,FP.Wi,FP.ZG]
   · have hne:=FP.Qf4 P a
     fin_cases j<;>cases l<;>simp[FP.us,FP.ut,FP.Wq,FP.Wi,FP.ZG,FP.ru,FP.rv,hne,hne.symm]
 · intro h
   have:e.1=e.2:=h
   have h0:P.Qi e.1 e.2=0:=by rw[<-this];exact Qe4 P _
   have:=i.2
   omega
lemma Wc (τ:P.QZ) (j:Fin 3) (n:P.Tn):
  P.Qo τ j= .inr n↔(τ,j)=n.1:=by
 obtain⟨⟨τ',j'⟩,hq⟩:=n
 rcases τ with⟨p,κ⟩ | ⟨a,l⟩
 · by_cases h1:κ=0/\j=0
   · have e:P.Qo (.inl (p,κ)) j= .inl p:=by simp[FP.Qo,h1]
     rw[e]
     refine iff_of_false (by simp) ?_
     intro h
     apply hq
     have h':(Sum.inl (p,κ),j)=(τ',j'):=h
     rw[<-h']
     exact h1
   ·simp[FP.Qo,h1,Subtype.ext_iff]
 ·simp[FP.Qo,Subtype.ext_iff]
theorem Qbn (hirr: ∀p:DA D,p.1.1≠p.1.2):P.Zi.Valid where
 cyc:=Qgy P
 inj:=QgZ P
 QiO:=λ n=>⟨n.1.1,n.1.2,(Wc P _ _ n).mpr rfl⟩
 Qgt:=λ p=>⟨.inl (p,0),0,Qb9 P p⟩
 Qgu:=QeN P
 ne:=λ n=>Qbk P (.inl n)
 Qbz:=λ n=>QdL P n
 neE:=hirr
 Qa0:=λ n x hx=>Qau P n x hx
end Qio
section Qfy
variable {X : Type} [Fintype X] {D : X -> X -> Prop} (P : FP X D)
def FP.cs (τ:P.QZ) (a b:P.V):ℕ:=
 #{j:Fin 3 | ¬P.isD (τ,j)/\P.ZG τ j=a/\P.ZG τ (j+1)=b}
def FP.QW (Sel:Finset P.QZ) (a b:P.V):ℕ:= ∑τ∈Sel,P.cs τ a b
lemma Qa7 (Sel:Finset P.QZ) (a b:P.V):
  #{u:P.Tn | P.Zi.Z2 Sel u/\P.Wq u=a/\P.Wi u=b}=
   P.QW Sel a b:=by
 have h1: ∀n:P.Tn,(P.Zi.Z2 Sel n/\P.Wq n=a/\P.Wi n=b)↔
   (n.1.1∈Sel/\P.ZG n.1.1 n.1.2=a/\P.ZG n.1.1 (n.1.2+1)=b):=by
  intro n
  have:P.Zi.Z2 Sel n↔n.1.1∈Sel:=by
   constructor
   · rintro⟨τ,hτ,j,hj⟩
     have h:=(Wc P τ j n).mp hj
     have h':τ=n.1.1:=congrArg Prod.fst h
     rw[<-h'];exact hτ
   · intro hn
     exact⟨n.1.1,hn,n.1.2,(Wc P _ _ n).mpr rfl⟩
  rw[this];rfl
 rw[Finset.card_filter]
 simp only[h1]
 unfold FP.QW FP.cs
 rw[<-Finset.sum_subtype (Finset.univ.filter λ q:P.QZ×Fin 3=> ¬P.isD q)
  (λ q=>by simp) (λ q=>if(q.1∈Sel/\P.ZG q.1 q.2=a/\P.ZG q.1 (q.2+1)=b) then 1 else 0)]
 rw[Finset.sum_filter,Fintype.sum_prod_type]
 have: ∑τ∈Sel,#(Finset.univ.filter λ j:Fin 3=>
   ¬P.isD (τ,j)/\P.ZG τ j=a/\P.ZG τ (j+1)=b)=
   ∑τ:P.QZ,if τ∈Sel then #(Finset.univ.filter λ j:Fin 3=>
    ¬P.isD (τ,j)/\P.ZG τ j=a/\P.ZG τ (j+1)=b) else 0:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter]
 rw[this]
 apply Finset.sum_congr rfl
 intro τ _
 by_cases hτ:τ∈Sel
 · simp only[hτ,if_true,true_and,Finset.card_filter]
   apply Finset.sum_congr rfl
   intro j _
   by_cases h:P.isD (τ,j)<;>simp[h]
 ·simp[hτ]
lemma Qcv (τ:P.QZ) (a b:P.V):P.cs τ a b=
  ∑j:Fin 3,if(¬P.isD (τ,j)/\P.ZG τ j=a/\P.ZG τ (j+1)=b) then 1 else 0:=by
 rw[FP.cs,Finset.card_filter]
lemma ZJ (p:DA D) (a b:P.V):P.cs (.inl (p,0)) a b=
  (if(Sum.inl p.1.2:P.V)=a/\(Sum.inr (Sum.inr (Sum.inl (P.col p))):P.V)=b then 1 else 0)+
  (if(Sum.inr (Sum.inr (Sum.inl (P.col p))):P.V)=a/\(Sum.inl p.1.1:P.V)=b then 1 else 0):=by
 rw[Qcv,Fin.sum_univ_three]
 simp[FP.isD,FP.ZG]
lemma ZI (p:DA D) (a b:P.V):P.cs (.inl (p,1)) a b=
  (if(Sum.inl p.1.2:P.V)=a/\(Sum.inr (Sum.inl (P.g p.1.2)):P.V)=b then 1 else 0)+
  (if(Sum.inr (Sum.inl (P.g p.1.2)):P.V)=a/\(Sum.inr (Sum.inr (Sum.inl (P.col p))):P.V)=b then 1 else 0)+
  (if(Sum.inr (Sum.inr (Sum.inl (P.col p))):P.V)=a/\(Sum.inl p.1.2:P.V)=b then 1 else 0):=by
 rw[Qcv,Fin.sum_univ_three]
 simp[FP.isD,FP.ZG]
lemma ZL (p:DA D) (a b:P.V):P.cs (.inl (p,2)) a b=
  (if(Sum.inr (Sum.inl (P.g p.1.1)):P.V)=a/\(Sum.inl p.1.1:P.V)=b then 1 else 0)+
  (if(Sum.inl p.1.1:P.V)=a/\(Sum.inr (Sum.inr (Sum.inl (P.col p))):P.V)=b then 1 else 0)+
  (if(Sum.inr (Sum.inr (Sum.inl (P.col p))):P.V)=a/\(Sum.inr (Sum.inl (P.g p.1.1)):P.V)=b then 1 else 0):=by
 rw[Qcv,Fin.sum_univ_three]
 simp[FP.isD,FP.ZG]
lemma Z3 (α:P.Sk) (l:ZO P.r) (a b:P.V):P.cs (.inr (α,l)) a b=
  (if(Sum.inr (Sum.inl (FP.ru α l)):P.V)=a/\(Sum.inr (Sum.inl (FP.rv α l)):P.V)=b then 1 else 0)+
  (if(Sum.inr (Sum.inl (FP.rv α l)):P.V)=a/\(Sum.inr (Sum.inr l):P.V)=b then 1 else 0)+
  (if(Sum.inr (Sum.inr l):P.V)=a/\(Sum.inr (Sum.inl (FP.ru α l)):P.V)=b then 1 else 0):=by
 rw[Qcv,Fin.sum_univ_three]
 simp[FP.isD,FP.ZG]
def FP.QA (J:Finset (DA D)) (fr gr:Fin P.r->Finset (Fin 6×Fin P.H)):Finset P.QZ:=
 Finset.univ.filter λ τ=>match τ with
  | .inl (p,_)=>p∈J
  | .inr (a, .inl i)=>a.1∈fr i
  | .inr (a, .inr j)=>a.1∈gr j
lemma QR (J:Finset (DA D)) (fr gr:Fin P.r->Finset (Fin 6×Fin P.H)) (a b:P.V):
  P.QW (P.QA J fr gr) a b=
   (∑p∈J,(P.cs (.inl (p,0)) a b+P.cs (.inl (p,1)) a b+P.cs (.inl (p,2)) a b))+
   (∑i:Fin P.r,∑α:P.Sk,if α.1∈fr i then P.cs (.inr (α, .inl i)) a b else 0)+
   (∑j:Fin P.r,∑α:P.Sk,if α.1∈gr j then P.cs (.inr (α, .inr j)) a b else 0):=by
 unfold FP.QW FP.QA
 rw[Finset.sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
 simp only[Fin.sum_univ_three,Fintype.sum_sum_type]
 rw[add_assoc]
 congr 1
 · calc _= ∑x:DA D,if x∈J then(P.cs (Sum.inl (x,0)) a b+P.cs (Sum.inl (x,1)) a b+
         P.cs (Sum.inl (x,2)) a b) else 0:=
     Finset.sum_congr rfl (λ x _=>by by_cases hx:x∈J<;>simp[hx])
    _=_:=by rw[Finset.sum_ite_mem,Finset.univ_inter]
 · rw[Finset.sum_add_distrib]
   congr 1<;>convert Finset.sum_comm
lemma Qaq (F:Finset (Fin 6×Fin P.H)) (hF:F⊆P.Qz) (ψ:Fin 6×Fin P.H->ℕ):
  ∑α:P.Sk,(if α.1∈F then ψ α.1 else 0)= ∑a∈F,ψ a:=by
 rw[Finset.sum_coe_sort P.Qz (λ a=>if a∈F then ψ a else 0),Finset.sum_ite_mem,
  Finset.inter_eq_right.mpr hF]
section QiM
variable (J : Finset (DA D)) (fr gr : Fin P.r -> Finset (Fin 6 × Fin P.H))
 (hf: ∀i,fr i⊆P.Qz) (hg: ∀i,gr i⊆P.Qz)
include hf hg
lemma QhW (z:Fin P.H) (i:Fin P.r):
  P.QW (P.QA J fr gr) (.inr (.inl z)) (.inr (.inr (.inl i)))=
   #(J.filter λ p=>P.g p.1.2=z/\P.col p=i)+
   #((fr i).filter λ a=>P.π a.1 a.2=z):=by
 rw[QR]
 simp only[ZJ,ZI,ZL,Z3]
 simp[FP.ru,FP.rv]
 rw[Finset.sum_eq_single i (λ b _ hb=>by simp[hb]) (by simp)]
 simp only[and_true,true_and]
 rw[<-Finset.univ_eq_attach,Finset.card_filter]
 convert Qaq P (fr i) (hf i) (λ a=>if P.π a.1 a.2=z then 1 else 0)<;>rfl
lemma Qh2 (z:Fin P.H) (i:Fin P.r):
  P.QW (P.QA J fr gr) (.inr (.inr (.inl i))) (.inr (.inl z))=
   #(J.filter λ p=>P.col p=i/\P.g p.1.1=z)+
   #((fr i).filter λ a=>a.2=z):=by
 rw[QR]
 simp only[ZJ,ZI,ZL,Z3]
 simp[FP.ru,FP.rv]
 rw[Finset.sum_eq_single i (λ b _ hb=>by simp[hb]) (by simp)]
 simp only[and_true,true_and]
 rw[<-Finset.univ_eq_attach,Finset.card_filter]
 convert Qaq P (fr i) (hf i) (λ a=>if a.2=z then 1 else 0)<;>rfl
lemma QhA (z:Fin P.H) (j:Fin P.r):
  P.QW (P.QA J fr gr) (.inr (.inl z)) (.inr (.inr (.inr j)))=
   #((gr j).filter λ a=>a.2=z):=by
 rw[QR]
 simp only[ZJ,ZI,ZL,Z3]
 simp[FP.ru,FP.rv]
 rw[Finset.sum_eq_single j (λ b _ hb=>by simp[hb]) (by simp)]
 simp only[and_true,true_and]
 rw[<-Finset.univ_eq_attach,Finset.card_filter]
 convert Qaq P (gr j) (hg j) (λ a=>if a.2=z then 1 else 0)<;>rfl
lemma Qht (z:Fin P.H) (j:Fin P.r):
  P.QW (P.QA J fr gr) (.inr (.inr (.inr j))) (.inr (.inl z))=
   #((gr j).filter λ a=>P.π a.1 a.2=z):=by
 rw[QR]
 simp only[ZJ,ZI,ZL,Z3]
 simp[FP.ru,FP.rv]
 rw[Finset.sum_eq_single j (λ b _ hb=>by simp[hb]) (by simp)]
 simp only[and_true,true_and]
 rw[<-Finset.univ_eq_attach,Finset.card_filter]
 convert Qaq P (gr j) (hg j) (λ a=>if P.π a.1 a.2=z then 1 else 0)<;>rfl
lemma Qir (x:X) (i:Fin P.r):
  P.QW (P.QA J fr gr) (.inl x) (.inr (.inr (.inl i)))=
   #(J.filter λ p=>p.1.2=x/\P.col p=i)+ #(J.filter λ p=>p.1.1=x/\P.col p=i):=by
 rw[QR]
 simp only[ZJ,ZI,ZL,Z3]
 simp[FP.ru,FP.rv]
 rw[Finset.sum_add_distrib,Finset.card_filter,Finset.card_filter]
lemma Qh0 (x:X) (i:Fin P.r):
  P.QW (P.QA J fr gr) (.inr (.inr (.inl i))) (.inl x)=
   #(J.filter λ p=>P.col p=i/\p.1.1=x)+ #(J.filter λ p=>P.col p=i/\p.1.2=x):=by
 rw[QR]
 simp only[ZJ,ZI,ZL,Z3]
 simp[FP.ru,FP.rv]
 rw[Finset.sum_add_distrib,Finset.card_filter,Finset.card_filter]
lemma Qhx (x:X) (z:Fin P.H):
  P.QW (P.QA J fr gr) (.inl x) (.inr (.inl z))=
   #(J.filter λ p=>p.1.2=x/\P.g p.1.2=z):=by
 rw[QR]
 simp only[ZJ,ZI,ZL,Z3]
 simp[FP.ru,FP.rv]
lemma QhV (x:X) (z:Fin P.H):
  P.QW (P.QA J fr gr) (.inr (.inl z)) (.inl x)=
   #(J.filter λ p=>P.g p.1.1=z/\p.1.1=x):=by
 rw[QR]
 simp only[ZJ,ZI,ZL,Z3]
 simp[FP.ru,FP.rv]
lemma QfF (z z':Fin P.H):
  P.QW (P.QA J fr gr) (.inr (.inl z)) (.inr (.inl z'))=
   ∑i:Fin P.r,#((fr i).filter λ a=>a.2=z/\P.π a.1 a.2=z')+
   ∑j:Fin P.r,#((gr j).filter λ a=>P.π a.1 a.2=z/\a.2=z'):=by
 rw[QR]
 simp only[ZJ,ZI,ZL,Z3]
 simp[FP.ru,FP.rv]
 congr 1
 · refine Finset.sum_congr rfl λ i _=> ?_
   rw[<-Finset.univ_eq_attach,Finset.card_filter]
   convert Qaq P (fr i) (hf i) (λ a=>if a.2=z/\P.π a.1 a.2=z' then 1 else 0)<;>rfl
 · refine Finset.sum_congr rfl λ i _=> ?_
   rw[<-Finset.univ_eq_attach,Finset.card_filter]
   convert Qaq P (gr i) (hg i) (λ a=>if P.π a.1 a.2=z/\a.2=z' then 1 else 0)<;>rfl
lemma Qf6 (x y:X):P.QW (P.QA J fr gr) (.inl x) (.inl y)=0:=by
 rw[QR];simp only[ZJ,ZI,ZL,Z3];simp[FP.ru,FP.rv];trace_state
lemma Qgc (x:X) (j:Fin P.r):P.QW (P.QA J fr gr) (.inl x) (.inr (.inr (.inr j)))=0:=by
 rw[QR];simp only[ZJ,ZI,ZL,Z3];simp[FP.ru,FP.rv];trace_state
lemma Qfz (x:X) (j:Fin P.r):P.QW (P.QA J fr gr) (.inr (.inr (.inr j))) (.inl x)=0:=by
 rw[QR];simp only[ZJ,ZI,ZL,Z3];simp[FP.ru,FP.rv];trace_state
lemma JN (l l':ZO P.r):P.QW (P.QA J fr gr) (.inr (.inr l)) (.inr (.inr l'))=0:=by
 rw[QR];simp only[ZJ,ZI,ZL,Z3];simp[FP.ru,FP.rv];trace_state
end QiM
lemma Qah (fr gr:Fin P.r->Finset (Fin 6×Fin P.H))
  (hf: ∀i,fr i⊆P.Qz) (hg: ∀i,gr i⊆P.Qz)
  (hFG: ∀a∈P.Qz,#{j:Fin P.r | a∈gr j}= #{i:Fin P.r | a∈fr i})
  (ψ:Fin 6×Fin P.H->Prop) [DecidablePred ψ]:
  ∑i:Fin P.r,#((fr i).filter ψ)= ∑j:Fin P.r,#((gr j).filter ψ):=by
 have key: ∀F:Fin P.r->Finset (Fin 6×Fin P.H),(∀i,F i⊆P.Qz)->
   ∑i:Fin P.r,#((F i).filter ψ)=
    ∑a∈P.Qz.filter ψ,#{i:Fin P.r | a∈F i}:=by
  intro F hF
  have h1: ∀i,#((F i).filter ψ)= ∑a∈P.Qz.filter ψ,if a∈F i then 1 else 0:=by
   intro i;rw[<-Finset.card_filter];congr 1;ext a;simp only[Finset.mem_filter];constructor
   ·rintro⟨h1,h2⟩;exact⟨⟨hF i h1,h2⟩,h1⟩
   ·rintro⟨⟨_,h2⟩,h1⟩;exact⟨h1,h2⟩
  simp only[h1]
  rw[Finset.sum_comm]
  simp only[Finset.card_filter]
 rw[key fr hf,key gr hg]
 exact Finset.sum_congr rfl λ a ha=>(hFG a (Finset.mem_filter.mp ha).1).symm
section Qh3
variable (J : Finset (DA D)) (fr gr : Fin P.r -> Finset (Fin 6 × Fin P.H))
structure QaG:Prop where
 hf: ∀i,fr i⊆P.Qz
 hg: ∀i,gr i⊆P.Qz
 hJ: ∀x,#(J.filter λ p=>p.1.1=x)= #(J.filter λ p=>p.1.2=x)
 QiN: ∀i z,((#((fr i).filter λ a=>a.2=z):ℕ):ℤ)- #((fr i).filter λ a=>P.π a.1 a.2=z)=
  (#(J.filter λ p=>P.g p.1.2=z/\P.col p=i):ℕ)- #(J.filter λ p=>P.col p=i/\P.g p.1.1=z)
 QiL: ∀j z,#((gr j).filter λ a=>a.2=z)= #((gr j).filter λ a=>P.π a.1 a.2=z)
 fg: ∀a∈P.Qz,#{j:Fin P.r | a∈gr j}= #{i:Fin P.r | a∈fr i}
section
variable {P J fr gr} (h : QaG P J fr gr)
include h
lemma QhO (x:X) (z:Fin P.H):
  P.QW (P.QA J fr gr) (.inl x) (.inr (.inl z))=P.QW (P.QA J fr gr) (.inr (.inl z)) (.inl x):=by
 rw[Qhx P J fr gr h.hf h.hg,QhV P J fr gr h.hf h.hg]
 by_cases hz:P.g x=z
 · have e1:(J.filter λ p=>p.1.2=x/\P.g p.1.2=z)=J.filter λ p=>p.1.2=x:=
    Finset.filter_congr λ p _=>by
     constructor
     ·exact λ h=>h.1
     ·intro h1;exact⟨h1,by rw[h1];exact hz⟩
   have e2:(J.filter λ p=>P.g p.1.1=z/\p.1.1=x)=J.filter λ p=>p.1.1=x:=
    Finset.filter_congr λ p _=>by
     constructor
     ·exact λ h=>h.2
     ·intro h1;exact⟨by rw[h1];exact hz,h1⟩
   rw[e1,e2,h.hJ x]
 · have e1:(J.filter λ p=>p.1.2=x/\P.g p.1.2=z)=∅:=
    Finset.filter_eq_empty_iff.mpr λ p _ hp=>hz (by rw[<-hp.1];exact hp.2)
   have e2:(J.filter λ p=>P.g p.1.1=z/\p.1.1=x)=∅:=
    Finset.filter_eq_empty_iff.mpr λ p _ hp=>hz (by rw[<-hp.2];exact hp.1)
   rw[e1,e2]
lemma Qh1 (x:X) (i:Fin P.r):
  P.QW (P.QA J fr gr) (.inl x) (.inr (.inr (.inl i)))=
   P.QW (P.QA J fr gr) (.inr (.inr (.inl i))) (.inl x):=by
 rw[Qir P J fr gr h.hf h.hg,Qh0 P J fr gr h.hf h.hg,add_comm]
 congr 1<;>exact congrArg _ (Finset.filter_congr λ p _=>and_comm)
lemma Qhv (z:Fin P.H) (i:Fin P.r):
  P.QW (P.QA J fr gr) (.inr (.inl z)) (.inr (.inr (.inl i)))=
   P.QW (P.QA J fr gr) (.inr (.inr (.inl i))) (.inr (.inl z)):=by
 rw[QhW P J fr gr h.hf h.hg,Qh2 P J fr gr h.hf h.hg]
 have:=h.QiN i z
 omega
lemma QhG (z:Fin P.H) (j:Fin P.r):
  P.QW (P.QA J fr gr) (.inr (.inl z)) (.inr (.inr (.inr j)))=
   P.QW (P.QA J fr gr) (.inr (.inr (.inr j))) (.inr (.inl z)):=by
 rw[QhA P J fr gr h.hf h.hg,Qht P J fr gr h.hf h.hg]
 exact h.QiL j z
lemma Qjn (z z':Fin P.H):
  P.QW (P.QA J fr gr) (.inr (.inl z)) (.inr (.inl z'))=
   P.QW (P.QA J fr gr) (.inr (.inl z')) (.inr (.inl z)):=by
 rw[QfF P J fr gr h.hf h.hg,QfF P J fr gr h.hf h.hg]
 have d1:=Qah P fr gr h.hf h.hg h.fg (λ a=>a.2=z/\P.π a.1 a.2=z')
 have d2:=Qah P fr gr h.hf h.hg h.fg (λ a=>P.π a.1 a.2=z/\a.2=z')
 have c1: ∀F:Fin P.r->Finset (Fin 6×Fin P.H),∀u v:Fin P.H,
   ∑j:Fin P.r,#((F j).filter λ a=>P.π a.1 a.2=u/\a.2=v)=
   ∑j:Fin P.r,#((F j).filter λ a=>a.2=v/\P.π a.1 a.2=u):=
  λ F u v=>Finset.sum_congr rfl λ j _=>congrArg _ (Finset.filter_congr λ a _=>and_comm)
 have e1:=c1 fr z z'
 have e2:=c1 gr z' z
 omega
theorem QhB (a b:P.V):
  P.QW (P.QA J fr gr) a b=P.QW (P.QA J fr gr) b a:=by
 have hf:=h.hf
 have hg:=h.hg
 rcases a with x | z | i | j<;>rcases b with y | z' | i' | j'
 ·rw[Qf6 P J fr gr hf hg,Qf6 P J fr gr hf hg]
 ·exact QhO h x z'
 ·exact Qh1 h x i'
 ·rw[Qgc P J fr gr hf hg,Qfz P J fr gr hf hg]
 ·exact(QhO h y z).symm
 ·exact Qjn h z z'
 ·exact Qhv h z i'
 ·exact QhG h z j'
 ·exact(Qh1 h y i).symm
 ·exact(Qhv h z' i).symm
 ·exact(JN P J fr gr hf hg (.inl i) (.inl i')).trans (JN P J fr gr hf hg (.inl i') (.inl i)).symm
 ·exact(JN P J fr gr hf hg (.inl i) (.inr j')).trans (JN P J fr gr hf hg (.inr j') (.inl i)).symm
 ·rw[Qfz P J fr gr hf hg,Qgc P J fr gr hf hg]
 ·exact(QhG h z' j).symm
 ·exact(JN P J fr gr hf hg (.inr j) (.inl i')).trans (JN P J fr gr hf hg (.inl i') (.inr j)).symm
 ·exact(JN P J fr gr hf hg (.inr j) (.inr j')).trans (JN P J fr gr hf hg (.inr j') (.inr j)).symm
theorem QfV:P.Zi.Zb (P.QA J fr gr):=by
 intro a b _;have:=(Qa7 P (P.QA J fr gr) a b).trans ((QhB h a b).trans (Qa7 P (P.QA J fr gr) b a).symm)
 convert this using 5<;>first | rfl | (congr 1;ext (u:P.Tn);simp only[Finset.mem_filter,Finset.mem_univ,true_and];exact Iff.rfl)
end
end Qh3
end Qfy
section GS
variable {X : Type} [Fintype X] {D : X -> X -> Prop} (P : FP X D)
abbrev FP.Zj (hirr: ∀p:DA D,p.1.1≠p.1.2) (Dig:Finset (P.U×P.U))
  (hDig: ∀d∈Dig,P.ut d.1=P.us d.2/\P.ut d.2=P.us d.1):
  T4FLink.Build.JU P.Zi where
 S:=P.U
 ss:=P.us
 st:=P.ut
 name:=Sum.inl
 Qcz:=Sum.inl_injective
 Qd1:=λ _=>rfl
 Qd2:=λ _=>rfl
 Dg:=Dig
 dg:=hDig
 ne:=Qbk P
 Qbz:=by
  rintro(u | ⟨e,i⟩)
  ·exact QdL P u
  · rintro⟨⟨x,hx⟩,⟨y,hy⟩⟩
    have h1:e.1= .inl x:=hx
    have h2:e.2= .inl y:=hy
    have h0:P.Qi e.1 e.2=0:=by rw[h1,h2];exact Qas P x y
    have:=i.2
    omega
 Qa0:=by
  rintro(u | ⟨e,i⟩) x hx
  ·exact Qau P u x hx
  · have hpos:0<P.Qi e.1 e.2:=Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
    obtain⟨h1,h2⟩:=QfP P hpos
    rcases hx with hx | hx
    · have:e.1= .inl x:=hx
      rw[this] at h1
      obtain⟨n,hn⟩:=h1
      exact Qau P n x hn
    · have:e.2= .inl x:=hx
      rw[this] at h2
      obtain⟨n,hn⟩:=h2
      exact Qau P n x hn
end GS
section QfS
variable {X : Type} [Fintype X] {D : X -> X -> Prop} (P : FP X D)
lemma QaN (J:Finset (DA D)) (f:DA D->X) (z:Fin P.H):
  #(J.filter λ p=>P.g (f p)=z)=
   ∑x∈univ.filter (λ x=>P.g x=z),#(J.filter λ p=>f p=x):=by
 rw[Finset.card_eq_sum_card_fiberwise (f:=f) (t:=univ.filter λ x=>P.g x=z)]
 · apply Finset.sum_congr rfl
   intro x hx
   simp only[mem_filter,mem_univ,true_and] at hx
   congr 1
   ext p
   simp only[mem_filter]
   constructor
   ·rintro⟨⟨h1,_⟩,h3⟩;exact⟨h1,h3⟩
   ·rintro⟨h1,h3⟩;exact⟨⟨h1,by rw[h3,hx]⟩,h3⟩
 · intro p hp
   simp only[Finset.mem_coe,mem_filter] at hp
   simpa using hp.2
lemma Qbj {α:Type} (s:Finset α) (f:α->Fin P.H) (q:α->Prop) [DecidablePred q]:
  ∑z:Fin P.H,#(s.filter λ p=>f p=z/\q p)= #(s.filter q):=by
 rw[Finset.card_eq_sum_card_fiberwise (f:=f) (s:=s.filter q) (t:=univ) (λ _ _=>mem_univ _)]
 apply Finset.sum_congr rfl
 intro z _
 congr 1
 ext p
 simp only[mem_filter]
 tauto
lemma Qbi {α:Type} (s:Finset α) (c:α->Fin P.r):
  ∑i:Fin P.r,#(s.filter λ p=>c p=i)= #s:=by
 rw[Finset.card_eq_sum_card_fiberwise (f:=c) (s:=s) (t:=univ) (λ _ _=>mem_univ _)]
def QT:Prop:= ∀p p':DA D,p≠p'->P.col p=P.col p'->
 P.g p.1.2≠P.g p'.1.2/\P.g p.1.1≠P.g p'.1.1
lemma Qaj (hc:QT P) (J:Finset (DA D)) (z:Fin P.H) (i:Fin P.r):
  #(J.filter λ p=>P.g p.1.2=z/\P.col p=i)<=1:=by
 apply Finset.card_le_one.mpr
 intro p hp p' hp'
 simp only[mem_filter] at hp hp'
 by_contra hne
 exact(hc p p' hne (hp.2.2.trans hp'.2.2.symm)).1 (hp.2.1.trans hp'.2.1.symm)
lemma Qal (hc:QT P) (J:Finset (DA D)) (z:Fin P.H) (i:Fin P.r):
  #(J.filter λ p=>P.col p=i/\P.g p.1.1=z)<=1:=by
 apply Finset.card_le_one.mpr
 intro p hp p' hp'
 simp only[mem_filter] at hp hp'
 by_contra hne
 exact(hc p p' hne (hp.2.1.trans hp'.2.1.symm)).2 (hp.2.2.trans hp'.2.2.symm)
theorem QbH (hc:QT P)
  (hE: ∀z,Flow.net (λ p:Fin 6×Fin P.H=>p.2) (λ p=>P.π p.1 p.2) P.Qz z=0)
  (hexp: ∀S:Finset (Fin P.H),2*S.card<=Fintype.card (Fin P.H)->
   (S.card:ℤ)<=Flow.cut (λ p:Fin 6×Fin P.H=>p.2) (λ p=>P.π p.1 p.2) P.Qz S)
  (J:Finset (DA D))
  (hJ: ∀x,#(J.filter λ p=>p.1.1=x)= #(J.filter λ p=>p.1.2=x)):
  ∃fr gr:Fin P.r->Finset (Fin 6×Fin P.H),QaG P J fr gr:=by
 set b:Fin P.r->Fin P.H->ℤ:=λ i z=>
  (#(J.filter λ p=>P.g p.1.2=z/\P.col p=i):ℤ)-
   #(J.filter λ p=>P.col p=i/\P.g p.1.1=z) with hb
 have hb1: ∀i∈(univ:Finset (Fin P.r)),∀z, |b i z| <=1:=by
  intro i _ z;have h1:=Qaj P hc J z i;have h2:=Qal P hc J z i;simp only[hb];rw[abs_le];constructor<;>omega
 have hsum: ∀i∈(univ:Finset (Fin P.r)),∑z,b i z=0:=by
  intro i _;simp only[hb,Finset.sum_sub_distrib];have e1:=Qbj P J (λ p=>P.g p.1.2) (λ p=>P.col p=i);have e2:=Qbj P J (λ p=>P.g p.1.1) (λ p=>P.col p=i)
  have e3: ∀z,#(J.filter λ p=>P.col p=i/\P.g p.1.1=z)=
    #(J.filter λ p=>P.g p.1.1=z/\P.col p=i):=λ z=>
   congrArg _ (Finset.filter_congr λ p _=>and_comm)
  have h: ∑z:Fin P.H,#(J.filter λ p=>P.g p.1.2=z/\P.col p=i)=
    ∑z:Fin P.H,#(J.filter λ p=>P.col p=i/\P.g p.1.1=z):=by
   rw[e1,Finset.sum_congr rfl (λ z _=>e3 z),e2]
  rw[sub_eq_zero,<-Nat.cast_sum,<-Nat.cast_sum,h]
 have hbal: ∀z,∑i∈(univ:Finset (Fin P.r)),b i z=0:=by
  intro z;simp only[hb,Finset.sum_sub_distrib]
  have h1: ∑i:Fin P.r,#(J.filter λ p=>P.g p.1.2=z/\P.col p=i)=
    #(J.filter λ p=>P.g p.1.2=z):=by
   rw[<-Qbi P (J.filter λ p=>P.g p.1.2=z) P.col]
   exact Finset.sum_congr rfl λ i _=>by rw[Finset.filter_filter]
  have h2: ∑i:Fin P.r,#(J.filter λ p=>P.col p=i/\P.g p.1.1=z)=
    #(J.filter λ p=>P.g p.1.1=z):=by
   rw[<-Qbi P (J.filter λ p=>P.g p.1.1=z) P.col]
   exact Finset.sum_congr rfl λ i _=>by
    rw[Finset.filter_filter];exact congrArg _ (Finset.filter_congr λ p _=>and_comm)
  have h3: #(J.filter λ p=>P.g p.1.2=z)= #(J.filter λ p=>P.g p.1.1=z):=by
   rw[QaN P J (λ p=>p.1.2) z,QaN P J (λ p=>p.1.1) z];exact(Finset.sum_congr rfl λ x _=>hJ x).symm
  rw[sub_eq_zero,<-Nat.cast_sum,<-Nat.cast_sum,h1,h2,h3]
 obtain⟨fr,gr,hf,hnf,hg,hng,hfg⟩:=Flow.route_expander
  (λ p:Fin 6×Fin P.H=>p.2) (λ p=>P.π p.1 p.2) P.Qz hE hexp
  (univ:Finset (Fin P.r)) (univ:Finset (Fin P.r)) le_rfl b hb1 hsum hbal
 refine⟨fr,gr,⟨hf,hg,hJ, ?_, ?_, ?_⟩⟩
 · intro i z
   have:=hnf i (mem_univ i) z
   rw[Flow.net_eq_card] at this
   simpa[hb] using this
 · intro j z
   have:=hng j z
   rw[Flow.net_eq_card] at this
   simpa using(by omega:_)
 · intro a ha
   simpa using hfg a ha
end QfS
section Main
variable {X : Type} [Fintype X] {D : X -> X -> Prop} (P : FP X D)
lemma Qf1 (Sel:Finset P.QZ) (n:P.Tn):P.Zi.Z2 Sel n↔n.1.1∈Sel:=by
 constructor
 · rintro⟨τ,hτ,j,hj⟩
   have h:=(Wc P τ j n).mp hj
   have h':τ=n.1.1:=congrArg Prod.fst h
   rw[<-h'];exact hτ
 · intro hn
   exact⟨n.1.1,hn,n.1.2,(Wc P _ _ n).mpr rfl⟩
lemma Qdp (J:Finset (DA D)) (fr gr:Fin P.r->Finset (Fin 6×Fin P.H)) (p:DA D):
  (∃τ∈P.QA J fr gr,∃j,P.Zi.Qo τ j= .inl p)↔p∈J:=by
 constructor
 · rintro⟨τ,hτ,j,hj⟩
   obtain⟨rfl,rfl⟩:=Qgs P τ j p hj
   simpa[FP.QA] using hτ
 · intro hp
   exact⟨.inl (p,0),by simpa[FP.QA] using hp,0,Qb9 P p⟩
theorem QdA (hirr: ∀p:DA D,p.1.1≠p.1.2) (hc:QT P)
  (hE: ∀z,Flow.net (λ p:Fin 6×Fin P.H=>p.2) (λ p=>P.π p.1 p.2) P.Qz z=0)
  (hexp: ∀S:Finset (Fin P.H),2*S.card<=Fintype.card (Fin P.H)->
   (S.card:ℤ)<=Flow.cut (λ p:Fin 6×Fin P.H=>p.2) (λ p=>P.π p.1 p.2) P.Qz S)
  (Dig:Finset (P.U×P.U)) (hDig: ∀d∈Dig,P.ut d.1=P.us d.2/\P.ut d.2=P.us d.1)
  (μ:ℕ) (W7:1<=μ)
  (hmult: ∀s:(P.Zj hirr Dig hDig).S,
   (if ∃u,(P.Zj hirr Dig hDig).name u=s then 1 else 0)+
    #((P.Zj hirr Dig hDig).Dg.filter λ d=>d.1=s\/d.2=s)<=μ)
  (hPM: ∀(J:Finset (DA D)) (fr gr:Fin P.r->Finset (Fin 6×Fin P.H)),QaG P J fr gr->
   ∃Mt⊆(P.Zj hirr Dig hDig).Dg,∀s:(P.Zj hirr Dig hDig).S,
    #(Mt.filter λ d=>d.1=s\/d.2=s)=
     if ∃u,(P.Zj hirr Dig hDig).name u=s/\P.Zi.Z2 (P.QA J fr gr) u then 0 else 1)
  (m:ℕ) (β C:ℝ)
  (ZR: ∀x:X⊕(Fin P.H⊕ZO P.r),
   (#{a:DA D⊕P.U | (P.Zj hirr Dig hDig).build.src a=x}+
    #{a:DA D⊕P.U | (P.Zj hirr Dig hDig).build.tgt a=x}:ℝ)<=
    C*(m:ℝ)^(1-β/4))
  (hW:(Fintype.card (Fin P.H⊕ZO P.r):ℝ)<=C*(m:ℝ)^(1-β/4)):
  (QY.QJ (P.Zj hirr Dig hDig).build).Qn μ m β C:=by
 refine T4FLink.Build.Qb1 (Qbn P hirr) (P.Zj hirr Dig hDig) μ W7 (by convert hmult) ?_ m β C
  (λ x=>by convert ZR x) hW
 intro J hJ
 obtain⟨fr,gr,hR⟩:=QbH P hc hE hexp J hJ
 exact⟨P.QA J fr gr,Qdp P J fr gr,by convert hPM J fr gr hR⟩
end Main
end Qjl
end
end Qa.Qd.T4F
end
section
namespace Qa.Qd.Expand
open Finset
section Count
variable {V : Type} [Fintype V] [DecidableEq V]
end Count
section Analysis
end Analysis
section Main
variable {V : Type} [Fintype V] [DecidableEq V]
theorem exists_skeleton6:
  ∃π:Fin 6->Equiv.Perm V,
   (∀z,Flow.net (λ p:Fin 6×V=>p.2) (λ p=>π p.1 p.2)
     (univ.filter λ p:Fin 6×V=>p.2≠π p.1 p.2) z=0)/\
   ∀S:Finset V,2*S.card<=Fintype.card V->
    (S.card:ℤ)<=Flow.cut (λ p:Fin 6×V=>p.2) (λ p=>π p.1 p.2)
     (univ.filter λ p:Fin 6×V=>p.2≠π p.1 p.2) S:=by exact OMA.R_wp_overfull_conjecture_R3_H1_R1_H2_R1_H2_R1.P_skel6 (V:=V)
end Main
end Qa.Qd.Expand
end
section
namespace Qa.Qd.T4FDeg
open Finset Qa.Qd.T8 Qa.Qd.T4F
open scoped Classical
noncomputable section
section Qip
variable {X : Type} [Fintype X]
theorem QbX (w:X->ℕ) (wmax H:ℕ) (hw: ∀x,w x<=wmax) (hH:1<=H):
  ∃g:X->Fin H,∀z:Fin H,
   H* ∑x∈univ.filter (λ x=>g x=z),w x<= ∑x,w x+H*wmax:=by
 have key: ∀s:Finset X,∃g:X->Fin H,∀z:Fin H,
   H* ∑x∈s.filter (λ x=>g x=z),w x<= ∑x∈s,w x+H*wmax:=by
  intro s
  induction s using Finset.induction_on with
  | empty=>exact⟨λ _=>⟨0,hH⟩,λ z=>by simp⟩
  | insert a s ha ih=>
   obtain⟨g,hg⟩:=ih;haveI:Nonempty (Fin H):=⟨⟨0,hH⟩⟩
   obtain⟨z0,-,hz0⟩:=Finset.exists_min_image (univ:Finset (Fin H))
    (λ z=> ∑x∈s.filter (λ x=>g x=z),w x) ⟨⟨0,hH⟩,mem_univ _⟩
   have hmin:H* ∑x∈s.filter (λ x=>g x=z0),w x<= ∑x∈s,w x:=by
    have h1: ∑z:Fin H,∑x∈s.filter (λ x=>g x=z0),w x<=
      ∑z:Fin H,∑x∈s.filter (λ x=>g x=z),w x:=
     Finset.sum_le_sum λ z _=>hz0 z (mem_univ z)
    rw[Finset.sum_fiberwise s g w] at h1;simpa using h1
   refine⟨Function.update g a z0,λ z=> ?_⟩
   have hs: ∀y,y∈s->Function.update g a z0 y=g y:=λ y hy=>
    Function.update_of_ne (λ h=>ha (by rw[<-h];exact hy)) _ _
   have hfil: ∀z',s.filter (λ x=>Function.update g a z0 x=z')=
     s.filter (λ x=>g x=z'):=
    λ z'=>Finset.filter_congr λ y hy=>by rw[hs y hy]
   rw[Finset.filter_insert,Finset.sum_insert ha];by_cases hz:z=z0
   · subst hz
     rw[if_pos (by simp),Finset.sum_insert (by simp[ha]),hfil]
     have:=hw a
     have h2:H*w a<=w a+H*wmax:=by
      have:(H-1)*w a<=H*wmax:=by
       calc(H-1)*w a<=H*w a:=Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        _<=H*wmax:=Nat.mul_le_mul_left _ this
      have e:H*w a=w a+(H-1)*w a:=by
       calc H*w a=(1+(H-1))*w a:=by congr 1;omega
        _=_:=by ring
      omega
     calc H*(w a+ ∑x∈s.filter (λ x=>g x=z),w x)
       =H*w a+H* ∑x∈s.filter (λ x=>g x=z),w x:=by ring
      _<=(w a+H*wmax)+ ∑x∈s,w x:=by omega
      _=w a+ ∑x∈s,w x+H*wmax:=by ring
   · rw[if_neg (by simpa using Ne.symm hz),hfil]
     have:=hg z
     omega
 simpa using key univ
variable {D : X -> X -> Prop}
theorem exists_setup (H r wmax:ℕ) (hH:1<=H)
  (hwmax: ∀x,#{p:DA D | p.1.1=x}<=wmax)
  (hbal: ∀x,#{p:DA D | p.1.1=x}= #{p:DA D | p.1.2=x})
  (hr:Fintype.card (DA D)/H+wmax<=r):
  ∃P:FP X D,P.H=H/\P.r=r/\QT P/\
   (∀z,Flow.net (λ p:Fin 6×Fin P.H=>p.2) (λ p=>P.π p.1 p.2) P.Qz z=0)/\
   (∀S:Finset (Fin P.H),2*S.card<=Fintype.card (Fin P.H)->
    (S.card:ℤ)<=Flow.cut (λ p:Fin 6×Fin P.H=>p.2) (λ p=>P.π p.1 p.2) P.Qz S)/\
   (∀z,#{p:DA D | P.g p.1.1=z}<=r/\
    #{p:DA D | P.g p.1.2=z}<=r):=by
 obtain⟨g,hg⟩:=QbX (λ x=> #{p:DA D | p.1.1=x}) wmax H hwmax hH
 have hfib: ∀f:DA D->X,∀z:Fin H,
   #{p:DA D | g (f p)=z}=
    ∑x∈univ.filter (λ x=>g x=z),#{p:DA D | f p=x}:=by
  intro f z
  rw[Finset.card_eq_sum_card_fiberwise (f:=f) (t:=univ.filter λ x=>g x=z)]
  · apply Finset.sum_congr rfl
    intro x hx
    simp only[mem_filter,mem_univ,true_and] at hx
    congr 1
    ext p
    simp only[mem_filter,mem_univ,true_and]
    constructor
    ·rintro⟨_,h3⟩;exact h3
    ·intro h3;exact⟨by rw[h3,hx],h3⟩
  · intro p hp
    simp only[Finset.mem_coe,mem_filter,mem_univ,true_and] at hp⊢
    exact hp
 have htot: ∑x,#{p:DA D | p.1.1=x}=Fintype.card (DA D):=by
  rw[<-Finset.card_univ,Finset.card_eq_sum_card_fiberwise (f:=λ p:DA D=>p.1.1)
   (s:=univ) (t:=univ) (λ _ _=>mem_univ _)]
 have hout: ∀z,#{p:DA D | g p.1.1=z}<=r:=by
  intro z;rw[hfib (λ p=>p.1.1) z];have:=hg z;rw[htot] at this
  have h2: ∑x∈univ.filter (λ x=>g x=z),#{p:DA D | p.1.1=x}<=
    Fintype.card (DA D)/H+wmax:=by
   have h3:=(Nat.le_div_iff_mul_le (by omega:0<H)).mpr (by linarith[this]:
    (∑x∈univ.filter (λ x=>g x=z),#{p:DA D | p.1.1=x})*H<=
     Fintype.card (DA D)+H*wmax)
   rwa[Nat.add_mul_div_left _ _ (by omega:0<H)] at h3
  exact h2.trans hr
 have hin: ∀z,#{p:DA D | g p.1.2=z}<=r:=by
  intro z;rw[hfib (λ p=>p.1.2) z];rw[<-Finset.sum_congr rfl (λ x _=>hbal x)];rw[<-hfib (λ p=>p.1.1) z];exact hout z
 obtain⟨col,hcol⟩:=QaJ (λ p:DA D=>g p.1.2) (λ p=>g p.1.1) r (λ z=>by convert hin z) (λ z=>by convert hout z)
 obtain⟨π,hE,hexp⟩:=Expand.exists_skeleton6 (V:=Fin H)
 exact⟨⟨H,r,g,col,π⟩,rfl,rfl,λ p p' h1 h2=>hcol p p' h1 h2,hE,hexp,
  λ z=>⟨hout z,hin z⟩⟩
end Qip
end
end Qa.Qd.T4FDeg
end
section
namespace Qa.Qd.T4FGlue
open Finset Qa.Qd.HallGadget
open scoped Classical
noncomputable section
section Qfv
variable {S : Type}
lemma W9 (LA LB Del:Finset S) (h: #LA= #LB) (hD: #(LA∩Del)= #(LB∩Del)):
  #(LA\Del)= #(LB\Del):=by
 have h1:=card_sdiff_add_card_inter LA Del
 have h2:=card_sdiff_add_card_inter LB Del
 omega
section Emb
variable (L : Finset S) (term : S -> Prop) {M : ℕ}
 (h1: #(L.filter term)=M) (h2: #(L.filter λ s=> ¬term s)=M)
variable {L term h1 h2}
end Emb
end Qfv
section Qa5
variable {S V : Type} [Fintype S] [Fintype V] (ss st : S -> V)
def lk (a b:V):Finset S:=univ.filter λ s=>ss s=a/\st s=b
variable (o : V -> ℕ)
def WK (E:V->V->Finset (S×S)):Finset (S×S):=
 (univ.filter λ ab:V×V=>o ab.1<o ab.2).biUnion λ ab=>E ab.1 ab.2
variable {ss st o}
lemma ZT (F:V->V->Finset (S×S))
  (hF: ∀a b,o a<o b->F a b⊆lk ss st a b×ˢ lk ss st b a) (s:S):
  (o (ss s)<o (st s)->((WK o F).filter λ d=>d.1=s\/d.2=s)=
   (F (ss s) (st s)).filter λ d=>d.1=s)/\
  (o (st s)<o (ss s)->((WK o F).filter λ d=>d.1=s\/d.2=s)=
   (F (st s) (ss s)).filter λ d=>d.2=s):=by
 have key: ∀a b,o a<o b-> ∀d∈F a b,ss d.1=a/\st d.1=b/\ss d.2=b/\st d.2=a:=by
  intro a b h d hd;have:=mem_product.mp (hF a b h hd);simp only[lk,mem_filter,mem_univ,true_and] at this;exact⟨this.1.1,this.1.2,this.2.1,this.2.2⟩
 constructor
 · intro hlt
   ext d
   simp only[WK,mem_filter,mem_biUnion,mem_univ,true_and,Prod.exists]
   constructor
   · rintro⟨⟨a,b,hab,hd⟩,h | h⟩
     · obtain⟨h1,h2,-,-⟩:=key a b hab d hd
       subst h;subst h1;subst h2;exact⟨hd,rfl⟩
     · obtain⟨-,-,h3,h4⟩:=key a b hab d hd
       subst h;rw[h3,h4] at hlt;omega
   ·rintro⟨hd,h⟩;exact⟨⟨_,_,hlt,hd⟩,Or.inl h⟩
 · intro hlt
   ext d
   simp only[WK,mem_filter,mem_biUnion,mem_univ,true_and,Prod.exists]
   constructor
   · rintro⟨⟨a,b,hab,hd⟩,h | h⟩
     · obtain⟨h1,h2,-,-⟩:=key a b hab d hd
       subst h;rw[h1,h2] at hlt;omega
     · obtain⟨-,-,h3,h4⟩:=key a b hab d hd
       subst h;subst h3;subst h4;exact⟨hd,rfl⟩
   ·rintro⟨hd,h⟩;exact⟨⟨_,_,hlt,hd⟩,Or.inr h⟩
variable (term : S -> Prop) (E : V -> V -> Finset (S × S))
end Qa5
end
end Qa.Qd.T4FGlue
end
section
namespace Qa.Qd.T4FOrac
open Finset Qa.Qd.T8 Qa.Qd.T4F
 Qa.Qd.T4FGlue Qa.Qd.HallGadget
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {D : X -> X -> Prop} (P : FP X D)
section Qhj
abbrev Qgd:Finset P.QZ:=P.QA univ (λ _=>P.Qz) (λ _=>P.Qz)
lemma Qf8 (τ:P.QZ):τ∈Qgd P:=by
 rcases τ with⟨p,κ⟩ | ⟨a,l | l⟩<;>simp only[FP.QA,mem_filter,mem_univ,true_and]<;>
  first | trivial | exact a.2
lemma Zq (a b:P.V):P.Qf a b=P.QW (Qgd P) a b:=by
 rw[<-Qa7];unfold FP.Qf;congr 1;ext n;simp only[mem_filter,mem_univ,true_and];have:P.Zi.Z2 (Qgd P) n:=(Qf1 P _ n).mpr (Qf8 P _);exact⟨λ h=>⟨this,h⟩,λ h=>h.2⟩
variable {P}
lemma Qeb (x y:X):P.Qf (.inl x) (.inl y)=0:=by
 rw[Zq];exact Qf6 P _ _ _ (λ _=>subset_rfl) (λ _=>subset_rfl) x y
lemma Qa1 (x:X) (j:Fin P.r):P.Qf (.inl x) (.inr (.inr (.inr j)))=0:=by
 rw[Zq];exact Qgc P _ _ _ (λ _=>subset_rfl) (λ _=>subset_rfl) x j
lemma QaV (x:X) (j:Fin P.r):P.Qf (.inr (.inr (.inr j))) (.inl x)=0:=by
 rw[Zq];exact Qfz P _ _ _ (λ _=>subset_rfl) (λ _=>subset_rfl) x j
lemma Z8 (l l':ZO P.r):P.Qf (.inr (.inr l)) (.inr (.inr l'))=0:=by
 rw[Zq];exact JN P _ _ _ (λ _=>subset_rfl) (λ _=>subset_rfl) l l'
lemma Qft (x:X) (z:Fin P.H):P.Qf (.inl x) (.inr (.inl z))=
  #{p:DA D | p.1.2=x/\P.g p.1.2=z}:=by
 rw[Zq];exact Qhx P _ _ _ (λ _=>subset_rfl) (λ _=>subset_rfl) x z
lemma QfB (x:X) (z:Fin P.H):P.Qf (.inr (.inl z)) (.inl x)=
  #{p:DA D | P.g p.1.1=z/\p.1.1=x}:=by
 rw[Zq];exact QhV P _ _ _ (λ _=>subset_rfl) (λ _=>subset_rfl) x z
lemma QeD (x:X) (i:Fin P.r):P.Qf (.inl x) (.inr (.inr (.inl i)))=
  #{p:DA D | p.1.2=x/\P.col p=i}+
   #{p:DA D | p.1.1=x/\P.col p=i}:=by
 rw[Zq];exact Qir P _ _ _ (λ _=>subset_rfl) (λ _=>subset_rfl) x i
lemma Qji (x:X) (i:Fin P.r):P.Qf (.inr (.inr (.inl i))) (.inl x)=
  #{p:DA D | P.col p=i/\p.1.1=x}+
   #{p:DA D | P.col p=i/\p.1.2=x}:=by
 rw[Zq];exact Qh0 P _ _ _ (λ _=>subset_rfl) (λ _=>subset_rfl) x i
lemma Qjd (z:Fin P.H) (i:Fin P.r):P.Qf (.inr (.inl z)) (.inr (.inr (.inl i)))=
  #{p:DA D | P.g p.1.2=z/\P.col p=i}+
   #(P.Qz.filter λ a=>P.π a.1 a.2=z):=by
 rw[Zq];exact QhW P _ _ _ (λ _=>subset_rfl) (λ _=>subset_rfl) z i
lemma Qje (z:Fin P.H) (i:Fin P.r):P.Qf (.inr (.inr (.inl i))) (.inr (.inl z))=
  #{p:DA D | P.col p=i/\P.g p.1.1=z}+
   #(P.Qz.filter λ a=>a.2=z):=by
 rw[Zq];exact Qh2 P _ _ _ (λ _=>subset_rfl) (λ _=>subset_rfl) z i
lemma Qjk (z:Fin P.H) (j:Fin P.r):P.Qf (.inr (.inl z)) (.inr (.inr (.inr j)))=
  #(P.Qz.filter λ a=>a.2=z):=by
 rw[Zq];exact QhA P _ _ _ (λ _=>subset_rfl) (λ _=>subset_rfl) z j
lemma Qjr (z:Fin P.H) (j:Fin P.r):P.Qf (.inr (.inr (.inr j))) (.inr (.inl z))=
  #(P.Qz.filter λ a=>P.π a.1 a.2=z):=by
 rw[Zq];exact Qht P _ _ _ (λ _=>subset_rfl) (λ _=>subset_rfl) z j
lemma QfI (z z':Fin P.H):P.Qf (.inr (.inl z)) (.inr (.inl z'))=
  P.r* #(P.Qz.filter λ a=>a.2=z/\P.π a.1 a.2=z')+
   P.r* #(P.Qz.filter λ a=>a.2=z'/\P.π a.1 a.2=z):=by
 rw[Zq,QfF P _ _ _ (λ _=>subset_rfl) (λ _=>subset_rfl) z z']
 simp only[sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
 rw[show (P.Qz.filter λ a=>P.π a.1 a.2=z/\a.2=z')=
  P.Qz.filter (λ a=>a.2=z'/\P.π a.1 a.2=z) from filter_congr λ a _=>and_comm]
lemma Qbs (z:Fin P.H): #(P.Qz.filter λ a=>a.2=z)<=6:=by
 have:=card_le_card_of_injOn (s:=P.Qz.filter λ a=>a.2=z) (t:=(univ:Finset (Fin 6)))
  Prod.fst (λ _ _=>mem_coe.mpr (mem_univ _)) (λ a ha a' ha' he=>by
   have h1:=(mem_filter.mp ha).2;have h2:=(mem_filter.mp ha').2;exact Prod.ext he (h1.trans h2.symm))
 simpa using this
lemma Qct (z:Fin P.H): #(P.Qz.filter λ a=>P.π a.1 a.2=z)<=6:=by
 have:=card_le_card_of_injOn (s:=P.Qz.filter λ a=>P.π a.1 a.2=z) (t:=(univ:Finset (Fin 6)))
  Prod.fst (λ _ _=>mem_coe.mpr (mem_univ _)) (λ a ha a' ha' he=>by
   have h1:=(mem_filter.mp ha).2;have h2:=(mem_filter.mp ha').2;have he':a.1=a'.1:=he;refine Prod.ext he ?_;rw[he'] at h1;exact(P.π a'.1).injective (h1.trans h2.symm))
 simpa using this
lemma head_le (hc:QT P) (x:X) (i:Fin P.r):
  #{p:DA D | p.1.2=x/\P.col p=i}<=1:=by
 apply card_le_one.mpr
 intro p hp p' hp'
 simp only[mem_filter,mem_univ,true_and] at hp hp'
 by_contra hne
 exact(hc p p' hne (hp.2.trans hp'.2.symm)).1 (by rw[hp.1,hp'.1])
lemma Qg5 (hc:QT P) (x:X) (i:Fin P.r):
  #{p:DA D | p.1.1=x/\P.col p=i}<=1:=by
 apply card_le_one.mpr
 intro p hp p' hp'
 simp only[mem_filter,mem_univ,true_and] at hp hp'
 by_contra hne
 exact(hc p p' hne (hp.2.trans hp'.2.symm)).2 (by rw[hp.1,hp'.1])
lemma W2 (hbal: ∀x,#{p:DA D | p.1.1=x}= #{p:DA D | p.1.2=x})
  (x:X) (z:Fin P.H):P.Qf (.inl x) (.inr (.inl z))=P.Qf (.inr (.inl z)) (.inl x):=by
 rw[Qft,QfB]
 by_cases hz:P.g x=z
 · have e1:(univ.filter λ p:DA D=>p.1.2=x/\P.g p.1.2=z)=univ.filter λ p=>p.1.2=x:=
    filter_congr λ p _=>⟨λ h=>h.1,λ h1=>⟨h1,by rw[h1];exact hz⟩⟩
   have e2:(univ.filter λ p:DA D=>P.g p.1.1=z/\p.1.1=x)=univ.filter λ p=>p.1.1=x:=
    filter_congr λ p _=>⟨λ h=>h.2,λ h1=>⟨by rw[h1];exact hz,h1⟩⟩
   rw[e1,e2,hbal x]
 · have e1:(univ.filter λ p:DA D=>p.1.2=x/\P.g p.1.2=z)=∅:=
    filter_eq_empty_iff.mpr λ p _ hp=>hz (by rw[<-hp.1];exact hp.2)
   have e2:(univ.filter λ p:DA D=>P.g p.1.1=z/\p.1.1=x)=∅:=
    filter_eq_empty_iff.mpr λ p _ hp=>hz (by rw[<-hp.2];exact hp.1)
   rw[e1,e2]
lemma Qaz (z z':Fin P.H):P.Qf (.inr (.inl z)) (.inr (.inl z'))=P.Qf (.inr (.inl z')) (.inr (.inl z)):=by
 rw[QfI,QfI,add_comm]
lemma Wp (x:X) (i:Fin P.r):P.Qf (.inl x) (.inr (.inr (.inl i)))=P.Qf (.inr (.inr (.inl i))) (.inl x):=by
 rw[QeD,Qji,add_comm];congr 1<;>exact congrArg _ (filter_congr λ p _=>and_comm)
lemma Jk (hc:QT P) (x:X) (i:Fin P.r):P.Qf (.inl x) (.inr (.inr (.inl i)))<=2:=by
 rw[QeD];have:=head_le hc x i;have:=Qg5 hc x i;omega
lemma W1 (hc:QT P) (z:Fin P.H) (i:Fin P.r):P.Qf (.inr (.inl z)) (.inr (.inr (.inl i)))<=7:=by
 rw[Qjd];have:=Qaj P hc univ z i;have:=Qct (P:=P) z;omega
lemma WV (hc:QT P) (z:Fin P.H) (i:Fin P.r):P.Qf (.inr (.inr (.inl i))) (.inr (.inl z))<=7:=by
 rw[Qje];have:=Qal P hc univ z i;have:=Qbs (P:=P) z;omega
lemma WU (z:Fin P.H) (j:Fin P.r):P.Qf (.inr (.inl z)) (.inr (.inr (.inr j)))<=6:=by
 rw[Qjk];exact Qbs z
lemma WZ (z:Fin P.H) (j:Fin P.r):P.Qf (.inr (.inr (.inr j))) (.inr (.inl z))<=6:=by
 rw[Qjr];exact Qct z
end Qhj
section Links
variable {P}
def term (s:P.U):Prop:= ∃u:P.Tn,Sum.inl u=s
abbrev L (a b:P.V):Finset P.U:=lk P.us P.ut a b
lemma Wr (a b:P.V): #((L a b).filter term)=P.Qf a b:=by
 unfold FP.Qf
 have:(L a b).filter term=(univ.filter λ n:P.Tn=>P.Wq n=a/\P.Wi n=b).map
   ⟨Sum.inl,Sum.inl_injective⟩:=by
  ext s
  simp only[mem_filter,mem_map,mem_univ,true_and,lk,term,Function.Embedding.coeFn_mk]
  constructor
  ·rintro⟨⟨h1,h2⟩,n,rfl⟩;exact⟨n,⟨h1,h2⟩,rfl⟩
  ·rintro⟨n,⟨h1,h2⟩,rfl⟩;exact⟨⟨h1,h2⟩,n,rfl⟩
 rw[this,card_map]
lemma QgJ (a b:P.V): #{e:P.Ex | e.1=(a,b)}=P.Qi a b:=by
 have:(univ.filter λ e:P.Ex=>e.1=(a,b))=
   (univ:Finset (Fin (P.Qi a b))).image λ i=>(⟨(a,b),i⟩:P.Ex):=by
  ext ⟨ab,i⟩
  simp only[mem_filter,mem_univ,true_and,mem_image]
  constructor
  ·rintro rfl;exact⟨i,rfl⟩
  ·rintro⟨j,hj⟩;exact(Sigma.mk.inj_iff.mp hj).1.symm
 rw[this,card_image_of_injective _ (λ i j h=>by simpa using h),card_univ,Fintype.card_fin]
lemma WF (a b:P.V): #((L a b).filter λ s=> ¬term s)=P.Qi a b:=by
 rw[<-QgJ]
 suffices h:(L a b).filter (λ s=> ¬term s)=(univ.filter λ e:P.Ex=>e.1=(a,b)).map
   ⟨Sum.inr,Sum.inr_injective⟩ by rw[h,card_map]
 ext s;simp only[mem_filter,mem_map,mem_univ,true_and,lk,term,Function.Embedding.coeFn_mk];constructor
 · rintro⟨⟨h1,h2⟩,hn⟩
   rcases s with n | e
   ·exact absurd ⟨n,rfl⟩ hn
   ·exact⟨e,Prod.ext h1 h2,rfl⟩
 · rintro⟨e,he,rfl⟩
   refine⟨⟨?_, ?_⟩, ?_⟩
   ·show e.1.1=a;rw[he]
   ·show e.1.2=b;rw[he]
   ·rintro⟨n,hn⟩;cases hn
lemma Z6 (a b:P.V): #(L a b)=P.Qf a b+P.Qi a b:=by
 rw[<-Wr,<-WF,card_filter_add_card_filter_not]
def Q0 (a b:P.V):Prop:=
 12<=P.Qf a b/\P.Qi a b=P.Qf a b/\P.Qf b a=P.Qf a b/\P.Qi b a=P.Qf a b
lemma Qa8 (hc:QT P)
  (hbal: ∀x,#{p:DA D | p.1.1=x}= #{p:DA D | p.1.2=x})
  (a b:P.V) (hab:a≠b) (hh: ¬Q0 a b):
  P.Qf a b+P.Qi a b=P.Qf b a+P.Qi b a/\P.Qf a b+P.Qi a b<=23:=by
 have symm_case: ∀t t' x x':ℕ,t'=t->x=(if 12<=t then t else 0)->x'=(if 12<=t' then t' else 0)->
   ¬(12<=t/\x=t/\t'=t/\x'=t)->t+x=t'+x'/\t+x<=23:=by
  intro t t' x x' h1 h2 h3 h4
  subst h1 h2 h3
  split_ifs at h4⊢with h<;>simp_all<;>omega
 rcases a with x | z | i | j<;>rcases b with y | z' | i' | j'
 ·simp[Qeb,Qas]
 ·exact symm_case _ _ _ _ (W2 hbal x z').symm (by simp[FP.Qi]) (by simp[FP.Qi]) hh
 · have h1:=Wp (P:=P) x i'
   have h2:=Jk hc x i'
   simp only[FP.Qi,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq,if_false,↓reduceIte];omega
 ·simp[Qa1,QaV,FP.Qi]
 ·exact symm_case _ _ _ _ (W2 hbal y z) (by simp[FP.Qi]) (by simp[FP.Qi]) hh
 · have hne:z≠z':=λ h=>hab (by rw[h])
   exact symm_case _ _ _ _ (Qaz z z').symm (by simp[FP.Qi,hne]) (by simp[FP.Qi,Ne.symm hne]) hh
 · have h1:=W1 hc z i'
   have h2:=WV hc z i'
   simp only[FP.Qi,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq,if_false,↓reduceIte];omega
 · have h1:=WU z j'
   have h2:=WZ z j'
   simp only[FP.Qi,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq,if_false,↓reduceIte];omega
 · have h1:=Wp (P:=P) y i
   have h2:=Jk hc y i
   simp only[FP.Qi,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq,if_false,↓reduceIte];omega
 · have h1:=W1 hc z' i
   have h2:=WV hc z' i
   simp only[FP.Qi,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq,if_false,↓reduceIte];omega
 ·simp[Z8,FP.Qi]
 ·simp[Z8,FP.Qi]
 ·simp[Qa1,QaV,FP.Qi]
 · have h1:=WU z' j
   have h2:=WZ z' j
   simp only[FP.Qi,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq,if_false,↓reduceIte];omega
 ·simp[Z8,FP.Qi]
 ·simp[Z8,FP.Qi]
end Links
section Oracle
variable {P}
def ord (v:P.V):ℕ:=(Fintype.equivFin P.V v).val
lemma ord_inj:Function.Injective (ord (P:=P)):=
 λ _ _ h=>(Fintype.equivFin _).injective (Fin.ext h)
end Oracle
end
end Qa.Qd.T4FOrac
end
section
namespace Qa.Qd.T4FCount
open Finset Qa.Qd.T8 Qa.Qd.T4F
 Qa.Qd.T4FGlue Qa.Qd.T4FOrac
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {D : X -> X -> Prop} {P : FP X D}
def sz (a b:P.V):ℕ:=P.Qf a b+P.Qi a b
def ZZ (v:P.V):ℕ:= #{s:P.U | P.us s=v}+ #{s:P.U | P.ut s=v}
def QV (x:X):ℕ:= #{p:DA D | p.1.1=x}
def Wo (x:X):ℕ:= #{p:DA D | p.1.2=x}
lemma Qjx {α β:Type} [Fintype β] (s:Finset α) (f:α->β) (q:α->Prop) [DecidablePred q]:
  ∑b:β,#(s.filter λ a=>f a=b/\q a)= #(s.filter q):=by
 rw[card_eq_sum_card_fiberwise (f:=f) (s:=s.filter q) (t:=univ) (λ _ _=>mem_univ _)]
 refine sum_congr rfl λ b _=> ?_
 congr 1;ext a;simp only[mem_filter];tauto
lemma Qhb (v:P.V): #{s:P.U | P.us s=v}= ∑b,sz v b:=by
 rw[card_eq_sum_card_fiberwise (f:=P.ut) (s:=univ.filter λ s:P.U=>P.us s=v) (t:=univ)
  (λ _ _=>mem_univ _)]
 refine sum_congr rfl λ b _=> ?_;rw[sz,<-Z6];congr 1;ext s;simp[lk]
lemma QgI (v:P.V): #{s:P.U | P.ut s=v}= ∑a,sz a v:=by
 rw[card_eq_sum_card_fiberwise (f:=P.us) (s:=univ.filter λ s:P.U=>P.ut s=v) (t:=univ)
  (λ _ _=>mem_univ _)]
 refine sum_congr rfl λ a _=> ?_;rw[sz,<-Z6];congr 1;ext s;simp[lk];tauto
lemma Qar (v:P.V):ZZ v= ∑b,(sz v b+sz b v):=by
 rw[ZZ,Qhb,QgI,sum_add_distrib]
lemma Qij (x:X) (z:Fin P.H):P.Qi (.inl x) (.inr (.inl z))<=P.Qf (.inl x) (.inr (.inl z)):=by
 simp only[FP.Qi];split_ifs<;>omega
lemma QhT (x:X) (z:Fin P.H):P.Qi (.inr (.inl z)) (.inl x)<=P.Qf (.inr (.inl z)) (.inl x):=by
 simp only[FP.Qi];split_ifs<;>omega
lemma Qhr (z z':Fin P.H):P.Qi (.inr (.inl z)) (.inr (.inl z'))<=P.Qf (.inr (.inl z)) (.inr (.inl z')):=by
 simp only[FP.Qi];split_ifs<;>omega
lemma QbC (x:X) (l:ZO P.r):P.Qi (.inl x) (.inr (.inr l))=0:=by
 simp[FP.Qi]
lemma QbY (x:X) (l:ZO P.r):P.Qi (.inr (.inr l)) (.inl x)=0:=by
 simp[FP.Qi]
lemma Qhg (x y:X):P.Qi (.inl x) (.inl y)=0:=Qas P x y
lemma Qao (l l':ZO P.r):P.Qi (.inr (.inr l)) (.inr (.inr l'))=0:=by
 simp[FP.Qi]
lemma Qaw (z:Fin P.H) (l:ZO P.r):
  sz (.inr (.inl z)) (.inr (.inr l))+sz (P:=P) (.inr (.inr l)) (.inl z |>Sum.inr)=
   2*max (P.Qf (.inr (.inl z)) (.inr (.inr l))) (P.Qf (.inr (.inr l)) (.inr (.inl z))):=by
 simp only[sz]
 rcases l with i | j<;>simp only[FP.Qi,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq,if_false,↓reduceIte]<;>omega
lemma Jo {α β:Type} [Fintype β] (s:Finset α) (f:α->β) (q:α->Prop) [DecidablePred q]
  (G:β->Finset α) (hG: ∀b a,a∈G b↔a∈s/\f a=b/\q a):
  ∑b:β,#(G b)= #(s.filter q):=by
 rw[<-Qjx s f q];refine sum_congr rfl λ b _=> ?_
 congr 1;ext a;simp only[mem_filter,hG]<;>tauto
lemma QdW (x:X): ∑z,P.Qf (.inl x) (.inr (.inl z))=Wo (D:=D) x:=by
 simp only[Qft];refine Jo univ (λ p:DA D=>P.g p.1.2) (λ p=>p.1.2=x) _ ?_;intro _ _;simp only[mem_filter,mem_univ,true_and]<;>tauto
lemma Qd0 (x:X): ∑z,P.Qf (.inr (.inl z)) (.inl x)=QV (D:=D) x:=by
 simp only[QfB];refine Jo univ (λ p:DA D=>P.g p.1.1) (λ p=>p.1.1=x) _ ?_;intro _ _;simp only[mem_filter,mem_univ,true_and]<;>tauto
lemma QdH (x:X): ∑i,P.Qf (.inl x) (.inr (.inr (.inl i)))=Wo (D:=D) x+QV (D:=D) x:=by
 simp only[QeD,sum_add_distrib];congr 1
 · refine Jo univ P.col (λ p:DA D=>p.1.2=x) _ ?_
   intro _ _;simp only[mem_filter,mem_univ,true_and]<;>tauto
 · refine Jo univ P.col (λ p:DA D=>p.1.1=x) _ ?_
   intro _ _;simp only[mem_filter,mem_univ,true_and]<;>tauto
lemma Qff (z:Fin P.H): ∑x,P.Qf (.inl x) (.inr (.inl z))=
  #{p:DA D | P.g p.1.2=z}:=by
 simp only[Qft];refine Jo univ (λ p:DA D=>p.1.2) (λ p=>P.g p.1.2=z) _ ?_
 intro _ _;simp only[mem_filter,mem_univ,true_and]<;>tauto
lemma Qfp (z:Fin P.H): ∑x,P.Qf (.inr (.inl z)) (.inl x)=
  #{p:DA D | P.g p.1.1=z}:=by
 simp only[QfB];refine Jo univ (λ p:DA D=>p.1.1) (λ p=>P.g p.1.1=z) _ ?_
 intro _ _;simp only[mem_filter,mem_univ,true_and]<;>tauto
lemma Qfm (i:Fin P.r): ∑x,P.Qf (.inl x) (.inr (.inr (.inl i)))=
  2* #{p:DA D | P.col p=i}:=by
 simp only[QeD,sum_add_distrib,two_mul]
 congr 1
 · refine Jo univ (λ p:DA D=>p.1.2) (λ p=>P.col p=i) _ ?_
   intro _ _;simp only[mem_filter,mem_univ,true_and]<;>tauto
 · refine Jo univ (λ p:DA D=>p.1.1) (λ p=>P.col p=i) _ ?_
   intro _ _;simp only[mem_filter,mem_univ,true_and]<;>tauto
lemma QdZ (z:Fin P.H): ∑z',P.Qf (.inr (.inl z)) (.inr (.inl z'))=
  P.r* #(P.Qz.filter λ a=>a.2=z)+P.r* #(P.Qz.filter λ a=>P.π a.1 a.2=z):=by
 simp only[QfI,sum_add_distrib,<-mul_sum]
 congr 2
 · refine Jo P.Qz (λ a=>P.π a.1 a.2) (λ a=>a.2=z) _ ?_
   intro _ _;simp only[mem_filter]<;>tauto
 · refine Jo P.Qz (λ a=>a.2) (λ a=>P.π a.1 a.2=z) _ ?_
   intro _ _;simp only[mem_filter]<;>tauto
lemma QdD (hc:QT P) (i:Fin P.r): #{p:DA D | P.col p=i}<=P.H:=by
 have:=card_le_card_of_injOn (s:=univ.filter λ p:DA D=>P.col p=i) (t:=(univ:Finset (Fin P.H)))
  (λ p=>P.g p.1.2) (λ _ _=>mem_coe.mpr (mem_univ _)) (λ p hp p' hp' he=>by
   by_contra hne;have h1:=(mem_filter.mp hp).2;have h2:=(mem_filter.mp hp').2;exact(hc p p' hne (h1.trans h2.symm)).1 he)
 simpa using this
lemma QaC (F:P.V->ℕ): ∑v,F v= ∑x,F (.inl x)+(∑z,F (.inr (.inl z))+
  (∑i,F (.inr (.inr (.inl i)))+ ∑j,F (.inr (.inr (.inr j))))):=by
 simp only[Fintype.sum_sum_type]
theorem Qdg (x:X):ZZ (P:=P) (.inl x)<=4*(Wo (D:=D) x+QV (D:=D) x):=by
 rw[Qar,QaC]
 have hX: ∑y:X,(sz (P:=P) (.inl x) (.inl y)+sz (P:=P) (.inl y) (.inl x))=0:=by
  simp[sz,Qeb,Qhg]
 have hB: ∑z,(sz (P:=P) (.inl x) (.inr (.inl z))+sz (P:=P) (.inr (.inl z)) (.inl x))<=
   2*(Wo (D:=D) x+QV (D:=D) x):=by
  have: ∀z,sz (P:=P) (.inl x) (.inr (.inl z))+sz (P:=P) (.inr (.inl z)) (.inl x)<=
    2*P.Qf (.inl x) (.inr (.inl z))+2*P.Qf (.inr (.inl z)) (.inl x):=λ z=>by
   have:=Qij (P:=P) x z;have:=QhT (P:=P) x z;simp only[sz];omega
  refine(sum_le_sum λ z _=>this z).trans (le_of_eq ?_)
  rw[sum_add_distrib,<-mul_sum,<-mul_sum,QdW,Qd0];ring
 have hL: ∑i,(sz (P:=P) (.inl x) (.inr (.inr (.inl i)))+sz (P:=P) (.inr (.inr (.inl i))) (.inl x))=
   2*(Wo (D:=D) x+QV (D:=D) x):=by
  have: ∀i,sz (P:=P) (.inl x) (.inr (.inr (.inl i)))+sz (P:=P) (.inr (.inr (.inl i))) (.inl x)=
    2*P.Qf (.inl x) (.inr (.inr (.inl i))):=λ i=>by
   simp only[sz,QbC,QbY,Wp];ring
  rw[sum_congr rfl λ i _=>this i,<-mul_sum,QdH]
 have hDm: ∑j,(sz (P:=P) (.inl x) (.inr (.inr (.inr j)))+sz (P:=P) (.inr (.inr (.inr j))) (.inl x))=0:=by
  simp[sz,Qa1,QaV,QbC,QbY]
 omega
theorem QcE (hc:QT P) (z:Fin P.H)
  (hb: #{p:DA D | P.g p.1.1=z}<=P.r/\ #{p:DA D | P.g p.1.2=z}<=P.r):
  ZZ (P:=P) (.inr (.inl z))<=78*P.r:=by
 rw[Qar,QaC]
 have hX: ∑x,(sz (P:=P) (.inr (.inl z)) (.inl x)+sz (P:=P) (.inl x) (.inr (.inl z)))<=4*P.r:=by
  have: ∀x,sz (P:=P) (.inr (.inl z)) (.inl x)+sz (P:=P) (.inl x) (.inr (.inl z))<=
    2*P.Qf (.inr (.inl z)) (.inl x)+2*P.Qf (.inl x) (.inr (.inl z)):=λ x=>by
   have:=Qij (P:=P) x z;have:=QhT (P:=P) x z;simp only[sz];omega
  refine(sum_le_sum λ x _=>this x).trans ?_;rw[sum_add_distrib,<-mul_sum,<-mul_sum,Qfp,Qff];omega
 have hB: ∑z',(sz (P:=P) (.inr (.inl z)) (.inr (.inl z'))+sz (P:=P) (.inr (.inl z')) (.inr (.inl z)))<=48*P.r:=by
  have: ∀z',sz (P:=P) (.inr (.inl z)) (.inr (.inl z'))+sz (P:=P) (.inr (.inl z')) (.inr (.inl z))<=
    4*P.Qf (.inr (.inl z)) (.inr (.inl z')):=λ z'=>by
   have:=Qhr (P:=P) z z';have:=Qhr (P:=P) z' z;have:=Qaz (P:=P) z z'
   simp only[sz];omega
  refine(sum_le_sum λ z' _=>this z').trans ?_;rw[<-mul_sum,QdZ];have:=Qbs (P:=P) z;have:=Qct (P:=P) z;nlinarith
 have hL: ∑i,(sz (P:=P) (.inr (.inl z)) (.inr (.inr (.inl i)))+sz (P:=P) (.inr (.inr (.inl i))) (.inr (.inl z)))<=
   14*P.r:=by
  have: ∀i,sz (P:=P) (.inr (.inl z)) (.inr (.inr (.inl i)))+sz (P:=P) (.inr (.inr (.inl i))) (.inr (.inl z))<=14:=
   λ i=>by rw[Qaw];have:=W1 hc z i;have:=WV hc z i;omega
  refine(sum_le_sum λ i _=>this i).trans (by simp[mul_comm])
 have hDm: ∑j,(sz (P:=P) (.inr (.inl z)) (.inr (.inr (.inr j)))+sz (P:=P) (.inr (.inr (.inr j))) (.inr (.inl z)))<=
   12*P.r:=by
  have: ∀j,sz (P:=P) (.inr (.inl z)) (.inr (.inr (.inr j)))+sz (P:=P) (.inr (.inr (.inr j))) (.inr (.inl z))<=12:=
   λ j=>by rw[Qaw];have:=WU (P:=P) z j;have:=WZ (P:=P) z j;omega
  refine(sum_le_sum λ j _=>this j).trans (by simp[mul_comm])
 omega
theorem QcL (hc:QT P) (i:Fin P.r):ZZ (P:=P) (.inr (.inr (.inl i)))<=18*P.H:=by
 rw[Qar,QaC]
 have hX: ∑x,(sz (P:=P) (.inr (.inr (.inl i))) (.inl x)+sz (P:=P) (.inl x) (.inr (.inr (.inl i))))<=4*P.H:=by
  have: ∀x,sz (P:=P) (.inr (.inr (.inl i))) (.inl x)+sz (P:=P) (.inl x) (.inr (.inr (.inl i)))=
    2*P.Qf (.inl x) (.inr (.inr (.inl i))):=λ x=>by
   simp only[sz,QbC,QbY,Wp];ring
  rw[sum_congr rfl λ x _=>this x,<-mul_sum,Qfm];have:=QdD hc i;omega
 have hB: ∑z,(sz (P:=P) (.inr (.inr (.inl i))) (.inr (.inl z))+sz (P:=P) (.inr (.inl z)) (.inr (.inr (.inl i))))<=
   14*P.H:=by
  have: ∀z,sz (P:=P) (.inr (.inr (.inl i))) (.inr (.inl z))+sz (P:=P) (.inr (.inl z)) (.inr (.inr (.inl i)))<=14:=
   λ z=>by rw[add_comm,Qaw];have:=W1 hc z i;have:=WV hc z i;omega
  refine(sum_le_sum λ z _=>this z).trans (by simp[mul_comm])
 have hL: ∑i',(sz (P:=P) (.inr (.inr (.inl i))) (.inr (.inr (.inl i')))+
   sz (P:=P) (.inr (.inr (.inl i'))) (.inr (.inr (.inl i))))=0:=by simp[sz,Z8,Qao]
 have hDm: ∑j,(sz (P:=P) (.inr (.inr (.inl i))) (.inr (.inr (.inr j)))+
   sz (P:=P) (.inr (.inr (.inr j))) (.inr (.inr (.inl i))))=0:=by simp[sz,Z8,Qao]
 omega
theorem QbF (j:Fin P.r):ZZ (P:=P) (.inr (.inr (.inr j)))<=12*P.H:=by
 rw[Qar,QaC]
 have hX: ∑x,(sz (P:=P) (.inr (.inr (.inr j))) (.inl x)+sz (P:=P) (.inl x) (.inr (.inr (.inr j))))=0:=by
  simp[sz,Qa1,QaV,QbC,QbY]
 have hB: ∑z,(sz (P:=P) (.inr (.inr (.inr j))) (.inr (.inl z))+sz (P:=P) (.inr (.inl z)) (.inr (.inr (.inr j))))<=
   12*P.H:=by
  have: ∀z,sz (P:=P) (.inr (.inr (.inr j))) (.inr (.inl z))+sz (P:=P) (.inr (.inl z)) (.inr (.inr (.inr j)))<=12:=
   λ z=>by rw[add_comm,Qaw];have:=WU (P:=P) z j;have:=WZ (P:=P) z j;omega
  refine(sum_le_sum λ z _=>this z).trans (by simp[mul_comm])
 have hL: ∑i,(sz (P:=P) (.inr (.inr (.inr j))) (.inr (.inr (.inl i)))+
   sz (P:=P) (.inr (.inr (.inl i))) (.inr (.inr (.inr j))))=0:=by simp[sz,Z8,Qao]
 have hDm: ∑j',(sz (P:=P) (.inr (.inr (.inr j))) (.inr (.inr (.inr j')))+
   sz (P:=P) (.inr (.inr (.inr j'))) (.inr (.inr (.inr j))))=0:=by simp[sz,Z8,Qao]
 omega
end
end Qa.Qd.T4FCount
end
section
namespace Qa.Qd.T4FExp
open Finset Qa.Qd.T8 Qa.Qd.T4F
 Qa.Qd.T4FGlue Qa.Qd.T4FOrac Qa.Qd.T4FCount
open scoped Classical
noncomputable section
section Transfer
open QY
variable {X W : Type} [Fintype X] [Fintype W] [DecidableEq X] [DecidableEq W] {D : X -> X -> Prop}
 (cg:WP.Zp X W D)
lemma Qen (y:X⊕W):
  #{a | (QY.QJ cg).src a=QY.psi X W y}= #{a:DA D⊕cg.A | cg.src a=y}:=by
 apply Finset.card_equiv (QY.phi cg).symm
 intro a'
 simp only[mem_filter,mem_univ,true_and]
 rw[<-(QY.phi cg).apply_symm_apply a',QY.Wk]
 simp only[Equiv.symm_apply_apply,Equiv.apply_symm_apply]
 exact(QY.psi X W).injective.eq_iff
lemma Qeg (y:X⊕W):
  #{a | (QY.QJ cg).tgt a=QY.psi X W y}= #{a:DA D⊕cg.A | cg.tgt a=y}:=by
 apply Finset.card_equiv (QY.phi cg).symm
 intro a'
 simp only[mem_filter,mem_univ,true_and]
 rw[<-(QY.phi cg).apply_symm_apply a',QY.Wl]
 simp only[Equiv.symm_apply_apply,Equiv.apply_symm_apply]
 exact(QY.psi X W).injective.eq_iff
lemma QeQ (s:cg.A):
  #{f | (Sum.inr (QY.eA cg s):DA D⊕Fin (QY.QJ cg).nR)∈(QY.QJ cg).mem f}=
   #{f | (Sum.inr s:DA D⊕cg.A)∈cg.mem f}:=by
 apply Finset.card_equiv (QY.eF cg).symm
 intro f
 simp only[mem_filter,mem_univ,true_and,QY.Z4,Finset.mem_map_equiv]
 simp[QY.phi]
end Transfer
def Qed {X:Type} (κ:X->ℕ) {n:ℕ} (g:X⊕Fin n):ℕ:=Sum.elim κ (λ _=>0) g
def QaZ {X:Type} {D:X->X->Prop} (κ:X->ℕ) (c:Qg X D) (r:Fin c.nR):ℕ:=
 3+(Qed κ (c.rt r)+3-Qed κ (c.rs r)) % 3
def Zn {X:Type} {D:X->X->Prop} {P:FP X D} (κ:X->ℕ) (a b:P.V):ℕ:=
 3+(Sum.elim κ (λ _=>0) b+3-Sum.elim κ (λ _=>0) a) % 3
lemma QfW (u v:ℕ) (hu:u<3) (hv:v<3):(v+3-u) % 3+(u+3-v) % 3<=3:=by
 interval_cases u<;>interval_cases v<;>simp
section Build
variable {X : Type} [Fintype X] {D : X -> X -> Prop} (P : FP X D)
variable {P}
def Qab {Y:Type} [Fintype Y] {E:Y->Y->Prop} (c:Qg Y E) (g:Y⊕Fin c.nW):ℕ:=
 #{a:DA E⊕Fin c.nR | c.src a=g}+ #{a:DA E⊕Fin c.nR | c.tgt a=g}
def Bf (H r:ℕ):ℕ:=max (78*r) (max (18*H) (H+2*r))
lemma QbJ: ∑x,Wo (D:=D) x=Fintype.card (DA D):=by
 rw[<-card_univ,card_eq_sum_card_fiberwise (f:=λ p:DA D=>p.1.2) (s:=univ) (t:=univ)
  (λ _ _=>mem_univ _)]
 rfl
lemma JI: ∑x,QV (D:=D) x=Fintype.card (DA D):=by
 rw[<-card_univ,card_eq_sum_card_fiberwise (f:=λ p:DA D=>p.1.1) (s:=univ) (t:=univ)
  (λ _ _=>mem_univ _)]
 rfl
end Build
section Weight
variable {X : Type} [Fintype X] {D : X -> X -> Prop} {P : FP X D}
lemma Qhh (x:X) (i:Fin P.r):sz (P:=P) (.inl x) (.inr (.inr (.inl i)))=P.Qf (.inl x) (.inr (.inr (.inl i))):=by
 simp[sz,QbC]
lemma Qim (x:X) (i:Fin P.r):sz (P:=P) (.inr (.inr (.inl i))) (.inl x)=P.Qf (.inl x) (.inr (.inr (.inl i))):=by
 simp[sz,QbY,Wp]
lemma JQ (z:Fin P.H) (l:ZO P.r):
  sz (P:=P) (.inr (.inl z)) (.inr (.inr l))=
   max (P.Qf (.inr (.inl z)) (.inr (.inr l))) (P.Qf (.inr (.inr l)) (.inr (.inl z)))/\
  sz (P:=P) (.inr (.inr l)) (.inr (.inl z))=
   max (P.Qf (.inr (.inl z)) (.inr (.inr l))) (P.Qf (.inr (.inr l)) (.inr (.inl z))):=by
 simp only[sz]
 rcases l with i | j<;>simp only[FP.Qi,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq,if_false,↓reduceIte]<;>
  constructor<;>omega
lemma QgD (κ:X->ℕ) (hκ: ∀x,κ x<3) (a b:P.V):Zn (P:=P) κ a b+Zn κ b a<=9:=by
 unfold Zn
 have h: ∀v:P.V,Sum.elim κ (λ _=>0) v<3:=by
  rintro(x | w);exacts [hκ x,by simp]
 have:=QfW _ _ (h a) (h b);omega
lemma Qbt (κ:X->ℕ) (w w':Fin P.H⊕ZO P.r):
  Zn (P:=P) κ (.inr w) (.inr w')+Zn κ (.inr w') (.inr w)=6:=by
 simp[Zn]
lemma Qdi (κ:X->ℕ) (y:P.V):
  Qed κ (QY.psi X (Fin P.H⊕ZO P.r) y)=Sum.elim κ (λ _=>0) y:=by
 rcases y with x | w<;>simp[Qed,QY.psi]
end Weight
end
end Qa.Qd.T4FExp
end
section
namespace Qa.Qd
open Finset
open scoped Classical
noncomputable section
namespace T8
namespace E4
variable {V : Type} [Fintype V]
def Qr (S:Qb V) (Jc:V->Fin S.Δ->Prop):Finset V:=univ.filter λ v=> ∃c,Jc v c
def Qfq (S:Qb V) (L K:ℕ) (Je:V->V->Prop) (Jc:V->Fin S.Δ->Prop)
  (Fe:V->V->Prop) (Fc:V->Fin S.Δ->Prop) (Zv:Finset V) (Zc:Finset (Fin S.Δ))
  (Re:V->V->Prop) (Rc:V->Fin S.Δ->Prop):Prop:=
 S.Sub Re Rc/\S.Zb Re Rc/\
  (∀u v,Re u v-> ¬Je u v/\ ¬Fe u v)/\(∀v c,Rc v c-> ¬Jc v c/\ ¬Fc v c)/\
  (∀v,(∃c,Jc v c)->QM S Re Rc v<=2)/\
  (∀v,QM S Re Rc v<=4)/\
  (∀v∈Zv,(∀c,¬Jc v c)->QM S Re Rc v=0)/\
  (∀c,(Qw S Rc c:ℝ)<=((L:ℝ)-1)/2*Qw S Jc c+
   (if c∈Zc then 0 else((L:ℝ)+1)*((K:ℝ)/2)))/\
  tot Re<=L* #(Qr S Jc)/\ #{p:V×Fin S.Δ | Rc p.1 p.2}<=L* #(Qr S Jc)/\
  S.Wd Re Rc/\S.Wd (λ u v=>Re u v\/Je u v) (λ v c=>Rc v c\/Jc v c)
lemma Qew (S:Qb V) (X:Finset V) (col:V->Fin S.Δ) (Fc:V->Fin S.Δ->Prop)
  (Zc:Finset (Fin S.Δ))
  (hnum:(#X:ℝ)+ ∑x∈X,((#{c | c∉S.P x}:ℝ)+
   #{c | Fc x c})+ #Zc<S.Δ):
  ∃c0:Fin S.Δ,(∀x∈X,col x≠c0)/\(∀x∈X,c0∈S.P x)/\c0∉Zc/\ ∀x∈X,¬Fc x c0:=by
 set Bad:Finset (Fin S.Δ):=X.image col∪
  X.biUnion (λ x=>(univ.filter λ c=>c∉S.P x)∪(univ.filter λ c=>Fc x c))∪Zc with hBad
 have h1: #(X.biUnion (λ x=>(univ.filter λ c=>c∉S.P x)∪(univ.filter λ c=>Fc x c)))<=
   ∑x∈X,(#{c | c∉S.P x}+ #{c | Fc x c}):=
  card_biUnion_le.trans (sum_le_sum λ x _=>card_union_le _ _)
 have h2: #Bad<= #X+ ∑x∈X,(#{c | c∉S.P x}+ #{c | Fc x c})+
   #Zc:=by
  refine(card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
  exact(card_union_le _ _).trans (Nat.add_le_add card_image_le h1)
 have hcard:(#Bad:ℝ)<S.Δ:=by
  have:(#Bad:ℝ)<= #X+ ∑x∈X,((#{c | c∉S.P x}:ℝ)+
    #{c | Fc x c})+ #Zc:=by exact_mod_cast h2
  linarith
 have hlt: #Bad< #(univ:Finset (Fin S.Δ)):=by
  simp only[card_univ,Fintype.card_fin];exact_mod_cast hcard
 obtain⟨c0,-,hc0⟩:=Finset.exists_mem_notMem_of_card_lt_card hlt
 simp only[hBad,mem_union,mem_image,mem_biUnion,mem_filter,mem_univ,true_and,not_or,
  not_exists,not_and,not_not] at hc0
 obtain⟨⟨hc1,hc2⟩,hc3⟩:=hc0
 exact⟨c0,λ x hx h=>hc1 x hx h,λ x hx=>(hc2 x hx).1,hc3,λ x hx=>(hc2 x hx).2⟩
section QcY
variable {S : Qb V} {L : ℕ} {F : Finset V} {Q : V -> ℕ -> V} {col : V -> Fin S.Δ} {c0 : Fin S.Δ}
lemma Qgf:
  #{p:V×V | Zy L F Q p.1 p.2}<=2*L* #F:=by
 have h1:(univ.filter λ p:V×V=>Zy L F Q p.1 p.2)⊆
   ((F×ˢ range L)×ˢ (univ:Finset Bool)).image
    (λ t:(V×ℕ)×Bool=>if t.2 then(Q t.1.1 t.1.2,Q t.1.1 (t.1.2+1))
     else(Q t.1.1 (t.1.2+1),Q t.1.1 t.1.2)):=by
  rintro⟨u,v⟩ hp
  simp only[mem_filter,mem_univ,true_and] at hp
  obtain⟨x,hx,i,hi,h | h⟩:=hp
  · simp only[mem_image,mem_product,mem_range,mem_univ,and_true,Prod.exists]
    exact⟨x,i,true,⟨hx,hi⟩,by simp[h.1,h.2]⟩
  · simp only[mem_image,mem_product,mem_range,mem_univ,and_true,Prod.exists]
    exact⟨x,i,false,⟨hx,hi⟩,by simp[h.1,h.2]⟩
 have c1:=(card_le_card h1).trans card_image_le
 simp only[card_product,card_range,card_univ,Fintype.card_bool] at c1
 calc _<= #F*L*2:=c1
  _=2*L* #F:=by ring
lemma Qf3 (hL:1<=L):
  #{p:V×Fin S.Δ | Zu S L F Q col c0 p.1 p.2}<=2*L* #F:=by
 have h2:(univ.filter λ p:V×Fin S.Δ=>Zu S L F Q col c0 p.1 p.2)⊆
   ((F×ˢ range (L+1)).image (λ t:V×ℕ=>(Q t.1 t.2,c0)))∪
   ((F×ˢ Finset.Ioo 0 L).image (λ t:V×ℕ=>(Q t.1 t.2,col t.1))):=by
  rintro⟨v,c⟩ hp
  simp only[mem_filter,mem_univ,true_and] at hp
  obtain⟨x,hx,i,hi,rfl,hc | ⟨h0,hl,hc⟩⟩:=hp
  · apply mem_union_left
    simp only[mem_image,mem_product,mem_range,Prod.exists]
    exact⟨x,i,⟨hx,by omega⟩,by simp[hc]⟩
  · apply mem_union_right
    simp only[mem_image,mem_product,Finset.mem_Ioo,Prod.exists]
    exact⟨x,i,⟨hx,h0,hl⟩,by simp[hc]⟩
 have c2:=(card_le_card h2).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
 simp only[card_product,card_range,Nat.card_Ioo] at c2
 have e: #F*(L+1)+ #F*(L-0-1)=2*L* #F:=by
  obtain⟨n,rfl⟩: ∃n,L=n+1:=⟨L-1,by omega⟩
  simp only[Nat.sub_zero,Nat.add_sub_cancel];ring
 omega
lemma Qbo (hP:QX S L F Q col c0) (hL:3<=L) {x:V} (hx:x∈F) {i:ℕ} (hi:i<=L)
  (hend:i=0\/i=L):
  QM S (Zy L F Q) (Zu S L F Q col c0) (Q x i)=2:=by
 unfold QM
 rw[Qad hP hL hx hi,Qai hP hx hi]
 rcases hend with rfl | rfl<;>split_ifs<;>omega
lemma QeK {c:Fin S.Δ} (hc:c≠c0):
  #{v | Zu S L F Q col c0 v c}<=(L-1)* #(F.filter λ x=>col x=c):=by
 rw[Jl]
 refine card_image_le.trans ?_
 have:PT S L F col c0 c⊆(F.filter λ x=>col x=c)×ˢ Finset.Ioo 0 L:=by
  intro p hp;simp only[PT,mem_filter,mem_product,mem_range] at hp;simp only[mem_product,mem_filter,Finset.mem_Ioo];rcases hp.2 with h | ⟨h0,hl,h⟩
  ·exact absurd h hc
  ·exact⟨⟨hp.1.1,h.symm⟩,h0,hl⟩
 refine(card_le_card this).trans ?_
 simp[card_product,Nat.card_Ioo,mul_comm]
lemma Qd9 (c:Fin S.Δ):
  #{v | Zu S L F Q col c0 v c}<=(L+1)* #F:=by
 have:=Qcg (S:=S) (L:=L) (F:=F) (Q:=Q) (col:=col) (c0:=c0) c
 linarith
end QcY
set_option maxHeartbeats 1000000 in
theorem Qf7 (L K:ℕ) (hL:Odd L) (ZD:3<=L) (ac gV gC zV TF:ℝ) (hε0:0<=gV):
  ∀(S:Qb V),
   JG S L gV TF (zV+2*(ac+gC)) (K*(L+2))->
   (∀c,(#{v | c∉S.P v}:ℝ)<=ac)->
   ∀(Je:V->V->Prop) (Jc:V->Fin S.Δ->Prop),S.Sub Je Jc->S.Zb Je Jc->
   (∀u v w,Je u v->Je u w->v=w)-> #(Qr S Jc)<=K->
   ∀(Fe:V->V->Prop) (Fc:V->Fin S.Δ->Prop),S.Sub Fe Fc->S.Dg2 Fe Fc gV gC->
   ((tot Fe:ℕ):ℝ)<=TF->
   ∀(Zv:Finset V) (Zc:Finset (Fin S.Δ)),(#Zv:ℝ)<=zV->
   ((#(Qr S Jc):ℝ)+ ∑x∈Qr S Jc,((#{c | c∉S.P x}:ℝ)+
    #{c | Fc x c})+ #Zc<S.Δ)->
   ∃(Re:V->V->Prop) (Rc:V->Fin S.Δ->Prop),Qfq S L K Je Jc Fe Fc Zv Zc Re Rc:=by
 have hLo:L% 2=1:=Nat.odd_iff.1 hL
 intro S hPath hPc Je Jc hJsub hJbal hMatch hK Fe Fc hFsub hFd hFt Zv Zc hZv hnumΔ
 have hΔpos:0<S.Δ:=by
  have h0:(0:ℝ)<=(#(Qr S Jc):ℝ)+ ∑x∈Qr S Jc,((#{c | c∉S.P x}:ℝ)+
    #{c | Fc x c})+ #Zc:=by positivity
  have:(0:ℝ)<S.Δ:=lt_of_le_of_lt h0 hnumΔ;exact_mod_cast this
 haveI:Nonempty (Fin S.Δ):=⟨⟨0,hΔpos⟩⟩
 obtain⟨hJu1,hJu2⟩:=Qdf S Je Jc hJbal hMatch
 let col:V->Fin S.Δ:=λ x=>if h: ∃c,Jc x c then h.choose else Classical.arbitrary _
 have hcol: ∀x,(∃c,Jc x c)->Jc x (col x):=by
  intro x hx;simp only[col,dif_pos hx];exact hx.choose_spec
 have hcol2: ∀x c,Jc x c->col x=c:=λ x c h=>hJu1 x _ _ (hcol x ⟨c,h⟩) h
 set X:Finset V:=Qr S Jc with hXdef
 have hmemX: ∀v,v∈X↔ ∃c,Jc v c:=by intro v;simp[hXdef,Qr]
 have hXK: #X<=K:=hK
 have hbalX: ∀c,if S.Qj=true then
   #(X.filter λ v=>S.side v=true/\col v=c)= #(X.filter λ v=>S.side v=false/\col v=c)
   else Even #(X.filter λ v=>col v=c):=by
  intro c
  have hb:=hJbal.2 c
  have hf: ∀(P:V->Prop) [DecidablePred P],
    X.filter (λ v=>P v/\col v=c)=univ.filter (λ v=>P v/\Jc v c):=by
   intro P _;ext v
   simp only[mem_filter,mem_univ,true_and,hmemX]
   constructor
   ·rintro⟨hx,hP,hc⟩;exact⟨hP,hc▸hcol v hx⟩
   ·rintro⟨hP,hc⟩;exact⟨⟨c,hc⟩,hP,hcol2 v c hc⟩
  by_cases hbip:S.Qj=true
  · simp only[hbip,if_true] at hb⊢
    rw[hf (λ v=>S.side v=true),hf (λ v=>S.side v=false)];exact hb
  · simp only[hbip,Bool.false_eq_true,if_false] at hb⊢
    have:=hf (λ _=>True)
    simp only[true_and] at this
    rw[this];exact hb
 obtain⟨π,hπ⟩:=Qb0 S col #X X rfl hbalX
 let e:=Fintype.equivFin V
 set First:Finset V:=X.filter (λ x=>if S.Qj=true then S.side x=true else e x<e (π x))
  with hFdef
 have hFX:First⊆X:=filter_subset _ _
 have hFirstiff: ∀x∈X,(x∈First↔(if S.Qj=true then S.side x=true else e x<e (π x))):=by
  intro x hx;simp[hFdef,hx]
 have hFirst: ∀x∈X,(x∈First↔π x∉First):=by
  intro x hx;obtain⟨h1,h2,h3,h4,h5⟩:=hπ x hx;rw[hFirstiff x hx,hFirstiff _ h1];by_cases hbip:S.Qj=true
  · simp only[hbip,if_true]
    have:=h5 hbip
    generalize S.side x=a at this⊢
    generalize S.side (π x)=c at this⊢
    cases a<;>cases c<;>simp at this⊢
  · simp only[hbip,Bool.false_eq_true,if_false]
    rw[h3]
    have hne:e x≠e (π x):=λ h=>h2 (e.injective h).symm
    constructor
    ·intro h;exact not_lt.2 h.le
    ·intro h;exact lt_of_le_of_ne (not_lt.1 h) hne
 have hside:S.Qj=true-> ∀x∈First,S.side x=true/\S.side (π x)=false:=by
  intro hbip x hx;have hxX:=hFX hx;have h1:=(hFirstiff x hxX).1 hx;simp only[hbip,if_true] at h1;obtain⟨_,h2,_,_,h5⟩:=hπ x hxX;refine⟨h1, ?_⟩;have:=h5 hbip;rw[h1] at this;simpa[Bool.not_eq_true] using this
 have hπ4': ∀x∈X,π x∈X/\π x≠x/\π (π x)=x/\col (π x)=col x:=by
  intro x hx;obtain⟨a,b,c,d,_⟩:=hπ x hx;exact⟨a,b,c,d⟩
 obtain⟨c0,hc0a,hc0b,hc0c,hc0d⟩:=Qew S X col Fc Zc hnumΔ
 have hc0: ∀x∈X,c0∈S.P x/\ ¬Fc x c0/\col x≠c0:=
  λ x hx=>⟨hc0b x hx,hc0d x hx,hc0a x hx⟩
 obtain⟨Q,hI⟩:=J8 S ac gV gC zV TF L K hPath hPc hε0 X hXK π col c0 hπ4'
  First hFX hFirst hside Fe Fc hFsub hFd hFt Zv hZv hc0
 obtain⟨hP,hend,hint,hed,hcolFc⟩:=hI
 have hnot: ∀x∈First,π x∉First:=λ x hx=>(hFirst x (hFX hx)).1 hx
 have hpair: ∀c:Fin S.Δ,2* #(First.filter λ x=>col x=c)<= #(X.filter λ x=>col x=c):=by
  intro c;set Fc':=First.filter λ x=>col x=c
  have hdisj:Disjoint Fc' (Fc'.image π):=by
   rw[disjoint_left];intro x hx hx';simp only[Fc',mem_image,mem_filter] at hx hx';obtain⟨y,⟨hy,_⟩,rfl⟩:=hx';exact hnot y hy hx.1
  have hinj:Set.InjOn π (Fc':Set V):=by
   intro x hx y hy h;simp only[Fc',coe_filter,Set.mem_setOf_eq] at hx hy;have:=congrArg π h;rwa[(hπ4' x (hFX hx.1)).2.2.1,(hπ4' y (hFX hy.1)).2.2.1] at this
  have hsub:Fc'∪Fc'.image π⊆X.filter λ x=>col x=c:=by
   intro x hx;simp only[Fc',mem_union,mem_image,mem_filter] at hx⊢;rcases hx with⟨hx,hc⟩ | ⟨y,⟨hy,hc⟩,rfl⟩
   ·exact⟨hFX hx,hc⟩
   ·exact⟨(hπ4' y (hFX hy)).1,by rw[(hπ4' y (hFX hy)).2.2.2];exact hc⟩
  have:=card_le_card hsub;rw[card_union_of_disjoint hdisj,card_image_of_injOn hinj] at this;omega
 have hpairX:2* #First<= #X:=by
  have hdisj:Disjoint First (First.image π):=by
   rw[disjoint_left];intro x hx hx';simp only[mem_image] at hx';obtain⟨y,hy,rfl⟩:=hx';exact hnot y hy hx
  have hinj:Set.InjOn π (First:Set V):=by
   intro x hx y hy h;have:=congrArg π h;rwa[(hπ4' x (hFX hx)).2.2.1,(hπ4' y (hFX hy)).2.2.1] at this
  have hsub:First∪First.image π⊆X:=by
   intro x hx;simp only[mem_union,mem_image] at hx;rcases hx with hx | ⟨y,hy,rfl⟩
   ·exact hFX hx
   ·exact(hπ4' y (hFX hy)).1
  have:=card_le_card hsub;rw[card_union_of_disjoint hdisj,card_image_of_injOn hinj] at this;omega
 have hJD:Qax S L First Q col Je Jc:=by
  refine⟨?_, ?_, ?_, ?_,hMatch, ?_⟩
  · intro v c hc
    have hvX:v∈X:=(hmemX v).2 ⟨c,hc⟩
    have hcv:col v=c:=hcol2 v c hc
    by_cases hv:v∈First
    ·exact⟨v,hv,Or.inl (hend v hv).1.symm,hcv.symm⟩
    · have hπv:π v∈First:=by
       by_contra h;exact hv ((hFirst v hvX).2 h)
      obtain⟨h1,_,h3,h4,_⟩:=hπ v hvX;refine⟨π v,hπv,Or.inr ?_, ?_⟩
      ·rw[(hend _ hπv).2,h3]
      ·rw[h4];exact hcv.symm
  · intro x hx
    have hxX:=hFX hx
    obtain⟨h1,_,h3,h4,_⟩:=hπ x hxX
    refine⟨?_, ?_⟩
    ·rw[(hend x hx).1];exact hcol x ((hmemX x).1 hxX)
    ·rw[(hend x hx).2,<-h4];exact hcol _ ((hmemX _).1 h1)
  ·intro u v h;exact hJu2 u v h
  · intro v c hc
    have:=hJbal.1 v
    have hpos:0< #{c | Jc v c}:=Finset.card_pos.2 ⟨c,by simpa using hc⟩
    rw[<-this] at hpos
    obtain⟨w,hw⟩:=Finset.card_pos.1 hpos
    exact⟨w,by simpa using hw⟩
  ·intro u v h;exact(hJsub.1 u v h).2
 have hvZ: ∀x∈First,∀i≤L,Q x i∈Zv-> ∃c,Jc (Q x i) c:=by
  intro x hx i hi hz;by_cases h0:i=0
  ·exact⟨col x,by rw[h0];exact(hJD.c2 x hx).1⟩
  by_cases hl:i=L
  ·exact⟨col x,by rw[hl];exact(hJD.c2 x hx).2⟩
  ·exact absurd hz (hint x hx i (by omega) (by omega)).1
 have hdeg0: ∀v,(¬ ∃x∈First,∃i≤L,v=Q x i)->QM S (Zy L First Q) (Zu S L First Q col c0) v=0:=by
  intro v hv;unfold QM
  have h1:(univ.filter λ w=>Zy L First Q v w)=∅:=by
   ext w;simp only[mem_filter,mem_univ,true_and,notMem_empty,iff_false];intro h;exact hv (W3 h)
  have h2:(univ.filter λ c=>Zu S L First Q col c0 v c)=∅:=by
   ext w;simp only[mem_filter,mem_univ,true_and,notMem_empty,iff_false];intro h;exact hv (JA h)
  rw[h1,h2];simp
 refine⟨Zy L First Q,Zu S L First Q col c0,Qhy hP,⟨Qch hP ZD,Qcs hP hL⟩,
  ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,QhU hP ZD hLo,QgE hP hJD ZD hLo⟩
 · intro u v h
   refine⟨WD hP hJD ZD h, ?_⟩
   obtain⟨x,hx,i,hi,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩:=h
   ·exact hed x hx i hi
   ·intro hf;exact hed x hx i hi ((hFsub.1 _ _ hf).2)
 · intro v c h
   obtain⟨x,hx,i,hi,rfl,hc⟩:=h
   refine⟨?_, ?_⟩
   · intro hJ
     obtain⟨y,hy,hye,hcy⟩:=hJD.c1 _ _ hJ
     rcases hc with rfl | ⟨h0,hl,rfl⟩
     ·exact hc0a y (hFX hy) hcy.symm
     · rcases hye with h | h
       ·have:=(hP.inj x hx y hy i hi 0 (by omega) h).2;omega
       ·have:=(hP.inj x hx y hy i hi L le_rfl h).2;omega
   · rcases hc with rfl | ⟨h0,hl,rfl⟩
     · by_cases h0:i=0
       ·rw[h0,(hend x hx).1];exact hc0d x (hFX hx)
       by_cases hl:i=L
       ·rw[hl,(hend x hx).2];exact hc0d _ (hπ4' x (hFX hx)).1
       ·exact(hcolFc x hx i (by omega) (by omega)).1
     ·exact(hcolFc x hx i h0 hl).2
 ·
  intro v hv;have hvX:v∈X:=(hmemX v).2 hv;by_cases hvF:v∈First
  · rw[<-(hend v hvF).1]
    exact(Qbo hP ZD hvF (Nat.zero_le _) (Or.inl rfl)).le
  · have hπv:π v∈First:=by
     by_contra h;exact hvF ((hFirst v hvX).2 h)
    have:Q (π v) L=v:=by rw[(hend _ hπv).2,(hπ4' v hvX).2.2.1]
    rw[<-this];exact(Qbo hP ZD hπv le_rfl (Or.inr rfl)).le
 ·intro v;exact Qg2 hP ZD v
 · intro v hv hJc
   apply hdeg0
   rintro⟨x,hx,i,hi,rfl⟩
   obtain⟨c,hc⟩:=hvZ x hx i hi hv
   exact hJc c hc
 ·
  intro c
  have hcdJ:(Qw S Jc c:ℝ)= #(X.filter λ x=>col x=c):=by
   unfold Qw;congr 2;ext v;simp only[mem_filter,mem_univ,true_and,hmemX];constructor
   ·intro h;exact⟨⟨c,h⟩,hcol2 v c h⟩
   ·rintro⟨hx,rfl⟩;exact hcol v hx
  have hL1:(0:ℝ)<=(L:ℝ)-1:=by
   have:(3:ℝ)<=L:=by exact_mod_cast ZD
   linarith
  by_cases hc:c=c0
  · subst hc
    have h1:(Qw S (Zu S L First Q col c) c:ℝ)<=((L:ℝ)+1)* #First:=by
     have:=Qd9 (S:=S) (L:=L) (F:=First) (Q:=Q) (col:=col) (c0:=c) c;unfold Qw;exact_mod_cast this
    have h2:(2* #First:ℝ)<=K:=by exact_mod_cast hpairX.trans hXK
    rw[if_neg hc0c]
    have h3:0<=((L:ℝ)-1)/2*Qw S Jc c:=by positivity
    have h4:((L:ℝ)+1)* #First<=((L:ℝ)+1)*((K:ℝ)/2):=
     mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  · have h1:=QeK (S:=S) (L:=L) (F:=First) (Q:=Q) (col:=col) hc
    have h2:=hpair c
    have h1':(Qw S (Zu S L First Q col c0) c:ℝ)<=((L-1:ℕ):ℝ)* #(First.filter λ x=>col x=c):=by
     unfold Qw;exact_mod_cast h1
    have hL1':((L-1:ℕ):ℝ)=(L:ℝ)-1:=by
     rw[Nat.cast_sub (by omega)];simp
    rw[hL1'] at h1'
    have h2':(2* #(First.filter λ x=>col x=c):ℝ)<= #(X.filter λ x=>col x=c):=by
     exact_mod_cast h2
    have h5:0<=(if c∈Zc then(0:ℝ) else((L:ℝ)+1)*((K:ℝ)/2)):=by
     split_ifs<;>positivity
    rw[hcdJ]
    nlinarith
 · have:=Qgf (L:=L) (F:=First) (Q:=Q)
   unfold tot
   calc _<=2*L* #First:=this
    _=L*(2* #First):=by ring
    _<=L* #X:=Nat.mul_le_mul_left _ hpairX
 · have:=Qf3 (S:=S) (L:=L) (F:=First) (Q:=Q) (col:=col) (c0:=c0) (by omega)
   calc _<=2*L* #First:=this
    _=L*(2* #First):=by ring
    _<=L* #X:=Nat.mul_le_mul_left _ hpairX
end E4
end T8
end
end Qa.Qd
end
section
namespace Qa.Qd
open Finset
open scoped Classical
noncomputable section
namespace T8
namespace E4
variable {V : Type} [Fintype V] (S : Qb V)
def J4 (Jc:ℕ->V->Fin S.Δ->Prop) (k nF:ℕ) (v:V):ℕ:=
 #((Ico k nF).filter λ f=>v∈Qr S (Jc f))
def WJ (Jc:ℕ->V->Fin S.Δ->Prop) (k nF:ℕ) (c:Fin S.Δ):ℕ:=
 ∑f∈Ico k nF,Qw S (Jc f) c
def Z9 (F0w:V->ℝ) (Jc:ℕ->V->Fin S.Δ->Prop) (nF:ℕ)
  (Re:ℕ->V->V->Prop) (Rc:ℕ->V->Fin S.Δ->Prop) (k:ℕ) (v:V):ℝ:=
 F0w v+ZE S Re Rc k v+2*J4 S Jc k nF v
def ZY (L:ℕ) (F0c:V->Fin S.Δ->Prop) (Jc:ℕ->V->Fin S.Δ->Prop) (nF:ℕ)
  (Rc:ℕ->V->Fin S.Δ->Prop) (k:ℕ) (c:Fin S.Δ):ℝ:=
 Qw S F0c c+Zz S Rc k c+((L:ℝ)-1)/2*WJ S Jc k nF c
structure QaD (L:ℕ) (Qu QD:ℝ) (F0e:V->V->Prop) (F0c:V->Fin S.Δ->Prop) (F0w:V->ℝ)
  (Je:ℕ->V->V->Prop) (Jc:ℕ->V->Fin S.Δ->Prop) (nF k:ℕ)
  (Re:ℕ->V->V->Prop) (Rc:ℕ->V->Fin S.Δ->Prop):Prop where
 out: ∀f<k,S.Sub (Re f) (Rc f)/\S.Zb (Re f) (Rc f)/\
  tot (Re f)<=L* #(Qr S (Jc f))/\ #{p:V×Fin S.Δ | Rc f p.1 p.2}<=L* #(Qr S (Jc f))/\
  S.Wd (Re f) (Rc f)/\S.Wd (λ u v=>Re f u v\/Je f u v) (λ v c=>Rc f v c\/Jc f v c)
 Qfb: ∀f<k,(∀u v,Re f u v-> ¬F0e u v)/\(∀v c,Rc f v c-> ¬F0c v c)
 Qhs: ∀f<k,(∀u v,Re f u v-> ¬Je f u v)/\(∀v c,Rc f v c-> ¬Jc f v c)
 QhM: ∀f<k,∀f'<k,f≠f'->(∀u v,Re f u v-> ¬Re f' u v)/\(∀v c,Rc f v c-> ¬Rc f' v c)
 cap: ∀v,Z9 S F0w Jc nF Re Rc k v<=Qu
 QfL: ∀c,ZY S L F0c Jc nF Rc k c<=QD
variable {S}
lemma QeB (E:V->V->Prop):tot E= ∑v,#{w | E v w}:=by
 unfold tot;rw[Finset.card_filter,Fintype.sum_prod_type];simp only[Finset.card_filter]
lemma QeG {Jc:V->Fin S.Δ->Prop} (hu: ∀v c c',Jc v c->Jc v c'->c=c'):
  #{p:V×Fin S.Δ | Jc p.1 p.2}<= #(Qr S Jc):=by
 refine card_le_card_of_injOn Prod.fst ?_ ?_
 · intro p hp
   simp only[coe_filter,mem_univ,true_and,Set.mem_setOf_eq] at hp
   simp only[Qr,coe_filter,mem_univ,true_and,Set.mem_setOf_eq]
   exact⟨p.2,hp⟩
 · intro p hp q hq h
   simp only[coe_filter,mem_univ,true_and,Set.mem_setOf_eq] at hp hq
   exact Prod.ext h (hu _ _ _ hp (h▸hq))
lemma QgS (Jc:ℕ->V->Fin S.Δ->Prop) (k nF:ℕ):
  ∑v,J4 S Jc k nF v= ∑f∈Ico k nF,#(Qr S (Jc f)):=by
 unfold J4
 simp_rw [card_filter]
 rw[Finset.sum_comm]
 refine sum_congr rfl λ f _=> ?_
 rw[<-card_filter];congr 1;ext;simp
lemma Qe7 (Re:ℕ->V->V->Prop) (Rc:ℕ->V->Fin S.Δ->Prop) (k:ℕ):
  ∑v,ZE S Re Rc k v= ∑f∈range k,(tot (Re f)+ #{p:V×Fin S.Δ | Rc f p.1 p.2}):=by
 unfold ZE
 rw[Finset.sum_comm]
 refine sum_congr rfl λ f _=> ?_
 rw[QcD];rfl
lemma Qec (Rc:ℕ->V->Fin S.Δ->Prop) (k:ℕ):
  ∑c,Zz S Rc k c= ∑f∈range k,#{p:V×Fin S.Δ | Rc f p.1 p.2}:=by
 unfold Zz
 rw[Finset.sum_comm]
 exact sum_congr rfl λ f _=>Qak S (Rc f)
section Sum
variable {L : ℕ} {Qu QD : ℝ} {F0e : V -> V -> Prop} {F0c : V -> Fin S.Δ -> Prop} {F0w : V -> ℝ}
variable {Je : ℕ -> V -> V -> Prop} {Jc : ℕ -> V -> Fin S.Δ -> Prop} {nF k : ℕ}
variable {Re : ℕ -> V -> V -> Prop} {Rc : ℕ -> V -> Fin S.Δ -> Prop}
lemma Qga (hI:QaD S L Qu QD F0e F0c F0w Je Jc nF k Re Rc) (hk:k<=nF) (hL:1<=L)
  {T0:ℝ} (hT0: ∑v,F0w v<=T0):
  ∑v,Z9 S F0w Jc nF Re Rc k v<=T0+2*L* ∑f∈range nF,(#(Qr S (Jc f)):ℝ):=by
 unfold Z9
 rw[sum_add_distrib,sum_add_distrib,<-mul_sum]
 have h1:(∑v,(ZE S Re Rc k v:ℝ))<= ∑f∈range k,2*L*(#(Qr S (Jc f)):ℝ):=by
  have:=Qe7 (S:=S) Re Rc k
  have e:(∑v,(ZE S Re Rc k v:ℝ))= ∑f∈range k,
    ((tot (Re f):ℝ)+ #{p:V×Fin S.Δ | Rc f p.1 p.2}):=by exact_mod_cast this
  rw[e];refine sum_le_sum λ f hf=> ?_;obtain⟨-,-,a,b,-⟩:=hI.out f (mem_range.1 hf);have a':(tot (Re f):ℝ)<=L* #(Qr S (Jc f)):=by exact_mod_cast a
  have b':(#{p:V×Fin S.Δ | Rc f p.1 p.2}:ℝ)<=L* #(Qr S (Jc f)):=by exact_mod_cast b
  linarith
 have h2:(∑v,(J4 S Jc k nF v:ℝ))= ∑f∈Ico k nF,(#(Qr S (Jc f)):ℝ):=by
  exact_mod_cast QgS Jc k nF
 have hL':(1:ℝ)<=L:=by exact_mod_cast hL
 have hsplit: ∑f∈range nF,(#(Qr S (Jc f)):ℝ)=
   ∑f∈range k,(#(Qr S (Jc f)):ℝ)+ ∑f∈Ico k nF,(#(Qr S (Jc f)):ℝ):=by
  rw[range_eq_Ico,<-sum_Ico_consecutive _ (Nat.zero_le k) hk,range_eq_Ico]
 have h3: ∑f∈Ico k nF,(2:ℝ)* #(Qr S (Jc f))<= ∑f∈Ico k nF,2*L*(#(Qr S (Jc f)):ℝ):=
  sum_le_sum λ f _=>by nlinarith[(Nat.cast_nonneg _:(0:ℝ)<= #(Qr S (Jc f)))]
 rw[<-mul_sum] at h3
 rw[<-mul_sum] at h1
 rw[h2]
 have:2* ↑L* ∑f∈range nF,(#(Qr S (Jc f)):ℝ)=2* ↑L* ∑f∈range k,(#(Qr S (Jc f)):ℝ)+
   2* ↑L* ∑f∈Ico k nF,(#(Qr S (Jc f)):ℝ):=by rw[hsplit];ring
 rw[<-mul_sum] at h3
 linarith
lemma Qe3 (hI:QaD S L Qu QD F0e F0c F0w Je Jc nF k Re Rc) (hk:k<=nF) (hL:1<=L)
  (hJu: ∀f<nF,∀v c c',Jc f v c->Jc f v c'->c=c')
  {T0c:ℝ} (hT0:(#{p:V×Fin S.Δ | F0c p.1 p.2}:ℝ)<=T0c):
  ∑c,ZY S L F0c Jc nF Rc k c<=T0c+L* ∑f∈range nF,(#(Qr S (Jc f)):ℝ):=by
 unfold ZY
 rw[sum_add_distrib,sum_add_distrib,<-mul_sum]
 have h0:(∑c,(Qw S F0c c:ℝ))<=T0c:=by
  have:=Qak S F0c
  have e:(∑c,(Qw S F0c c:ℝ))= #{p:V×Fin S.Δ | F0c p.1 p.2}:=by
   exact_mod_cast this
  linarith
 have h1:(∑c,(Zz S Rc k c:ℝ))<= ∑f∈range k,L*(#(Qr S (Jc f)):ℝ):=by
  have:=Qec (S:=S) Rc k
  have e:(∑c,(Zz S Rc k c:ℝ))= ∑f∈range k,
    (#{p:V×Fin S.Δ | Rc f p.1 p.2}:ℝ):=by exact_mod_cast this
  rw[e];refine sum_le_sum λ f hf=> ?_;obtain⟨-,-,-,b,-⟩:=hI.out f (mem_range.1 hf);exact_mod_cast b
 have h2:(∑c,(WJ S Jc k nF c:ℝ))<= ∑f∈Ico k nF,(#(Qr S (Jc f)):ℝ):=by
  unfold WJ;push_cast;rw[Finset.sum_comm];refine sum_le_sum λ f hf=> ?_;have:=Qak S (Jc f);have hf':f<nF:=(mem_Ico.1 hf).2;have h:=QeG (S:=S) (hJu f hf')
  have e:(∑c,(Qw S (Jc f) c:ℝ))= #{p:V×Fin S.Δ | Jc f p.1 p.2}:=by
   exact_mod_cast this
  rw[e];exact_mod_cast h
 have hL':(1:ℝ)<=L:=by exact_mod_cast hL
 have Q9:0<=((L:ℝ)-1)/2:=by linarith
 have h2':((L:ℝ)-1)/2* ∑c,(WJ S Jc k nF c:ℝ)<=L* ∑f∈Ico k nF,(#(Qr S (Jc f)):ℝ):=by
  have hs:0<= ∑f∈Ico k nF,(#(Qr S (Jc f)):ℝ):=by positivity
  have:=mul_le_mul_of_nonneg_left h2 Q9;nlinarith
 rw[<-mul_sum] at h1
 have hsplit: ∑f∈range nF,(#(Qr S (Jc f)):ℝ)=
   ∑f∈range k,(#(Qr S (Jc f)):ℝ)+ ∑f∈Ico k nF,(#(Qr S (Jc f)):ℝ):=by
  rw[range_eq_Ico,<-sum_Ico_consecutive _ (Nat.zero_le k) hk,range_eq_Ico]
 rw[hsplit]
 linarith
lemma Wh {α:Type} [Fintype α] (g:α->ℝ) (hg: ∀x,0<=g x) {θ T:ℝ} (hθ:0<θ)
  (hT: ∑x,g x<=T):(#{x | θ<g x}:ℝ)<=T/θ:=by
 rw[le_div_iff₀ hθ]
 have: ∑x∈univ.filter (λ x=>θ<g x),θ<= ∑x∈univ.filter (λ x=>θ<g x),g x:=
  sum_le_sum λ x hx=>(mem_filter.1 hx).2.le
 rw[sum_const,nsmul_eq_mul] at this
 have h2: ∑x∈univ.filter (λ x=>θ<g x),g x<= ∑x,g x:=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (λ x _ _=>hg x)
 linarith
end Sum
section Step
variable {L K : ℕ} {Qu QD ZM ZS : ℝ} {F0e : V -> V -> Prop} {F0c : V -> Fin S.Δ -> Prop} {F0w : V -> ℝ}
variable {Je : ℕ -> V -> V -> Prop} {Jc : ℕ -> V -> Fin S.Δ -> Prop} {nF : ℕ}
def Qeo (S:Qb V) (L K:ℕ) (gV gC TF zV:ℝ):Prop:=
 ∀(Je':V->V->Prop) (Jc':V->Fin S.Δ->Prop),S.Sub Je' Jc'->S.Zb Je' Jc'->
  (∀u v w,Je' u v->Je' u w->v=w)-> #(Qr S Jc')<=K->
  ∀(Fe:V->V->Prop) (Fc:V->Fin S.Δ->Prop),S.Sub Fe Fc->S.Dg2 Fe Fc gV gC->
  ((tot Fe:ℕ):ℝ)<=TF->
  ∀(Zv:Finset V) (Zc:Finset (Fin S.Δ)),(#Zv:ℝ)<=zV->
  ((#(Qr S Jc'):ℝ)+ ∑x∈Qr S Jc',((#{c | c∉S.P x}:ℝ)+
   #{c | Fc x c})+ #Zc<S.Δ)->
  ∃(Re:V->V->Prop) (Rc:V->Fin S.Δ->Prop),Qfq S L K Je' Jc' Fe Fc Zv Zc Re Rc
structure Qd7 (S:Qb V) (L K:ℕ) (Qu QD ZM ZS:ℝ) (F0e:V->V->Prop)
  (F0c:V->Fin S.Δ->Prop) (F0w:V->ℝ) (Je:ℕ->V->V->Prop) (Jc:ℕ->V->Fin S.Δ->Prop)
  (nF:ℕ) (T TC U Hs:ℝ):Prop where
 hL:3<=L
 F0:S.Sub F0e F0c
 QgY: ∀v,(QM S F0e F0c v:ℝ)<=F0w v
 Qid: ∀v,0<=F0w v
 hfc: ∀v,2*(#{c | F0c v c}:ℝ)<=F0w v+U
 J: ∀f<nF,S.Sub (Je f) (Jc f)/\S.Zb (Je f) (Jc f)/\
   (∀u v w,Je f u v->Je f u w->v=w)/\ #(Qr S (Jc f))<=K/\
   (∀u v,Je f u v->F0e u v)/\(∀v c,Jc f v c->F0c v c)/\
   ∑x∈Qr S (Jc f),(#{c | c∉S.P x}:ℝ)<=Hs
 Qjb: ∑v,F0w v+2*L* ∑f∈range nF,(#(Qr S (Jc f)):ℝ)<=T
 Qjf:(#{p:V×Fin S.Δ | F0c p.1 p.2}:ℝ)+
   L* ∑f∈range nF,(#(Qr S (Jc f)):ℝ)<=TC
 QeF:0<ZM
 QcH:0<ZS
 Qa9:ZM+4<=Qu
 Qbr:ZS+((L:ℝ)+1)*((K:ℝ)/2)<=QD
 hU:0<=Qu+U
 c0:(K:ℝ)+Hs+K*((Qu+U)/2)+TC/ZS<S.Δ
lemma Qe6 {Je:V->V->Prop} {Jc:V->Fin S.Δ->Prop} (hB:S.Zb Je Jc)
  (hm: ∀u v w,Je u v->Je u w->v=w): ∀v c c',Jc v c->Jc v c'->c=c':=
 (Qdf S Je Jc hB hm).1
lemma QgF {Re:ℕ->V->V->Prop} {Rc:ℕ->V->Fin S.Δ->Prop} (hw: ∀v,0<=F0w v) (k:ℕ) (v:V):
  0<=Z9 S F0w Jc nF Re Rc k v:=by
 unfold Z9;have:=hw v;positivity
lemma QfC {Rc:ℕ->V->Fin S.Δ->Prop} (hL:1<=L) (k:ℕ) (c:Fin S.Δ):
  0<=ZY S L F0c Jc nF Rc k c:=by
 unfold ZY
 have:(1:ℝ)<=L:=by exact_mod_cast hL
 have:0<=((L:ℝ)-1)/2:=by linarith
 positivity
lemma QfT (k:ℕ) (hk:k<nF) (v:V):
  J4 S Jc k nF v=J4 S Jc (k+1) nF v+(if v∈Qr S (Jc k) then 1 else 0):=by
 unfold J4
 rw[<-Finset.insert_Ico_add_one_left_eq_Ico hk,filter_insert]
 split_ifs with h
 ·rw[card_insert_of_notMem (by simp)]
 ·simp
lemma Qe1 (k:ℕ) (hk:k<nF) (c:Fin S.Δ):
  WJ S Jc k nF c=WJ S Jc (k+1) nF c+Qw S (Jc k) c:=by
 unfold WJ
 rw[<-Finset.insert_Ico_add_one_left_eq_Ico hk,sum_insert (by simp),add_comm]
set_option maxHeartbeats 1000000 in
lemma QhP {T TC U Hs:ℝ} (H:Qd7 S L K Qu QD ZM ZS F0e F0c F0w Je Jc nF T TC U Hs)
  (T7:Qeo S L K Qu QD T (T/ZM))
  {k:ℕ} (hk:k<nF) {Re:ℕ->V->V->Prop} {Rc:ℕ->V->Fin S.Δ->Prop}
  (hI:QaD S L Qu QD F0e F0c F0w Je Jc nF k Re Rc):
  ∃(Rek:V->V->Prop) (Rck:V->Fin S.Δ->Prop),
   QaD S L Qu QD F0e F0c F0w Je Jc nF (k+1) (λ f=>if f=k then Rek else Re f)
    (λ f=>if f=k then Rck else Rc f):=by
 have hL1:1<=L:=by have:=H.hL;omega
 have hLr:(1:ℝ)<=L:=by exact_mod_cast hL1
 have hJu: ∀f<nF,∀v c c',Jc f v c->Jc f v c'->c=c':=
  λ f hf=>Qe6 (H.J f hf).2.1 (H.J f hf).2.2.1
 obtain⟨Fe,hFeI⟩: ∃Fe:V->V->Prop,∀u v,Fe u v↔F0e u v\/ ∃f<k,Re f u v:=
  ⟨λ u v=>F0e u v\/ ∃f<k,Re f u v,λ _ _=>Iff.rfl⟩
 obtain⟨Fc,hFcI⟩: ∃Fc:V->Fin S.Δ->Prop,∀v c,Fc v c↔F0c v c\/ ∃f<k,Rc f v c:=
  ⟨λ v c=>F0c v c\/ ∃f<k,Rc f v c,λ _ _=>Iff.rfl⟩
 have hFsub:S.Sub Fe Fc:=by
  constructor
  · intro u v h
    rcases (hFeI u v).1 h with h | ⟨f,hf,h⟩
    ·obtain⟨a,b⟩:=H.F0.1 u v h;exact⟨a,(hFeI v u).2 (Or.inl b)⟩
    ·obtain⟨a,b⟩:=(hI.out f hf).1.1 u v h;exact⟨a,(hFeI v u).2 (Or.inr ⟨f,hf,b⟩)⟩
  · intro v c h
    rcases (hFcI v c).1 h with h | ⟨f,hf,h⟩
    ·exact H.F0.2 v c h
    ·exact(hI.out f hf).1.2 v c h
 have hdegE: ∀v,(#{w | Fe v w}:ℝ)<= #{w | F0e v w}+
   ∑f∈range k,(#{w | Re f v w}:ℝ):=by
  intro v
  have a:=QC (λ w=>F0e v w) (λ f w=>Re f v w) k
  have e1:(univ.filter λ w=>Fe v w)=univ.filter (λ w=>F0e v w\/ ∃f<k,Re f v w):=by
   ext w;simp only[mem_filter,mem_univ,true_and];exact hFeI v w
  rw[e1];exact_mod_cast a
 have hdegC: ∀v,(#{c | Fc v c}:ℝ)<= #{c | F0c v c}+
   ∑f∈range k,(#{c | Rc f v c}:ℝ):=by
  intro v
  have a:=QC (λ c=>F0c v c) (λ f c=>Rc f v c) k
  have e1:(univ.filter λ c=>Fc v c)=univ.filter (λ c=>F0c v c\/ ∃f<k,Rc f v c):=by
   ext w;simp only[mem_filter,mem_univ,true_and];exact hFcI v w
  rw[e1];exact_mod_cast a
 have hload: ∀v,(ZE S Re Rc k v:ℝ)= ∑f∈range k,(#{w | Re f v w}:ℝ)+
   ∑f∈range k,(#{c | Rc f v c}:ℝ):=by
  intro v;unfold ZE QM;push_cast;rw[sum_add_distrib]
 have hdegF: ∀v,(#{w | Fe v w}:ℝ)+ #{c | Fc v c}<=
   F0w v+ZE S Re Rc k v:=by
  intro v
  have:=H.QgY v
  unfold QM at this;push_cast at this
  have:=hdegE v;have:=hdegC v;have:=hload v
  linarith
 have hchiV: ∀v,F0w v+ZE S Re Rc k v<=Z9 S F0w Jc nF Re Rc k v:=by
  intro v;unfold Z9;have:(0:ℝ)<=J4 S Jc k nF v:=Nat.cast_nonneg _;linarith
 have hFd:S.Dg2 Fe Fc Qu QD:=by
  constructor
  ·intro v;have:=hdegF v;have:=hchiV v;have:=hI.cap v;linarith
  · intro c
    have a:=QC (λ v=>F0c v c) (λ f v=>Rc f v c) k
    have e2:(univ.filter λ v=>Fc v c)=univ.filter (λ v=>F0c v c\/ ∃f<k,Rc f v c):=by
     ext w;simp only[mem_filter,mem_univ,true_and];exact hFcI w c
    have c2:(#{v | Fc v c}:ℝ)<= #{v | F0c v c}+
      ∑f∈range k,(#{v | Rc f v c}:ℝ):=by
     rw[e2];exact_mod_cast a
    have c3:(Zz S Rc k c:ℝ)= ∑f∈range k,(#{v | Rc f v c}:ℝ):=by
     unfold Zz Qw;push_cast;rfl
    have c4:=hI.QfL c
    unfold ZY Qw at c4
    have:(0:ℝ)<=((L:ℝ)-1)/2*WJ S Jc k nF c:=by
     have:0<=((L:ℝ)-1)/2:=by linarith
     positivity
    unfold Qw at c3
    linarith
 have hsumV:=Qga hI hk.le hL1 (T0:= ∑v,F0w v) le_rfl
 have hsumV': ∑v,Z9 S F0w Jc nF Re Rc k v<=T:=hsumV.trans H.Qjb
 have hFt:((tot Fe:ℕ):ℝ)<=T:=by
  rw[QeB];push_cast;refine le_trans ?_ hsumV';refine sum_le_sum λ v _=> ?_;have:=hdegF v;have:=hchiV v;have:(0:ℝ)<= #{c | Fc v c}:=Nat.cast_nonneg _;linarith
 set Zv:Finset V:=univ.filter λ v=>ZM<Z9 S F0w Jc nF Re Rc k v with hZv
 set Zc:Finset (Fin S.Δ):=univ.filter λ c=>ZS<ZY S L F0c Jc nF Rc k c with hZc
 have hZv':(#Zv:ℝ)<=T/ZM:=Wh _ (QgF H.Qid k) H.QeF hsumV'
 have hsumC:=Qe3 hI hk.le hL1 hJu (T0c:=(#{p:V×Fin S.Δ | F0c p.1 p.2}:ℝ)) le_rfl
 have hZc':(#Zc:ℝ)<=TC/ZS:=Wh _ (QfC hL1 k) H.QcH (hsumC.trans H.Qjf)
 obtain⟨hs,hb,hm,hK,hJF0e,hJF0c,hHs⟩:=H.J k hk
 have hfcx: ∀x,2*(#{c | Fc x c}:ℝ)<=Qu+U:=by
  intro x;have h1:=hdegC x;have h2:=H.hfc x
  have hbal: ∀f<k,(#{c | Rc f x c}:ℝ)= #{w | Re f x w}:=by
   intro f hf;exact_mod_cast((hI.out f hf).2.1.1 x).symm
  have h3: ∑f∈range k,(#{c | Rc f x c}:ℝ)=
    ∑f∈range k,(#{w | Re f x w}:ℝ):=
   sum_congr rfl λ f hf=>hbal f (mem_range.1 hf)
  have h4:=hload x;have h5:=hchiV x;have h6:=hI.cap x;linarith
 have hC0:(#(Qr S (Jc k)):ℝ)+ ∑x∈Qr S (Jc k),((#{c | c∉S.P x}:ℝ)+
   #{c | Fc x c})+ #Zc<S.Δ:=by
  rw[sum_add_distrib]
  have hK':(#(Qr S (Jc k)):ℝ)<=K:=by exact_mod_cast hK
  have h1: ∑x∈Qr S (Jc k),(#{c | Fc x c}:ℝ)<=K*((Qu+U)/2):=by
   calc _<= ∑x∈Qr S (Jc k),(Qu+U)/2:=sum_le_sum λ x _=>by linarith[hfcx x]
    _= #(Qr S (Jc k))*((Qu+U)/2):=by rw[sum_const,nsmul_eq_mul]
    _<=K*((Qu+U)/2):=mul_le_mul_of_nonneg_right hK' (by linarith[H.hU])
  have:=H.c0
  linarith
 obtain⟨Rek,Rck,hout⟩:=T7 (Je k) (Jc k) hs hb hm hK Fe Fc hFsub hFd hFt Zv Zc hZv' hC0
 obtain⟨o1,o2,o3,o4,oX,o4d,oZ,oC,oT,oTc,o9,o10⟩:=hout
 refine⟨Rek,Rck, ?_⟩
 have hold: ∀f<k,(λ f=>if f=k then Rek else Re f) f=Re f:=by
  intro f hf;simp[show f≠k by omega]
 have hold': ∀f<k,(λ f=>if f=k then Rck else Rc f) f=Rc f:=by
  intro f hf;simp[show f≠k by omega]
 have hld: ∀v,(ZE S (λ f=>if f=k then Rek else Re f)
   (λ f=>if f=k then Rck else Rc f) (k+1) v:ℝ)=ZE S Re Rc k v+QM S Rek Rck v:=by
  intro v
  unfold ZE
  rw[sum_range_succ]
  simp only[if_true]
  push_cast
  congr 1
  exact_mod_cast sum_congr rfl λ f hf=>by
   simp[show f≠k by have:=mem_range.1 hf;omega]
 have hcld: ∀c,(Zz S (λ f=>if f=k then Rck else Rc f) (k+1) c:ℝ)=
   Zz S Rc k c+Qw S Rck c:=by
  intro c
  unfold Zz
  rw[sum_range_succ]
  simp only[if_true]
  push_cast
  congr 1
  exact_mod_cast sum_congr rfl λ f hf=>by
   simp[show f≠k by have:=mem_range.1 hf;omega]
 refine⟨?_, ?_, ?_, ?_, ?_, ?_⟩
 · intro f hf
   by_cases h:f=k
   ·subst h;simp only[if_true];exact⟨o1,o2,oT,oTc,o9,o10⟩
   ·simp only[h,if_false];exact(hI.out f (by omega))
 · intro f hf
   by_cases h:f=k
   · subst h;simp only[if_true]
     exact⟨λ u v hr hf0=>(o3 u v hr).2 ((hFeI u v).2 (Or.inl hf0)),
      λ v c hr hf0=>(o4 v c hr).2 ((hFcI v c).2 (Or.inl hf0))⟩
   ·simp only[h,if_false];exact(hI.Qfb f (by omega))
 · intro f hf
   by_cases h:f=k
   · subst h;simp only[if_true]
     exact⟨λ u v hr=>(o3 u v hr).1,λ v c hr=>(o4 v c hr).1⟩
   ·simp only[h,if_false];exact(hI.Qhs f (by omega))
 · intro f hf f' hf' hne
   by_cases h:f=k
   · subst h
     have h':f'≠f:=λ e=>hne e.symm
     simp only[if_true,h',if_false]
     have hf'k:f'<f:=by omega
     exact⟨λ u v hr hr'=>(o3 u v hr).2 ((hFeI u v).2 (Or.inr ⟨f',hf'k,hr'⟩)),
      λ v c hr hr'=>(o4 v c hr).2 ((hFcI v c).2 (Or.inr ⟨f',hf'k,hr'⟩))⟩
   · by_cases h':f'=k
     · subst h'
       simp only[if_true,h,if_false]
       have hfk:f<f':=by omega
       exact⟨λ u v hr hr'=>(o3 u v hr').2 ((hFeI u v).2 (Or.inr ⟨f,hfk,hr⟩)),
        λ v c hr hr'=>(o4 v c hr').2 ((hFcI v c).2 (Or.inr ⟨f,hfk,hr⟩))⟩
     ·simp only[h,h',if_false];exact hI.QhM f (by omega) f' (by omega) hne
 ·
  intro v;have e1:=QfT (S:=S) (Jc:=Jc) k hk v;have hc:=hI.cap v;unfold Z9 at hc⊢;rw[hld v];rw[e1] at hc;push_cast at hc;by_cases hX:v∈Qr S (Jc k)
  · rw[if_pos hX] at hc
    have:=oX v (by simpa[Qr] using hX)
    have h2:(QM S Rek Rck v:ℝ)<=2:=by exact_mod_cast this
    linarith
  · rw[if_neg hX] at hc
    by_cases hZ:v∈Zv
    · have:=oZ v hZ (λ c hc'=>hX (by simp[Qr];exact⟨c,hc'⟩))
      rw[this];push_cast;linarith
    · have hθ:Z9 S F0w Jc nF Re Rc k v<=ZM:=by
       simpa[hZv] using hZ
      unfold Z9 at hθ;rw[e1,if_neg hX] at hθ;push_cast at hθ;have h4:(QM S Rek Rck v:ℝ)<=4:=by exact_mod_cast o4d v
      have:=H.Qa9;linarith
 ·
  intro c;have e1:=Qe1 (S:=S) (Jc:=Jc) k hk c;have hc:=hI.QfL c;have Q9:0<=((L:ℝ)-1)/2:=by linarith
  unfold ZY at hc⊢;rw[hcld c];rw[e1] at hc;push_cast at hc;have hoc:=oC c;by_cases hZ:c∈Zc
  · rw[if_pos hZ] at hoc
    linarith
  · rw[if_neg hZ] at hoc
    have hθ:ZY S L F0c Jc nF Rc k c<=ZS:=by simpa[hZc] using hZ
    unfold ZY at hθ
    rw[e1] at hθ
    push_cast at hθ
    have:=H.Qbr
    linarith
lemma Qfr {T TC U Hs:ℝ} (H:Qd7 S L K Qu QD ZM ZS F0e F0c F0w Je Jc nF T TC U Hs)
  (T7:Qeo S L K Qu QD T (T/ZM))
  (h0V: ∀v,Z9 S F0w Jc nF (λ _ _ _=>False) (λ _ _ _=>False) 0 v<=Qu)
  (h0C: ∀c,ZY S L F0c Jc nF (λ _ _ _=>False) 0 c<=QD):
  ∃(Re:ℕ->V->V->Prop) (Rc:ℕ->V->Fin S.Δ->Prop),
   QaD S L Qu QD F0e F0c F0w Je Jc nF nF Re Rc:=by
 have key: ∀k≤nF,∃(Re:ℕ->V->V->Prop) (Rc:ℕ->V->Fin S.Δ->Prop),
   QaD S L Qu QD F0e F0c F0w Je Jc nF k Re Rc:=by
  intro k
  induction k with
  | zero=>
   intro _
   exact⟨λ _ _ _=>False,λ _ _ _=>False,
    ⟨λ f hf=>absurd hf (by omega),λ f hf=>absurd hf (by omega),
     λ f hf=>absurd hf (by omega),λ f hf=>absurd hf (by omega),h0V,h0C⟩⟩
  | succ k ih=>
   intro hk;obtain⟨Re,Rc,hI⟩:=ih (by omega)
   obtain⟨Rek,Rck,hI'⟩:=QhP H T7 (k:=k) (by omega) hI
   exact⟨_,_,hI'⟩
 exact key nF le_rfl
end Step
end E4
end T8
end
end Qa.Qd
end
section
namespace Qa.Qd
open Finset
open scoped Classical
noncomputable section
namespace T8
namespace E4
variable {V : Type} [Fintype V]
section Qdj
variable (S : Qb V)
def isV (e:V⊕Fin S.Δ):Prop:= ∃v,e=Sum.inl v
def WM (P:V->Prop) (e:V⊕Fin S.Δ):Prop:= ∃v,e=Sum.inl v/\P v
structure TPP (Fb:Finset (V⊕Fin S.Δ)) (Ub:Finset (FV V S.Δ×FV V S.Δ))
  (Lf:FV V S.Δ×FV V S.Δ->Prop) (BL UB nV nC pV pC:ℝ):Prop where
 lf1: ∀z,(#{z' | Lf (z,z')}:ℝ)<=BL
 lf2: ∀z,(#{z' | Lf (z',z)}:ℝ)<=BL
 load: ∀e:V⊕Fin S.Δ,(#(Ub.filter λ a=>e=el a.1\/e=el a.2):ℝ)<=UB
 fA:(#(Fb.filter λ e=>WM S S.Qs e):ℝ)<=nV
 fB:(#(Fb.filter λ e=>WM S S.QK e):ℝ)<=nV
 fC:(#(Fb.filter λ e=> ¬isV S e):ℝ)<=nC
 p1V: ∀z,S.Valid z->cls z≠1->pV<=(#{z' | S.Qe (z,z')}:ℝ)
 p1C: ∀z,S.Valid z->cls z=1->pC<=(#{z' | S.Qe (z,z')}:ℝ)
 p2V: ∀z t,S.Valid z->S.Valid t->cls t=(cls z+2) % 3->cls z≠1->
  pV<=(#{z' | S.Qe (z,z')/\S.Qe (z',t)}:ℝ)
 p2C: ∀z t,S.Valid z->S.Valid t->cls t=(cls z+2) % 3->cls z=1->
  pC<=(#{z' | S.Qe (z,z')/\S.Qe (z',t)}:ℝ)
 Qam:nV+5+2*BL+2*UB<pV
 Qa4:nC+5+2*BL+2*UB<pC
variable {S}
lemma Qep {Δ:ℕ} {a b:FV V Δ} (h1:el a=el b) (h2:cls a=cls b):a=b:=by
 rcases a with⟨u,(_ | _)⟩ | c<;>rcases b with⟨v,(_ | _)⟩ | d<;>simp_all[el,cls]
lemma QbE {z:FV V S.Δ} (h:cls z=2): ¬isV S (el z):=by
 rcases z with⟨u,(_ | _)⟩ | c<;>simp_all[cls,isV,el]
lemma pick (A:Finset (FV V S.Δ)) (hinj:Set.InjOn el (A:Set (FV V S.Δ)))
  (K:V⊕Fin S.Δ->Prop) (hK: ∀z∈A,K (el z)) (E0 Nu:Finset (V⊕Fin S.Δ))
  (Lfs:Finset (FV V S.Δ)) (h: #(E0.filter K)+ #Lfs+ #Nu< #A):
  ∃z'∈A,el z'∉E0/\z'∉Lfs/\el z'∉Nu:=by
 have h1: #(A.filter λ z=>el z∈E0)<= #(E0.filter K):=by
  refine card_le_card_of_injOn el ?_ (hinj.mono (by intro z hz;exact(mem_filter.1 hz).1))
  intro z hz;simp only[coe_filter,Set.mem_setOf_eq] at hz;simp only[coe_filter,Set.mem_setOf_eq];exact⟨hz.2,hK z hz.1⟩
 have h2: #(A.filter λ z=>el z∈Nu)<= #Nu:=by
  refine card_le_card_of_injOn el ?_ (hinj.mono (by intro z hz;exact(mem_filter.1 hz).1))
  intro z hz;simp only[coe_filter,Set.mem_setOf_eq] at hz;exact hz.2
 have hsub:A.filter (λ z=>el z∈E0\/z∈Lfs\/el z∈Nu)⊆
   (A.filter λ z=>el z∈E0)∪Lfs∪(A.filter λ z=>el z∈Nu):=by
  intro z hz
  simp only[mem_filter,mem_union] at hz⊢
  rcases hz.2 with h | h | h
  ·grind
  ·grind
  ·grind
 have h3:=(card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
 have hlt: #(A.filter (λ z=>el z∈E0\/z∈Lfs\/el z∈Nu))< #A:=by omega
 obtain⟨z,hzA,hz⟩:=Finset.exists_mem_notMem_of_card_lt_card hlt
 simp only[mem_filter,not_and,not_or] at hz
 exact⟨z,hzA,(hz hzA).1,(hz hzA).2.1,(hz hzA).2.2⟩
lemma QdS (z:FV V S.Δ):Set.InjOn el ((univ.filter λ z'=>S.Qe (z,z')):Set (FV V S.Δ)):=by
 intro a ha b hb h;simp only[coe_filter,mem_univ,true_and,Set.mem_setOf_eq] at ha hb;exact Qep h ((S.Q2 ha).1.trans (S.Q2 hb).1.symm)
variable {Fb : Finset (V ⊕ Fin S.Δ)} {Ub : Finset (FV V S.Δ × FV V S.Δ)}
 {Lf:FV V S.Δ×FV V S.Δ->Prop} {BL UB nV nC pV pC:ℝ}
lemma QdJ (K:V⊕Fin S.Δ->Prop) {n:ℝ} (hn:(#(Fb.filter K):ℝ)<=n)
  (t:FV V S.Δ) (zp:ℕ->FV V S.Δ) {j:ℕ} (hj:j<=3):
  (#((Fb∪{el t}∪(range (j+1)).image (λ i=>el (zp i))).filter K):ℝ)<=n+5:=by
 have h1: #((Fb∪{el t}∪(range (j+1)).image (λ i=>el (zp i))).filter K)<=
   #(Fb.filter K)+1+(j+1):=by
  rw[filter_union,filter_union]
  refine(card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _)) ?_)
  ·grind
  ·grind
 have h2:(#((Fb∪{el t}∪(range (j+1)).image (λ i=>el (zp i))).filter K):ℝ)<=
   #(Fb.filter K)+5:=by
  have: #((Fb∪{el t}∪(range (j+1)).image (λ i=>el (zp i))).filter K)<= #(Fb.filter K)+5:=by omega
  exact_mod_cast this
 linarith
lemma QaL (T:TPP S Fb Ub Lf BL UB nV nC pV pC) (z:FV V S.Δ):
  ∃(K:V⊕Fin S.Δ->Prop) (n p:ℝ),(#(Fb.filter K):ℝ)<=n/\n+5+2*BL+2*UB<p/\
   (∀z',S.Qe (z,z')->K (el z'))/\
   (S.Valid z->p<=(#{z' | S.Qe (z,z')}:ℝ))/\
   (∀t,S.Valid z->S.Valid t->cls t=(cls z+2) % 3->
    p<=(#{z' | S.Qe (z,z')/\S.Qe (z',t)}:ℝ)):=by
 by_cases h:cls z=1
 · refine⟨λ e=> ¬isV S e,nC,pC,by convert T.fC,T.Qa4, ?_,λ hv=>T.p1C z hv h,
    λ t hv ht hc=>T.p2C z t hv ht hc h⟩
   intro z' hz
   have:=(S.Q2 hz).1
   exact QbE (by rw[this,h])
 · by_cases h0:cls z=0
   · refine⟨λ e=>WM S S.QK e,nV,pV,T.fB,T.Qam, ?_,λ hv=>T.p1V z hv h,
      λ t hv ht hc=>T.p2V z t hv ht hc h⟩
     intro z' hz
     have h1:=(S.Q2 hz).1
     have h2:=(S.Q2 hz).2.2
     rw[h0] at h1
     rcases z' with⟨v,(_ | _)⟩ | k<;>simp[cls] at h1
     exact⟨v,rfl,h2⟩
   · refine⟨λ e=>WM S S.Qs e,nV,pV,T.fA,T.Qam, ?_,λ hv=>T.p1V z hv h,
      λ t hv ht hc=>T.p2V z t hv ht hc h⟩
     intro z' hz
     have h1:=(S.Q2 hz).1
     have h2:=(S.Q2 hz).2.2
     have h3:=Zm z
     have h4:cls z'=0:=by rw[h1];omega
     rcases z' with⟨v,(_ | _)⟩ | k<;>simp[cls] at h4
     exact⟨v,rfl,h2⟩
lemma QbR (T:TPP S Fb Ub Lf BL UB nV nC pV pC) (e0:V⊕Fin S.Δ):
  (#((Ub.filter λ a=>e0=el a.1\/e0=el a.2).image (Zt e0)):ℝ)<=UB:=
 (by exact_mod_cast QgO Ub e0:(#((Ub.filter λ a=>e0=el a.1\/e0=el a.2).image (Zt e0)):ℝ)<=_).trans
  (T.load e0)
lemma Qe2 (T:TPP S Fb Ub Lf BL UB nV nC pV pC) {zp:ℕ->FV V S.Δ} {s t:FV V S.Δ}
  (hz0:zp 0=s) {j:ℕ} (hj:j<=3) (hv:S.Valid (zp j)):
  ∃z',S.Qe (zp j,z')/\ ¬Lf (zp j,z')/\(∀a∈Ub,ep a≠ep (zp j,z'))/\el z'∉Fb/\
   el z'≠el t/\ ∀i≤j,el z'≠el (zp i):=by
 obtain⟨K,n,p,hn,hnum,hK,hp1,-⟩:=QaL T (zp j)
 set E0:Finset (V⊕Fin S.Δ):=Fb∪{el t}∪(range (j+1)).image (λ i=>el (zp i)) with hE0
 set Nu:=(Ub.filter λ a=>el (zp j)=el a.1\/el (zp j)=el a.2).image (Zt (el (zp j)))
 have hE:=QdJ K hn t zp hj
 have hNu:=QbR T (el (zp j))
 have hL:=T.lf1 (zp j)
 have hp:=hp1 hv
 have hlt: #(E0.filter K)+ #{z' | Lf (zp j,z')}+ #Nu<
   #{z' | S.Qe (zp j,z')}:=by
  have:((#(E0.filter K)+ #{z' | Lf (zp j,z')}+ #Nu:ℕ):ℝ)<
    #{z' | S.Qe (zp j,z')}:=by
   push_cast
   have:(0:ℝ)<=BL:=le_trans (Nat.cast_nonneg _) hL
   have:(0:ℝ)<=UB:=le_trans (Nat.cast_nonneg _) hNu
   linarith
  exact_mod_cast this
 obtain⟨z',hzA,hn1,hn2,hn3⟩:=pick _ (QdS (zp j)) K
  (λ z hz=>hK z (mem_filter.1 hz).2) E0 Nu _ hlt
 simp only[mem_filter,mem_univ,true_and] at hzA hn2
 refine⟨z',hzA,hn2, ?_, ?_, ?_, ?_⟩
 · intro a ha h
   apply hn3
   rw[mem_image]
   exact⟨a,mem_filter.2 ⟨ha,QaW h⟩,Qc5 h⟩
 ·grind
 ·grind
 ·grind
lemma QeE (T:TPP S Fb Ub Lf BL UB nV nC pV pC) {zp:ℕ->FV V S.Δ} {s t:FV V S.Δ}
  (hz0:zp 0=s) {j:ℕ} (hj:j<=3) (hv:S.Valid (zp j)) (ht:S.Valid t)
  (hc:cls t=(cls (zp j)+2) % 3):
  ∃z',S.Qe (zp j,z')/\ ¬Lf (zp j,z')/\(∀a∈Ub,ep a≠ep (zp j,z'))/\el z'∉Fb/\
   el z'≠el t/\(∀i≤j,el z'≠el (zp i))/\
   S.Qe (z',t)/\ ¬Lf (z',t)/\ ∀a∈Ub,ep a≠ep (z',t):=by
 obtain⟨K,n,p,hn,hnum,hK,-,hp2⟩:=QaL T (zp j)
 set E0:Finset (V⊕Fin S.Δ):=Fb∪{el t}∪(range (j+1)).image (λ i=>el (zp i)) with hE0
 set Nu:=(Ub.filter λ a=>el (zp j)=el a.1\/el (zp j)=el a.2).image (Zt (el (zp j)))
 set Nu2:=(Ub.filter λ a=>el t=el a.1\/el t=el a.2).image (Zt (el t))
 have hE:=QdJ K hn t zp hj
 have hNu:=QbR T (el (zp j))
 have hNu2:=QbR T (el t)
 have hL:=T.lf1 (zp j)
 have hL2:=T.lf2 t
 have hp:=hp2 t hv ht hc
 set Lfs:=(univ.filter λ z'=>Lf (zp j,z'))∪(univ.filter λ z'=>Lf (z',t))
 have hLfs:(#Lfs:ℝ)<=2*BL:=by
  have: #Lfs<= #{z' | Lf (zp j,z')}+ #{z' | Lf (z',t)}:=card_union_le _ _
  have:(#Lfs:ℝ)<= #{z' | Lf (zp j,z')}+ #{z' | Lf (z',t)}:=by
   exact_mod_cast this
  linarith
 have hNN:(#(Nu∪Nu2):ℝ)<=2*UB:=by
  have:(#(Nu∪Nu2):ℝ)<= #Nu+ #Nu2:=by exact_mod_cast card_union_le _ _
  linarith
 have hinj:Set.InjOn el ((univ.filter λ z'=>S.Qe (zp j,z')/\S.Qe (z',t)):Set (FV V S.Δ)):=
  (QdS (zp j)).mono (by intro z hz;simp only[coe_filter,mem_univ,true_and,Set.mem_setOf_eq] at hz⊢;exact hz.1)
 have hlt: #(E0.filter K)+ #Lfs+ #(Nu∪Nu2)<
   #{z' | S.Qe (zp j,z')/\S.Qe (z',t)}:=by
  have:((#(E0.filter K)+ #Lfs+ #(Nu∪Nu2):ℕ):ℝ)<
    #{z' | S.Qe (zp j,z')/\S.Qe (z',t)}:=by
   push_cast;linarith
  exact_mod_cast this
 obtain⟨z',hzA,hn1,hn2,hn3⟩:=pick _ hinj K (λ z hz=>hK z (mem_filter.1 hz).2.1) E0 _ Lfs hlt
 simp only[mem_filter,mem_univ,true_and,Lfs,mem_union,not_or] at hzA hn2
 simp only[mem_union,not_or] at hn3
 refine⟨z',hzA.1,hn2.1, ?_, ?_, ?_, ?_,hzA.2,hn2.2, ?_⟩
 · intro a ha h
   apply hn3.1
   rw[mem_image]
   exact⟨a,mem_filter.2 ⟨ha,QaW h⟩,Qc5 h⟩
 ·grind
 ·grind
 ·grind
 · intro a ha h
   apply hn3.2
   rw[mem_image]
   exact⟨a,mem_filter.2 ⟨ha,QaW (e':=el z') (by rw[h];unfold ep;exact Sym2.eq_swap)⟩,
    Qc5 (by rw[h];unfold ep;exact Sym2.eq_swap)⟩
lemma QgH (T:TPP S Fb Ub Lf BL UB nV nC pV pC) {s t:FV V S.Δ} (ht:S.Valid t):
  ∀(n j:ℕ) (zp:ℕ->FV V S.Δ),1<=n->j+n+1<=5->zp 0=s->S.Valid (zp j)->
   cls t=(cls (zp j)+n+1) % 3->QbL S Fb Ub Lf s t zp j->
   ∃z:ℕ->FV V S.Δ,(∀i≤j,z i=zp i)/\z (j+n+1)=t/\
    QbL S Fb Ub Lf s t z (j+n)/\S.Qe (z (j+n),t)/\ ¬Lf (z (j+n),t)/\
    ∀a∈Ub,ep a≠ep (z (j+n),t):=by
 intro n
 induction n with
 | zero=>intro j zp h;omega
 | succ n ih=>
  intro j zp _ hj hz0 hv hc hP;by_cases hn:n=0
  · subst hn
    obtain⟨z',h1,h2,h3,h4,h5,h6,h7,h8,h9⟩:=
     QeE T hz0 (by omega) hv ht (by simpa using hc)
    have hP1:=Qc0 hP hz0 z' h1 h2 h3 h4 h5 h6
    refine⟨λ i=>if i=j+2 then t else if i=j+1 then z' else zp i, ?_, ?_, ?_, ?_, ?_, ?_⟩
    ·grind
    ·simp
    · refine Qem (z:=λ i=>if i=j+1 then z' else zp i) ?_ hP1
      intro i hi
      simp only[show i≠j+2 by omega,if_false]
    ·grind
    ·grind
    ·grind
  · obtain⟨z',h1,h2,h3,h4,h5,h6⟩:=Qe2 T hz0 (t:=t) (by omega) hv
    have hP1:=Qc0 hP hz0 z' h1 h2 h3 h4 h5 h6
    have hcz:=(S.Q2 h1)
    obtain⟨z,hz1,hz2,hz3,hz4,hz5,hz6⟩:=ih (j+1) (λ i=>if i=j+1 then z' else zp i)
     (by omega) (by omega) (by simp[hz0]) (by simpa using hcz.2.2)
     (by simp only[if_true];omega) hP1
    refine⟨z, ?_, ?_, ?_, ?_, ?_, ?_⟩
    ·grind
    ·grind
    ·grind
    ·grind
    ·grind
    ·grind
lemma Qco (T:TPP S Fb Ub Lf BL UB nV nC pV pC) {s t:FV V S.Δ} (hs:S.Valid s) (ht:S.Valid t):
  ∃z:ℕ->FV V S.Δ,z 0=s/\z (ZV s t)=t/\
   (∀i<ZV s t,S.Qe (z i,z (i+1))/\ ¬Lf (z i,z (i+1))/\
    ∀a∈Ub,ep a≠ep (z i,z (i+1)))/\
   (∀i,0< i->i<ZV s t->el (z i)∉Fb/\el (z i)≠el s/\el (z i)≠el t)/\
   (∀i k,0< i->i<k->k<ZV s t->el (z i)≠el (z k)):=by
 have hs3:=Zm s
 have ht3:=Zm t
 obtain⟨z,hz1,hz2,hz3,hz4,hz5,hz6⟩:=QgH T ht (ZV s t-1) 0 (λ _=>s)
  (by unfold ZV;omega) (by unfold ZV;omega) rfl hs (by show cls t=(cls s+(ZV s t-1)+1) % 3;unfold ZV;omega)
  ⟨λ i hi=>by omega,λ i hi hij=>by omega,λ i k hi hik hk=>by omega⟩
 have e1:0+(ZV s t-1)+1=ZV s t:=by unfold ZV;omega
 rw[e1] at hz2
 obtain⟨hA,hB,hC⟩:=hz3
 refine⟨z,by simpa using hz1 0 le_rfl,hz2, ?_, ?_, ?_⟩
 · intro i hi
   by_cases h:i<ZV s t-1
   ·grind
   ·grind
 ·grind
 ·grind
end Qdj
section Qg9
variable (S : Qb V) {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable (c : Qg (FV V S.Δ) (S.Qc E C')) (ψ : Fin c.nW -> FV V S.Δ)
variable (zz : Fin c.nR -> ℕ -> FV V S.Δ) (ω : ℝ)
def Qt (v:V):ℝ:=(#{k | k∉S.P v}:ℝ)
def wt (r:Fin c.nR):ℝ:=(#{f:Fin c.nF | Sum.inr r∈c.mem f}:ℝ)
def om (e:V⊕Fin S.Δ):ℝ:=Sum.elim (λ _=>1) (λ _=>ω) e
def Qp (r:Fin c.nR) (e:V⊕Fin S.Δ):ℝ:=
 (if el (A2.es S c ψ r)=e then 1 else 0)+(if el (A2.et S c ψ r)=e then 1 else 0)
def Fx (e:V⊕Fin S.Δ):ℝ:=
 om S ω e* ∑x∈univ.filter (λ x:FV V S.Δ=>el x=e),(Zl S c x:ℝ)
def Q4 (k:ℕ) (e:V⊕Fin S.Δ):ℝ:=
 Fx S c ω e+ ∑r,(1+wt S c r*om S ω e)*Qp S c ψ r e+
  ∑p∈A2.Qk S c ψ zz k e,2*(1+wt S c p.1*om S ω e)
structure QaF (hstar cV cC:ℝ) (k:ℕ):Prop where
 base:A2.QN S c ψ zz (6*c.nR) k
 Qu: ∀v,Q4 S c ψ zz ω k (Sum.inl v)<=cV
 QD: ∀k',Q4 S c ψ zz ω k (Sum.inr k')<=cC
 restr: ∀r:Fin c.nR,r.val<k-> ∀i,0< i->i<A2.Ql S c ψ r-> ∀v,
  el (zz r i)=Sum.inl v->Qt S v<=hstar
variable {S c ψ zz ω}
lemma Qd4 (Q9:1<=ω) (e:V⊕Fin S.Δ):1<=om S ω e:=by
 rcases e with v | k<;>simp[om,Q9]
lemma QaH (Q9:1<=ω) (e:V⊕Fin S.Δ):0<=om S ω e:=le_trans zero_le_one (Qd4 Q9 e)
lemma ZP (r:Fin c.nR):0<=wt S c r:=Nat.cast_nonneg _
lemma Ww (r:Fin c.nR) (e:V⊕Fin S.Δ):0<=Qp S c ψ r e:=by
 unfold Qp;split_ifs<;>norm_num
lemma Qeh (Q9:1<=ω) (e:V⊕Fin S.Δ):0<=Fx S c ω e:=by
 unfold Fx;have:=QaH (S:=S) Q9 e;positivity
lemma QdG (Q9:1<=ω) (k:ℕ) (e:V⊕Fin S.Δ):0<=Q4 S c ψ zz ω k e:=by
 unfold Q4;have h1:=Qeh (c:=c) Q9 e
 have h2:0<= ∑r,(1+wt S c r*om S ω e)*Qp S c ψ r e:=
  sum_nonneg λ r _=>mul_nonneg (by have:=ZP (c:=c) r;have:=QaH (S:=S) Q9 e;positivity)
   (Ww r e)
 have h3:0<= ∑p∈A2.Qk S c ψ zz k e,2*(1+wt S c p.1*om S ω e):=
  sum_nonneg λ p _=>by have:=ZP (c:=c) p.1;have:=QaH (S:=S) Q9 e;positivity
 linarith
lemma Qaf (k:ℕ) (e:V⊕Fin S.Δ):(#(A2.Qk S c ψ zz k e):ℝ)<=6*c.nR:=by
 have: #(A2.Qk S c ψ zz k e)<=c.nR*6:=by
  refine(card_le_card (filter_subset _ _)).trans ?_;simp
 have:(#(A2.Qk S c ψ zz k e):ℝ)<=c.nR*6:=by exact_mod_cast this
 linarith
lemma QeU {Q:ℝ} {k:ℕ} (hI:A2.QN S c ψ zz Q k) (Q9:1<=ω) (hw: ∀r,1<=wt S c r)
  (e:V⊕Fin S.Δ):
  2*(#((A2.Ubk S c ψ zz k).filter λ a=>e=el a.1\/e=el a.2):ℝ)<=Q4 S c ψ zz ω k e:=by
 set FP:=A2.Qk S c ψ zz k e
 set St:Finset (Fin c.nR):=univ.filter λ r=>r.val<k/\el (A2.es S c ψ r)=e
 set En:Finset (Fin c.nR):=univ.filter λ r=>r.val<k/\el (A2.et S c ψ r)=e
 have hsub:((A2.Ubk S c ψ zz k).filter λ a=>e=el a.1\/e=el a.2)⊆
   (FP.image λ p=>(zz p.1 p.2,zz p.1 (p.2+1)))∪(FP.image λ p=>(zz p.1 (p.2-1),zz p.1 p.2))∪
   (St.image λ r=>(zz r 0,zz r 1))∪
   (En.image λ r=>(zz r (A2.Ql S c ψ r-1),zz r (A2.Ql S c ψ r))):=by
  intro a ha
  simp only[A2.Ubk,mem_filter,mem_biUnion,mem_image,mem_range,mem_univ,true_and] at ha
  obtain⟨⟨r,hr,i,hi,rfl⟩,h⟩:=ha
  have hl5:=A2.W6 (S:=S) (c:=c) (ψ:=ψ) r
  obtain⟨e0,eL⟩:=hI.Zf r hr
  simp only[mem_union,mem_image,FP,St,En,A2.Qk,mem_filter,mem_product,mem_univ,mem_range,
   true_and,Prod.exists]
  rcases h with h | h
  ·grind
  ·grind
 have hc:=(card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
  ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
   (Nat.add_le_add card_image_le card_image_le)) card_image_le)) card_image_le))
 have hc':(#((A2.Ubk S c ψ zz k).filter λ a=>e=el a.1\/e=el a.2):ℝ)<=
   2* #FP+ #St+ #En:=by
  have: #((A2.Ubk S c ψ zz k).filter λ a=>e=el a.1\/e=el a.2)<=2* #FP+ #St+ #En:=by omega
  exact_mod_cast this
 have hFP: ∑p∈FP,2*(1+wt S c p.1*om S ω e)>= ∑p∈FP,(4:ℝ):=
  sum_le_sum λ p _=>by
   have:=hw p.1;have:=Qd4 (S:=S) Q9 e;nlinarith
 rw[sum_const,nsmul_eq_mul] at hFP
 have hends:(#St:ℝ)+ #En<= ∑r,Qp S c ψ r e:=by
  unfold Qp;rw[sum_add_distrib];simp only[sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,mul_one]
  have h1: #St<= #{r:Fin c.nR | el (A2.es S c ψ r)=e}:=
   card_le_card (λ r hr=>by simp only[St,mem_filter,mem_univ,true_and] at hr⊢;exact hr.2)
  have h2: #En<= #{r:Fin c.nR | el (A2.et S c ψ r)=e}:=
   card_le_card (λ r hr=>by simp only[En,mem_filter,mem_univ,true_and] at hr⊢;exact hr.2)
  have h1':(#St:ℝ)<= #{r:Fin c.nR | el (A2.es S c ψ r)=e}:=by exact_mod_cast h1
  have h2':(#En:ℝ)<= #{r:Fin c.nR | el (A2.et S c ψ r)=e}:=by exact_mod_cast h2
  linarith
 have hends2:2* ∑r,Qp S c ψ r e<= ∑r,(1+wt S c r*om S ω e)*Qp S c ψ r e:=by
  rw[mul_sum];refine sum_le_sum λ r _=> ?_;have h1:=hw r;have h2:=Qd4 (S:=S) Q9 e;have h3:=Ww (S:=S) (c:=c) (ψ:=ψ) r e;have h4:2<=1+wt S c r*om S ω e:=by nlinarith
  exact mul_le_mul_of_nonneg_right h4 h3
 have hFx:=Qeh (c:=c) Q9 e
 unfold Q4
 linarith
lemma Wt {α β:Type} [Fintype β] (s:Finset α) (P:β->α->Prop) [∀b,DecidablePred (P b)]
  (hP: ∀a b b',P b a->P b' a->b=b') (h:α->ℝ) (hh: ∀a,0<=h a):
  ∑b,∑a∈s.filter (P b),h a<= ∑a∈s,h a:=by
 simp_rw [sum_filter]
 rw[sum_comm]
 refine sum_le_sum λ a _=> ?_
 by_cases hex: ∃b,P b a
 · obtain⟨b0,hb0⟩:=hex
   rw[Finset.sum_eq_single b0]
   ·simp[hb0]
   ·grind
   ·simp
 · push Not at hex
   simp only[hex,if_false,sum_const_zero];exact hh a
def FA (k:ℕ):Finset (Fin c.nR×ℕ):=
 ((univ:Finset (Fin c.nR))×ˢ range 6).filter λ p=>p.1.val<k/\0<p.2/\p.2<A2.Ql S c ψ p.1
lemma JP (k:ℕ) (e:V⊕Fin S.Δ):
  A2.Qk S c ψ zz k e=(FA (S:=S) (c:=c) (ψ:=ψ) k).filter λ p=>el (zz p.1 p.2)=e:=by
 ext p;simp only[A2.Qk,FA,mem_filter];tauto
lemma QeW (k:ℕ) (g:Fin c.nR->ℝ) (hg: ∀r,0<=g r):
  ∑p∈FA (S:=S) (c:=c) (ψ:=ψ) k,g p.1<=4* ∑r,g r:=by
 have hsub:FA (S:=S) (c:=c) (ψ:=ψ) k⊆(univ:Finset (Fin c.nR))×ˢ Finset.Icc 1 4:=by
  intro p hp;simp only[FA,mem_filter,mem_product,mem_univ,mem_range,true_and] at hp;have:=A2.W6 (S:=S) (c:=c) (ψ:=ψ) p.1;simp only[mem_product,mem_univ,Finset.mem_Icc,true_and];omega
 refine(sum_le_sum_of_subset_of_nonneg hsub (λ p _ _=>hg p.1)).trans (le_of_eq ?_)
 rw[sum_product]
 simp only[sum_const,Nat.card_Icc,nsmul_eq_mul]
 rw[mul_sum];push_cast;ring_nf
lemma Qcj (k:ℕ) (g:Fin c.nR->ℝ) (hg: ∀r,0<=g r):
  ∑p∈FA (S:=S) (c:=c) (ψ:=ψ) k,g p.1<= ∑r,((A2.Ql S c ψ r:ℝ)-1)*g r:=by
 rw[<-sum_fiberwise_of_maps_to (g:=Prod.fst) (t:=univ) (λ _ _=>mem_univ _)]
 refine sum_le_sum λ r _=> ?_
 have e: ∑p∈(FA (S:=S) (c:=c) (ψ:=ψ) k).filter (λ p=>p.1=r),g p.1=
   #((FA (S:=S) (c:=c) (ψ:=ψ) k).filter (λ p=>p.1=r))*g r:=by
  rw[<-nsmul_eq_mul,<-sum_const];exact sum_congr rfl λ p hp=>by rw[(mem_filter.1 hp).2]
 rw[e]
 have h1: #((FA (S:=S) (c:=c) (ψ:=ψ) k).filter (λ p=>p.1=r))<=A2.Ql S c ψ r-1:=by
  refine(card_le_card_of_injOn Prod.snd (t:=Finset.Ioo 0 (A2.Ql S c ψ r)) ?_ ?_).trans (by simp)
  · intro p hp
    simp only[FA,coe_filter,mem_filter,mem_product,mem_univ,mem_range,true_and,Set.mem_setOf_eq] at hp
    obtain⟨⟨-,-,h0,hl⟩,rfl⟩:=hp
    simp[h0,hl]
  · intro p hp q hq h
    simp only[coe_filter,mem_filter,Set.mem_setOf_eq] at hp hq
    exact Prod.ext (hp.2.trans hq.2.symm) h
 have h3:=A2.Jx (S:=S) (c:=c) (ψ:=ψ) r
 have h1':(#((FA (S:=S) (c:=c) (ψ:=ψ) k).filter (λ p=>p.1=r)):ℝ)<=(A2.Ql S c ψ r:ℝ)-1:=by
  have:((A2.Ql S c ψ r-1:ℕ):ℝ)=(A2.Ql S c ψ r:ℝ)-1:=by
   rw[Nat.cast_sub (by omega)];simp
  rw[<-this];exact_mod_cast h1
 exact mul_le_mul_of_nonneg_right h1' (hg r)
lemma QdC: ∑x:FV V S.Δ,(Zl S c x:ℝ)<=2*Fintype.card (DA (S.Qc E C')):=by
 unfold Zl
 have: ∑x:FV V S.Δ,#(univ.filter λ p:DA (S.Qc E C')=>p.1.1=x\/p.1.2=x)<=
   2*Fintype.card (DA (S.Qc E C')):=by
  simp_rw [card_filter]
  rw[sum_comm]
  calc ∑p:DA (S.Qc E C'),∑x:FV V S.Δ,(if p.1.1=x\/p.1.2=x then 1 else 0)
     <= ∑_p:DA (S.Qc E C'),2:=by
        refine sum_le_sum λ p _=> ?_;rw[<-card_filter];refine(card_le_card (t:={p.1.1,p.1.2}) ?_).trans card_le_two;intro x hx;simp only[mem_filter,mem_univ,true_and] at hx;simp only[mem_insert,mem_singleton];rcases hx with h | h<;>simp[h]
   _=2*Fintype.card (DA (S.Qc E C')):=by rw[sum_const,card_univ,smul_eq_mul,mul_comm]
 exact_mod_cast this
lemma Qbq:
  ∑k:Fin S.Δ,(Zl S c (Sum.inr k):ℝ)<=Fintype.card (DA (S.Qc E C')):=by
 unfold Zl
 have: ∑k:Fin S.Δ,#(univ.filter λ p:DA (S.Qc E C')=>p.1.1=Sum.inr k\/p.1.2=Sum.inr k)<=
   Fintype.card (DA (S.Qc E C')):=by
  simp_rw [card_filter]
  rw[sum_comm]
  calc ∑p:DA (S.Qc E C'),∑k:Fin S.Δ,(if p.1.1=Sum.inr k\/p.1.2=Sum.inr k then 1 else 0)
     <= ∑_p:DA (S.Qc E C'),1:=by
        refine sum_le_sum λ p _=> ?_;rw[<-card_filter];refine Finset.card_le_one.2 λ k hk k' hk'=> ?_;simp only[mem_filter,mem_univ,true_and] at hk hk';have ha:=A2.Q7 (S:=S) (E:=E) (C':=C') (p.2:S.lift E C' (p.1.1,p.1.2));obtain⟨⟨a,b⟩,hp⟩:=p;simp only at hk hk' ha;rcases hk with rfl | rfl<;>rcases hk' with h | h
        ·grind
        ·subst h;simp[Qb.Qe] at ha
        ·subst h;simp[Qb.Qe] at ha
        ·grind
   _=Fintype.card (DA (S.Qc E C')):=by simp
 exact_mod_cast this
lemma QaT (r:Fin c.nR) (g:β'->V⊕Fin S.Δ) (hg:Function.Injective g) [Fintype β']:
  ∑b:β',Qp S c ψ r (g b)<=2:=by
 unfold Qp
 rw[sum_add_distrib]
 have h1: ∀x:V⊕Fin S.Δ,∑b:β',(if x=g b then(1:ℝ) else 0)<=1:=by
  intro x;rw[<-sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have: #{b | x=g b}<=1:=
   Finset.card_le_one.2 λ b1 hb1 b2 hb2=>hg ((mem_filter.1 hb1).2.symm.trans (mem_filter.1 hb2).2)
  exact_mod_cast this
 have:=h1 (el (A2.es S c ψ r));have:=h1 (el (A2.et S c ψ r))
 linarith
lemma Qe8 (k:ℕ):
  ∑v,Q4 S c ψ zz ω k (Sum.inl v)<=2*Fintype.card (DA (S.Qc E C'))+
   ∑r,2*(A2.Ql S c ψ r:ℝ)*(1+wt S c r):=by
 unfold Q4
 simp only[om,Sum.elim_inl,mul_one,one_mul]
 rw[sum_add_distrib,sum_add_distrib]
 have ha: ∑v,Fx S c ω (Sum.inl v)<=2*Fintype.card (DA (S.Qc E C')):=by
  unfold Fx;simp only[om,Sum.elim_inl,one_mul]
  exact(Wt (univ:Finset (FV V S.Δ)) (λ v x=>el x=Sum.inl v)
   (λ a b b' h1 h2=>Sum.inl_injective (h1.symm.trans h2))
   (λ x=>(Zl S c x:ℝ)) (λ _=>Nat.cast_nonneg _)).trans QdC
 have hb: ∑v,∑r,(1+wt S c r)*Qp S c ψ r (Sum.inl v)<= ∑r,(1+wt S c r)*2:=by
  rw[sum_comm];refine sum_le_sum λ r _=> ?_;rw[<-mul_sum];exact mul_le_mul_of_nonneg_left (QaT r Sum.inl Sum.inl_injective) (by have:=ZP (S:=S) (c:=c) r;linarith)
 have hc: ∑v,∑p∈A2.Qk S c ψ zz k (Sum.inl v),2*(1+wt S c p.1)<=
   ∑r,((A2.Ql S c ψ r:ℝ)-1)*(2*(1+wt S c r)):=by
  simp_rw [JP]
  refine(Wt (FA (S:=S) (c:=c) (ψ:=ψ) k) (λ v p=>el (zz p.1 p.2)=Sum.inl v)
   (λ a b b' h1 h2=>Sum.inl_injective (h1.symm.trans h2)) (λ p=>2*(1+wt S c p.1))
   (λ p=>by have:=ZP (S:=S) (c:=c) p.1;linarith)).trans ?_
  exact Qcj k (λ r=>2*(1+wt S c r)) (λ r=>by have:=ZP (S:=S) (c:=c) r;linarith)
 have e: ∑r,(1+wt S c r)*2+ ∑r,((A2.Ql S c ψ r:ℝ)-1)*(2*(1+wt S c r))=
   ∑r,2*(A2.Ql S c ψ r:ℝ)*(1+wt S c r):=by
  rw[<-sum_add_distrib];exact sum_congr rfl λ r _=>by ring
 linarith
lemma Qdr {Q:ℝ} {k:ℕ} (hI:A2.QN S c ψ zz Q k) {r:Fin c.nR} (hr:r.val<k):
  ∀i≤A2.Ql S c ψ r,cls (zz r i)=(cls (A2.es S c ψ r)+i) % 3:=by
 intro i
 induction i with
 | zero=>intro _;rw[(hI.Zf r hr).1];have:=Zm (A2.es S c ψ r);omega
 | succ i ih=>
  intro hi;have h1:=(S.Q2 (hI.arcs r hr i (by omega)).1).1
  rw[h1,ih (by omega)];omega
lemma Qe0 (cs ct:ℕ) (hs:cs<3) (ht:ct<3):
  (if cs=2 then 1 else 0)+(if ct=2 then 1 else 0)+
   2* #((range 6).filter (λ i=>0< i/\i<3+(ct+3-cs) % 3/\(cs+i) % 3=2))<=
    3+(ct+3-cs) % 3:=by
 interval_cases cs<;>interval_cases ct<;>decide
lemma QaS (x:FV V S.Δ): ∑k:Fin S.Δ,(if el x=Sum.inr k then(1:ℝ) else 0)<=
  if cls x=2 then 1 else 0:=by
 rcases x with⟨u,b⟩ | k0
 · have: ∀k:Fin S.Δ,el (Sum.inl (u,b):FV V S.Δ)≠Sum.inr k:=by intro k;simp[el]
   simp only[this,if_false,sum_const_zero];split_ifs<;>norm_num
 · simp only[el,Sum.inr.injEq,cls,if_true]
   rw[Finset.sum_ite_eq];simp
lemma QeO {Q:ℝ} {k:ℕ} (hI:A2.QN S c ψ zz Q k) (Q9:1<=ω):
  ∑c',Q4 S c ψ zz ω k (Sum.inr c')<=ω*Fintype.card (DA (S.Qc E C'))+
   ∑r,(A2.Ql S c ψ r:ℝ)*(1+wt S c r*ω):=by
 unfold Q4
 simp only[om,Sum.elim_inr]
 rw[sum_add_distrib,sum_add_distrib]
 have ha: ∑c',Fx S c ω (Sum.inr c')<=ω*Fintype.card (DA (S.Qc E C')):=by
  unfold Fx;simp only[om,Sum.elim_inr];rw[<-mul_sum];refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (Qbq (c:=c))) (by linarith)
  refine sum_congr rfl λ c' _=> ?_
  have:(univ.filter λ x:FV V S.Δ=>el x=Sum.inr c')={Sum.inr c'}:=by
   ext x;rcases x with⟨u,b⟩ | k0<;>simp[el,eq_comm]
  rw[this,sum_singleton]
 set FAc:=(FA (S:=S) (c:=c) (ψ:=ψ) k).filter λ p=>cls (zz p.1 p.2)=2 with hFAcdef
 have hfree: ∑c',∑p∈A2.Qk S c ψ zz k (Sum.inr c'),2*(1+wt S c p.1*ω)<=
   ∑p∈FAc,2*(1+wt S c p.1*ω):=by
  have e: ∀c',A2.Qk S c ψ zz k (Sum.inr c')=FAc.filter λ p=>el (zz p.1 p.2)=Sum.inr c':=by
   intro c';rw[JP,hFAcdef,filter_filter];congr 1;ext p;constructor
   ·intro h;refine⟨?_,h⟩;rcases hz:zz p.1 p.2 with⟨u,b⟩ | k0<;>rw[hz] at h<;>simp_all[el,cls]
   ·grind
  simp_rw [e]
  exact Wt FAc (λ c' p=>el (zz p.1 p.2)=Sum.inr c')
   (λ a b b' h1 h2=>Sum.inr_injective (h1.symm.trans h2)) _
   (λ p=>by have:=ZP (S:=S) (c:=c) p.1;nlinarith)
 have hFAc: ∑p∈FAc,2*(1+wt S c p.1*ω)=
   ∑r,2*(1+wt S c r*ω)* #(FAc.filter λ p=>p.1=r):=by
  rw[<-sum_fiberwise_of_maps_to (g:=Prod.fst) (t:=univ) (λ _ _=>mem_univ _)]
  refine sum_congr rfl λ r _=> ?_
  rw[mul_comm,<-nsmul_eq_mul,<-sum_const]
  exact sum_congr rfl λ p hp=>by rw[(mem_filter.1 hp).2]
 have hends: ∑c',∑r,(1+wt S c r*ω)*Qp S c ψ r (Sum.inr c')<=
   ∑r,(1+wt S c r*ω)*((if cls (A2.es S c ψ r)=2 then 1 else 0)+
    (if cls (A2.et S c ψ r)=2 then 1 else 0)):=by
  rw[sum_comm]
  refine sum_le_sum λ r _=> ?_
  rw[<-mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by have:=ZP (S:=S) (c:=c) r;nlinarith)
  unfold Qp
  rw[sum_add_distrib]
  exact add_le_add (QaS _) (QaS _)
 have hper: ∀r:Fin c.nR,(1+wt S c r*ω)*((if cls (A2.es S c ψ r)=2 then 1 else 0)+
    (if cls (A2.et S c ψ r)=2 then 1 else 0))+2*(1+wt S c r*ω)* #(FAc.filter λ p=>p.1=r)<=
   (A2.Ql S c ψ r:ℝ)*(1+wt S c r*ω):=by
  intro r
  have hw0:0<=1+wt S c r*ω:=by have:=ZP (S:=S) (c:=c) r;nlinarith
  have hcs:=Zm (A2.es S c ψ r)
  have hct:=Zm (A2.et S c ψ r)
  have key:((if cls (A2.es S c ψ r)=2 then 1 else 0)+(if cls (A2.et S c ψ r)=2 then 1 else 0)+
    2* #(FAc.filter λ p=>p.1=r):ℕ)<=A2.Ql S c ψ r:=by
   have hell:A2.Ql S c ψ r=3+(cls (A2.et S c ψ r)+3-cls (A2.es S c ψ r)) % 3:=rfl
   by_cases hr:r.val<k
   · have hle: #(FAc.filter λ p=>p.1=r)<= #((range 6).filter (λ i=>0< i/\
       i<3+(cls (A2.et S c ψ r)+3-cls (A2.es S c ψ r)) % 3/\(cls (A2.es S c ψ r)+i) % 3=2)):=by
      refine card_le_card_of_injOn Prod.snd ?_ ?_
      · intro p hp
        simp only[FAc,FA,coe_filter,mem_filter,mem_product,mem_univ,mem_range,true_and,
         Set.mem_setOf_eq] at hp
        obtain⟨⟨⟨h6,-,h0,hl⟩,hc⟩,rfl⟩:=hp
        simp only[coe_filter,mem_range,Set.mem_setOf_eq]
        have hl':p.2<3+(cls (A2.et S c ψ p.1)+3-cls (A2.es S c ψ p.1)) % 3:=hl
        refine⟨h6,h0,hl', ?_⟩
        rw[<-Qdr hI hr p.2 hl.le];exact hc
      · intro p hp q hq h
        simp only[FAc,coe_filter,mem_filter,Set.mem_setOf_eq] at hp hq
        exact Prod.ext (hp.2.trans hq.2.symm) h
     have:=Qe0 _ _ hcs hct
     rw[hell];omega
   · have:FAc.filter (λ p=>p.1=r)=∅:=by
      ext p;simp only[FAc,FA,mem_filter,mem_product,notMem_empty,iff_false];rintro⟨⟨⟨-,hp1,-⟩,-⟩,rfl⟩;exact hr hp1
     rw[this];simp only[card_empty,mul_zero,add_zero];rw[hell];split_ifs<;>omega
  have key':((if cls (A2.es S c ψ r)=2 then(1:ℝ) else 0)+(if cls (A2.et S c ψ r)=2 then 1 else 0)+
    2* #(FAc.filter λ p=>p.1=r):ℝ)<=A2.Ql S c ψ r:=by
   have:=(Nat.cast_le (α:=ℝ)).2 key
   push_cast at this
   convert this using 2<;>split_ifs<;>simp
  nlinarith
 have hsum:=sum_le_sum λ r (_:r∈univ)=>hper r
 rw[sum_add_distrib] at hsum
 linarith
end Qg9
section Qh5
variable {S : Qb V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : Qg (FV V S.Δ) (S.Qc E C')} {ψ : Fin c.nW -> FV V S.Δ}
variable {zz : Fin c.nR -> ℕ -> FV V S.Δ} {ω : ℝ}
def QaY (c:Qg (FV V S.Δ) (S.Qc E C')) (BX:ℝ):Prop:=
 ∀x:FV V S.Δ,(#(univ.filter λ a:DA (S.Qc E C')⊕Fin c.nR=>c.src a=Sum.inl x):ℝ)+
  #(univ.filter λ a:DA (S.Qc E C')⊕Fin c.nR=>c.tgt a=Sum.inl x)<=BX
lemma Qii {BX:ℝ} (ZA:QaY c BX) (z:FV V S.Δ):
  (#{z' | S.lift E C' (z,z')}:ℝ)<=BX:=by
 refine le_trans ?_ (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) (ZA z))
 have h1: #{z' | S.lift E C' (z,z')}<=
   #(univ.filter λ a:DA (S.Qc E C')⊕Fin c.nR=>c.src a=Sum.inl z):=by
  apply Finset.card_le_card_of_surjOn (λ a:DA (S.Qc E C')⊕Fin c.nR=>
   match a with | Sum.inl p=>p.1.2 | Sum.inr _=>z)
  intro z' hz'
  simp only[Finset.mem_coe,mem_filter,mem_univ,true_and] at hz'
  refine⟨Sum.inl ⟨(z,z'),hz'⟩, ?_,rfl⟩
  exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_univ _,rfl⟩)
 exact_mod_cast h1
lemma Qhk {BX:ℝ} (ZA:QaY c BX) (z:FV V S.Δ):
  (#{z' | S.lift E C' (z',z)}:ℝ)<=BX:=by
 refine le_trans ?_ (le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) (ZA z))
 have h1: #{z' | S.lift E C' (z',z)}<=
   #(univ.filter λ a:DA (S.Qc E C')⊕Fin c.nR=>c.tgt a=Sum.inl z):=by
  apply Finset.card_le_card_of_surjOn (λ a:DA (S.Qc E C')⊕Fin c.nR=>
   match a with | Sum.inl p=>p.1.1 | Sum.inr _=>z)
  intro z' hz'
  simp only[Finset.mem_coe,mem_filter,mem_univ,true_and] at hz'
  refine⟨Sum.inl ⟨(z',z),hz'⟩, ?_,rfl⟩
  exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_univ _,rfl⟩)
 exact_mod_cast h1
structure Qer (S:Qb V) (pV pC:ℝ):Prop where
 p1V: ∀z,S.Valid z->cls z≠1->pV<=(#{z' | S.Qe (z,z')}:ℝ)
 p1C: ∀z,S.Valid z->cls z=1->pC<=(#{z' | S.Qe (z,z')}:ℝ)
 p2V: ∀z t,S.Valid z->S.Valid t->cls t=(cls z+2) % 3->cls z≠1->
  pV<=(#{z' | S.Qe (z,z')/\S.Qe (z',t)}:ℝ)
 p2C: ∀z t,S.Valid z->S.Valid t->cls t=(cls z+2) % 3->cls z=1->
  pC<=(#{z' | S.Qe (z,z')/\S.Qe (z',t)}:ℝ)
structure Qei (μ:ℕ) (ω hstar cV cC pV pC BX SV SC Mb:ℝ):Prop where
 Q9:1<=ω
 ZM:0<cV-2*(1+μ)
 ZS:0<cC-2*(1+μ*ω)
 Qam:(SV/(cV-2*(1+μ))+Mb+21*μ)+5+2*BX+2*(max cV cC/2)<pV
 Qa4:(SC/(cC-2*(1+μ*ω))+21*μ)+5+2*BX+2*(max cV cC/2)<pC
lemma WH {α:Type} [DecidableEq α] (A B C D F:Finset α) (K:α->Prop) [DecidablePred K]:
  #((A∪B∪C∪D∪F).filter K)<= #(A.filter K)+ #(B.filter K)+ #(C.filter K)+ #D+ #F:=by
 simp only[filter_union]
 have h1:=card_union_le (A.filter K∪B.filter K∪C.filter K∪D.filter K) (F.filter K)
 have h2:=card_union_le (A.filter K∪B.filter K∪C.filter K) (D.filter K)
 have h3:=card_union_le (A.filter K∪B.filter K) (C.filter K)
 have h4:=card_union_le (A.filter K) (B.filter K)
 have h5:=card_le_card (filter_subset K D)
 have h6:=card_le_card (filter_subset K F)
 omega
lemma QbT {α:Type} [DecidableEq α] (s:Finset α) (a:α) (f:α->ℝ) (hf: ∀x,0<=f x):
  ∑x∈insert a s,f x<= ∑x∈s,f x+f a:=by
 by_cases h:a∈s
 ·grind
 ·grind
set_option maxHeartbeats 2000000 in
lemma Qil {μ:ℕ} {m:ℕ} {β C:ℝ} {hstar cV cC pV pC BX SV SC Mb:ℝ}
  (hG:c.Qn μ m β C) (hψ:Qb.ZW S c ψ)
  (hvalid: ∀r:Fin c.nR,S.Valid (A2.es S c ψ r)/\S.Valid (A2.et S c ψ r))
  (ZA:QaY c BX) (hw: ∀r,1<=wt S c r) (hP:Qer S pV pC) (hN:Qei μ ω hstar cV cC pV pC BX SV SC Mb)
  (hMA:(#{v | S.Qs v/\hstar<Qt S v}:ℝ)<=Mb)
  (hMB:(#{v | S.QK v/\hstar<Qt S v}:ℝ)<=Mb)
  (hSV: ∀(zz':Fin c.nR->ℕ->FV V S.Δ) k,A2.QN S c ψ zz' (6*c.nR) k->
   ∑v,Q4 S c ψ zz' ω k (Sum.inl v)<=SV)
  (hSC: ∀(zz':Fin c.nR->ℕ->FV V S.Δ) k,A2.QN S c ψ zz' (6*c.nR) k->
   ∑c',Q4 S c ψ zz' ω k (Sum.inr c')<=SC)
  {k:ℕ} (hk:k<c.nR) (hI:QaF S c ψ zz ω hstar cV cC k):
  ∃zz':Fin c.nR->ℕ->FV V S.Δ,QaF S c ψ zz' ω hstar cV cC (k+1):=by
 have Q9:=hN.Q9
 set r:Fin c.nR:=⟨k,hk⟩ with hr
 set ZM:=cV-2*(1+(μ:ℝ)) with hθV
 set ZS:=cC-2*(1+(μ:ℝ)*ω) with hθC
 have hθV0:0<ZM:=hN.ZM
 have hθC0:0<ZS:=hN.ZS
 have hwμ: ∀r,wt S c r<=μ:=λ r=>by
  unfold wt;exact_mod_cast A2.Ji hG r
 set SVs:Finset V:=univ.filter λ v=>ZM<Q4 S c ψ zz ω k (Sum.inl v) with hSVs
 set SCs:Finset (Fin S.Δ):=univ.filter λ c'=>ZS<Q4 S c ψ zz ω k (Sum.inr c') with hSCs
 set Ms:Finset V:=univ.filter λ v=>hstar<Qt S v with hMs
 set AvoidTr:Finset (V⊕Fin S.Δ):=
  (univ.filter λ r':Fin c.nR=>r'.val<k/\A2.Mates S c r r').biUnion
   (λ r'=>(range (A2.Ql S c ψ r'+1)).image λ j=>el (zz r' j)) with hAT
 set Fb:Finset (V⊕Fin S.Δ):=SVs.image Sum.inl∪SCs.image Sum.inr∪Ms.image Sum.inl∪AvoidTr∪
  A2.WX S c ψ r with hFb
 have hATcard: #AvoidTr<=18*μ:=by
  refine card_biUnion_le.trans ?_
  calc ∑r'∈univ.filter (λ r':Fin c.nR=>r'.val<k/\A2.Mates S c r r'),
        #((range (A2.Ql S c ψ r'+1)).image λ j=>el (zz r' j))
     <= ∑r'∈univ.filter (λ r':Fin c.nR=>r'.val<k/\A2.Mates S c r r'),6:=by
        apply sum_le_sum;intro r' _;refine card_image_le.trans ?_;have:=A2.W6 (S:=S) (c:=c) (ψ:=ψ) r';simp;omega
   _= #{r':Fin c.nR | r'.val<k/\A2.Mates S c r r'}*6:=by simp
   _<=(3*μ)*6:=by
        apply Nat.mul_le_mul_right
        exact(card_le_card (by intro x hx;simp only[mem_filter,mem_univ,true_and] at hx⊢;exact hx.2)).trans
         (A2.Qck hG r)
   _=18*μ:=by ring
 have hME:=A2.Qcm (S:=S) (c:=c) (ψ:=ψ) hG r
 have hSVc:(#SVs:ℝ)<=SV/ZM:=
  Wh (λ v=>Q4 S c ψ zz ω k (Sum.inl v)) (λ v=>QdG Q9 k _) hθV0 (hSV zz k hI.base)
 have hSCc:(#SCs:ℝ)<=SC/ZS:=
  Wh (λ c'=>Q4 S c ψ zz ω k (Sum.inr c')) (λ c'=>QdG Q9 k _) hθC0 (hSC zz k hI.base)
 have hfK: ∀P:V->Prop,(#{v | P v/\hstar<Qt S v}:ℝ)<=Mb->
   (#(Fb.filter λ e=>WM S P e):ℝ)<=SV/ZM+Mb+21*μ:=by
  intro P hMP
  have h1:=WH (SVs.image Sum.inl) (SCs.image Sum.inr) (Ms.image Sum.inl) AvoidTr
   (A2.WX S c ψ r) (λ e=>WM S P e)
  have h2: #((SCs.image Sum.inr).filter λ e=>WM S P e)=0:=by
   rw[card_eq_zero,filter_eq_empty_iff];intro e he;simp only[mem_image] at he;obtain⟨c',-,rfl⟩:=he;rintro⟨v,hv,-⟩;exact Sum.inr_ne_inl hv
  have h3: #((SVs.image Sum.inl).filter λ e=>WM S P e)<= #SVs:=
   (card_le_card (filter_subset _ _)).trans card_image_le
  have h4: #((Ms.image Sum.inl).filter λ e=>WM S P e)<= #{v | P v/\hstar<Qt S v}:=by
   refine(card_le_card ?_).trans (card_image_le (s:=univ.filter λ v=>P v/\hstar<Qt S v) (f:=Sum.inl));intro e he;rw[mem_filter] at he;obtain⟨hm,w,hw,hwP⟩:=he;rw[mem_image] at hm;obtain⟨v,hv,rfl⟩:=hm;have hvw:v=w:=Sum.inl_injective hw;subst hvw;rw[hMs,mem_filter] at hv;exact mem_image.2 ⟨v,mem_filter.2 ⟨mem_univ _,hwP,hv.2⟩,rfl⟩
  have h5: #(Fb.filter λ e=>WM S P e)<= #SVs+ #{v | P v/\hstar<Qt S v}+18*μ+3*μ:=by
   have h6: #((SVs.image Sum.inl∪SCs.image Sum.inr∪Ms.image Sum.inl∪AvoidTr∪
     A2.WX S c ψ r).filter λ e=>WM S P e)<=
     #SVs+ #{v | P v/\hstar<Qt S v}+18*μ+3*μ:=by omega
   rw[hFb];convert h6 using 3
  have h5':(#(Fb.filter λ e=>WM S P e):ℝ)<=
    #SVs+ #{v | P v/\hstar<Qt S v}+18*μ+3*μ:=by exact_mod_cast h5
  linarith
 have hfC:(#(Fb.filter λ e=> ¬isV S e):ℝ)<=SC/ZS+21*μ:=by
  have h1:=WH (SVs.image Sum.inl) (SCs.image Sum.inr) (Ms.image Sum.inl) AvoidTr
   (A2.WX S c ψ r) (λ e=> ¬isV S e)
  have h2: #((SVs.image Sum.inl).filter λ e=> ¬isV S e)=0:=by
   rw[card_eq_zero,filter_eq_empty_iff];intro e he;simp only[mem_image] at he;obtain⟨v,-,rfl⟩:=he;exact λ h=>h ⟨v,rfl⟩
  have h2': #((Ms.image Sum.inl).filter λ e=> ¬isV S e)=0:=by
   rw[card_eq_zero,filter_eq_empty_iff];intro e he;simp only[mem_image] at he;obtain⟨v,-,rfl⟩:=he;exact λ h=>h ⟨v,rfl⟩
  have h3: #((SCs.image Sum.inr).filter λ e=> ¬isV S e)<= #SCs:=
   (card_le_card (filter_subset _ _)).trans card_image_le
  have h5: #(Fb.filter λ e=> ¬isV S e)<= #SCs+18*μ+3*μ:=by grind
  have h5':(#(Fb.filter λ e=> ¬isV S e):ℝ)<= #SCs+18*μ+3*μ:=by exact_mod_cast h5
  linarith
 have hcapmax: ∀e:V⊕Fin S.Δ,Q4 S c ψ zz ω k e<=max cV cC:=by
  intro e;rcases e with v | c'
  ·exact(hI.Qu v).trans (le_max_left _ _)
  ·exact(hI.QD c').trans (le_max_right _ _)
 have hT:TPP S Fb (A2.Ubk S c ψ zz k) (S.lift E C') BX (max cV cC/2)
   (SV/ZM+Mb+21*μ) (SC/ZS+21*μ) pV pC:=
  ⟨Qii ZA,Qhk ZA,λ e=>by
   have:=QeU hI.base Q9 hw e;have:=hcapmax e;linarith,
   hfK _ hMA,hfK _ hMB,hfC,hP.p1V,hP.p1C,hP.p2V,hP.p2C,hN.Qam,hN.Qa4⟩
 obtain⟨z,hz0,hzl,hzA,hzF,hzD⟩:=Qco hT (hvalid r).1 (hvalid r).2
 refine⟨Function.update zz r z, ?_⟩
 have hold: ∀r':Fin c.nR,r'.val<k->Function.update zz r z r'=zz r':=by
  intro r' h;exact Function.update_of_ne (λ e=>by rw[e] at h;simp[hr] at h) _ _
 have hnewr:Function.update zz r z r=z:=Function.update_self _ _ _
 have hell:A2.Ql S c ψ r=ZV (A2.es S c ψ r) (A2.et S c ψ r):=rfl
 have hreq: ∀r':Fin c.nR,¬r'.val<k->r'.val<k+1->r'=r:=by
  intro r' h1 h2;exact Fin.ext (by simp[hr];omega)
 have hI0:=hI.base
 have hfp: ∀e,∑p∈A2.Qk S c ψ (Function.update zz r z) (k+1) e,2*(1+wt S c p.1*om S ω e)<=
   ∑p∈A2.Qk S c ψ zz k e,2*(1+wt S c p.1*om S ω e)+
    (if ∃i,0< i/\i<A2.Ql S c ψ r/\el (z i)=e then 2*(1+wt S c r*om S ω e) else 0):=by
  intro e
  have hsub: ∀p∈A2.Qk S c ψ (Function.update zz r z) (k+1) e,
    p∈A2.Qk S c ψ zz k e\/(p.1=r/\0<p.2/\p.2<A2.Ql S c ψ r/\el (z p.2)=e):=by
   intro p hp
   simp only[A2.Qk,mem_filter,mem_product,mem_univ,mem_range,true_and] at hp⊢
   obtain⟨hp0,hp1,hp2,hp3,hp4⟩:=hp
   by_cases h:p.1.val<k
   · left
     rw[hold p.1 h] at hp4
     exact⟨hp0,h,hp2,hp3,hp4⟩
   · right
     have e1:=hreq p.1 h hp1
     rw[e1] at hp3 hp4⊢
     rw[hnewr] at hp4
     exact⟨rfl,hp2,hp3,hp4⟩
  have hg: ∀p:Fin c.nR×ℕ,0<=2*(1+wt S c p.1*om S ω e):=λ p=>by
   have:=ZP (S:=S) (c:=c) p.1;have:=QaH (S:=S) Q9 e;positivity
  by_cases hnew: ∃i,0< i/\i<A2.Ql S c ψ r/\el (z i)=e
  · rw[if_pos hnew]
    obtain⟨i0,hi0,hi0l,hi0e⟩:=hnew
    have hsub2:A2.Qk S c ψ (Function.update zz r z) (k+1) e⊆
      insert (r,i0) (A2.Qk S c ψ zz k e):=by
     intro p hp
     rcases hsub p hp with h | ⟨h1,h2,h3,h4⟩
     ·grind
     ·grind
    refine(sum_le_sum_of_subset_of_nonneg hsub2 (λ p _ _=>hg p)).trans ?_
    exact QbT (A2.Qk S c ψ zz k e) (r,i0) (λ p=>2*(1+wt S c p.1*om S ω e)) hg
  · rw[if_neg hnew,add_zero]
    have hsub2:A2.Qk S c ψ (Function.update zz r z) (k+1) e⊆A2.Qk S c ψ zz k e:=by grind
    exact sum_le_sum_of_subset_of_nonneg hsub2 (λ p _ _=>hg p)
 have hchi: ∀e,Q4 S c ψ (Function.update zz r z) ω (k+1) e<=Q4 S c ψ zz ω k e+
   (if ∃i,0< i/\i<A2.Ql S c ψ r/\el (z i)=e then 2*(1+wt S c r*om S ω e) else 0):=by
  intro e;unfold Q4;have:=hfp e;linarith
 have hins: ∀e,(∃i,0< i/\i<A2.Ql S c ψ r/\el (z i)=e)->e∉Fb:=by
  rintro e ⟨i,hi0,hil,rfl⟩;exact(hzF i hi0 (by rw[<-hell];exact hil)).1
 have hbase:A2.QN S c ψ (Function.update zz r z) (6*c.nR) (k+1):=by
  refine⟨?_, ?_, ?_, ?_, ?_, ?_,λ e=>Qaf _ e⟩
  · intro r' hr'
    by_cases h:r'.val<k
    ·rw[hold r' h];exact hI0.Zf r' h
    ·rw[hreq r' h hr',hnewr];exact⟨hz0,by rw[hell];exact hzl⟩
  · intro r' hr' i hi
    by_cases h:r'.val<k
    ·rw[hold r' h];exact hI0.arcs r' h i hi
    · have e1:=hreq r' h hr'
      rw[e1] at hi
      rw[e1,hnewr]
      rw[hell] at hi
      exact⟨(hzA i hi).1,(hzA i hi).2.1⟩
  · intro r' hr' i hi0 hi
    by_cases h:r'.val<k
    ·rw[hold r' h];exact hI0.inner r' h i hi0 hi
    · have e1:=hreq r' h hr'
      rw[e1] at hi
      rw[e1,hnewr]
      rw[hell] at hi
      obtain⟨h1,h2,h3⟩:=hzF i hi0 hi
      refine⟨h2,h3, ?_⟩
      intro hm
      exact h1 (by simp[hFb,hm])
  · intro r' hr' i j hi hij hj
    by_cases h:r'.val<k
    ·rw[hold r' h];exact hI0.dist r' h i j hi hij hj
    · have e1:=hreq r' h hr'
      rw[e1] at hj
      rw[e1,hnewr]
      rw[hell] at hj
      exact hzD i j hi hij hj
  · intro r1 r2 h21 h1k i hi i' hi'
    by_cases h:r1.val<k
    ·rw[hold r1 h,hold r2 (by omega)];exact hI0.sep r1 r2 h21 h i hi i' hi'
    · have e1:=hreq r1 h h1k
      rw[e1] at hi
      rw[e1,hnewr,hold r2 (by omega)]
      rw[hell] at hi
      intro heq
      apply(hzA i hi).2.2 (zz r2 i',zz r2 (i'+1)) _ heq.symm
      simp only[A2.Ubk,mem_biUnion,mem_filter,mem_univ,true_and,mem_image,mem_range]
      exact⟨r2,by omega,i',hi',rfl⟩
  · intro r1 r2 h21 h1k hm i hi0 hi j hj
    by_cases h:r1.val<k
    ·rw[hold r1 h,hold r2 (by omega)];exact hI0.Qdh r1 r2 h21 h hm i hi0 hi j hj
    · have e1:r1=r:=hreq r1 h h1k
      rw[e1] at hi hm
      rw[e1,hold r2 (by omega)]
      rw[hell] at hi
      obtain⟨h1,-,-⟩:=hzF i hi0 hi
      rw[hnewr]
      intro heq
      apply h1
      simp only[hFb,mem_union]
      left;right
      simp only[hAT,mem_biUnion,mem_filter,mem_univ,true_and,mem_image,mem_range]
      exact⟨r2,⟨by omega,hm⟩,j,by omega,heq.symm⟩
 refine⟨hbase, ?_, ?_, ?_⟩
 · intro v
   have h:=hchi (Sum.inl v)
   split_ifs at h with hn
   · have hv:v∉SVs:=λ hm=>hins _ hn (by simp[hFb,hm])
     simp only[hSVs,mem_filter,mem_univ,true_and,not_lt] at hv
     have:wt S c r*om S ω (Sum.inl v)<=μ:=by simp only[om,Sum.elim_inl,mul_one];exact hwμ r
     linarith
   ·linarith[hI.Qu v]
 · intro c'
   have h:=hchi (Sum.inr c')
   split_ifs at h with hn
   · have hv:c'∉SCs:=λ hm=>hins _ hn (by simp[hFb,hm])
     simp only[hSCs,mem_filter,mem_univ,true_and,not_lt] at hv
     have:wt S c r*om S ω (Sum.inr c')<=μ*ω:=by
      simp only[om,Sum.elim_inr];exact mul_le_mul_of_nonneg_right (hwμ r) (by linarith)
     linarith
   ·linarith[hI.QD c']
 · intro r' hr' i hi0 hi v hv
   by_cases h:r'.val<k
   ·rw[hold r' h] at hv;exact hI.restr r' h i hi0 hi v hv
   · have e1:=hreq r' h hr'
     rw[e1] at hi hv
     rw[hnewr] at hv
     rw[hell] at hi
     have h1:=(hzF i hi0 hi).1
     by_contra hc
     push Not at hc
     apply h1
     rw[hv]
     simp[hFb,hMs,hc]
end Qh5
section Qi8
variable {S : Qb V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : Qg (FV V S.Δ) (S.Qc E C')} {ψ : Fin c.nW -> FV V S.Δ}
variable {zz : Fin c.nR -> ℕ -> FV V S.Δ} {ω : ℝ}
lemma Qh8 {μ m:ℕ} {β C:ℝ} (hG:c.Qn μ m β C) (r:Fin c.nR):1<=wt S c r:=by
 obtain⟨-,-,-,-,-,h6,-⟩:=hG;obtain⟨G,hGa⟩:=h6 ∅ (λ x=>by simp)
 have:=hGa (Sum.inr r);rw[if_pos (Or.inl ⟨r,rfl⟩)] at this
 have h1:1<= #{f:Fin c.nF | Sum.inr r∈c.mem f}:=by
  rw[<-this];exact card_le_card (λ f hf=>by
   simp only[mem_filter,mem_univ,true_and] at hf⊢;exact hf.2)
 unfold wt;exact_mod_cast h1
lemma Qgk {μ m:ℕ} {β C:ℝ} (hG:c.Qn μ m β C) (r:Fin c.nR):wt S c r<=μ:=by
 unfold wt;exact_mod_cast A2.Ji hG r
def QQ (c:Qg (FV V S.Δ) (S.Qc E C')) (g:FV V S.Δ⊕Fin c.nW):ℕ:=
 #{r:Fin c.nR | c.rs r=g}+ #{r:Fin c.nR | c.rt r=g}
lemma Jn (x:FV V S.Δ):
  Zl S c x+QQ c (Sum.inl x)<=
   #(univ.filter λ a:DA (S.Qc E C')⊕Fin c.nR=>c.src a=Sum.inl x)+
   #(univ.filter λ a:DA (S.Qc E C')⊕Fin c.nR=>c.tgt a=Sum.inl x):=by
 have hs: #(univ.filter λ a:DA (S.Qc E C')⊕Fin c.nR=>c.src a=Sum.inl x)=
   #(univ.filter λ p:DA (S.Qc E C')=>p.1.1=x)+ #{r:Fin c.nR | c.rs r=Sum.inl x}:=by
  rw[card_filter,card_filter,card_filter,Fintype.sum_sum_type];simp[Qg.src,Qg.tgt];exact(Finset.card_filter _ _).symm
 have ht: #(univ.filter λ a:DA (S.Qc E C')⊕Fin c.nR=>c.tgt a=Sum.inl x)=
   #(univ.filter λ p:DA (S.Qc E C')=>p.1.2=x)+ #{r:Fin c.nR | c.rt r=Sum.inl x}:=by
  rw[card_filter,card_filter,card_filter,Fintype.sum_sum_type];simp[Qg.src,Qg.tgt];exact(Finset.card_filter _ _).symm
 have hD:Zl S c x<= #(univ.filter λ p:DA (S.Qc E C')=>p.1.1=x)+
   #(univ.filter λ p:DA (S.Qc E C')=>p.1.2=x):=by
  unfold Zl;rw[filter_or];exact card_union_le _ _
 unfold QQ;omega
lemma QaO (Gs:Finset (FV V S.Δ⊕Fin c.nW)) (e:V⊕Fin S.Δ)
  (hGs: ∀g,el (S.Qy c ψ g)=e->g∈Gs):
  ∑r,Qp S c ψ r e<= ∑g∈Gs,(QQ c g:ℝ):=by
 have hs: #{r:Fin c.nR | el (A2.es S c ψ r)=e}<=
   ∑g∈Gs,#{r:Fin c.nR | c.rs r=g}:=by
  rw[Finset.card_eq_sum_card_fiberwise (f:=λ r:Fin c.nR=>c.rs r) (t:=Gs)]
  ·exact sum_le_sum λ g _=>card_le_card (by intro r hr;simp only[mem_filter,mem_univ,true_and] at hr⊢;exact hr.2)
  · intro r hr
    simp only[mem_filter,mem_univ,true_and,Finset.mem_coe] at hr⊢
    exact hGs _ hr
 have ht: #{r:Fin c.nR | el (A2.et S c ψ r)=e}<=
   ∑g∈Gs,#{r:Fin c.nR | c.rt r=g}:=by
  rw[Finset.card_eq_sum_card_fiberwise (f:=λ r:Fin c.nR=>c.rt r) (t:=Gs)]
  ·exact sum_le_sum λ g _=>card_le_card (by intro r hr;simp only[mem_filter,mem_univ,true_and] at hr⊢;exact hr.2)
  · intro r hr
    simp only[mem_filter,mem_univ,true_and,Finset.mem_coe] at hr⊢
    exact hGs _ hr
 unfold Qp QQ
 rw[sum_add_distrib]
 simp only[sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,mul_one]
 push_cast
 rw[sum_add_distrib]
 have hs':(#{r:Fin c.nR | el (A2.es S c ψ r)=e}:ℝ)<=
   ∑g∈Gs,(#{r:Fin c.nR | c.rs r=g}:ℝ):=by exact_mod_cast hs
 have ht':(#{r:Fin c.nR | el (A2.et S c ψ r)=e}:ℝ)<=
   ∑g∈Gs,(#{r:Fin c.nR | c.rt r=g}:ℝ):=by exact_mod_cast ht
 linarith
lemma Qfl {μ m:ℕ} {β C BX B:ℝ} (hG:c.Qn μ m β C) (hψ:Qb.ZW S c ψ)
  (ZA:QaY c BX) (hB: ∀w:Fin c.nW,(QQ c (Sum.inr w):ℝ)<=B) (hB0:0<=B) (v:V):
  Fx S c ω (Sum.inl v)+ ∑r,(1+wt S c r*om S ω (Sum.inl v))*Qp S c ψ r (Sum.inl v)<=
   (1+μ)*(2*BX+B):=by
 simp only[om,Sum.elim_inl,mul_one]
 set G1:Finset (FV V S.Δ⊕Fin c.nW):={Sum.inl (Sum.inl (v,false)),Sum.inl (Sum.inl (v,true))}
 set G2:Finset (FV V S.Δ⊕Fin c.nW):=(univ.filter λ w=>el (ψ w)=Sum.inl v).image Sum.inr
 have hG2: #G2<=1:=by
  refine card_image_le.trans ?_;rw[Finset.card_le_one];intro a ha b hb;exact hψ.inj a b ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
 have hdisj:Disjoint G1 G2:=by
  rw[disjoint_left];intro g h1 h2;simp only[G1,G2,mem_insert,mem_singleton,mem_image] at h1 h2;obtain⟨w,-,rfl⟩:=h2;rcases h1 with h | h<;>exact Sum.inr_ne_inl h
 have hends:=QaO (ψ:=ψ) (G1∪G2) (Sum.inl v) (by
  intro g hg;rcases g with x | w
  · apply mem_union_left
    simp only[Qb.Qy,Sum.elim_inl,id] at hg
    rcases x with⟨u,b⟩ | k
    · simp only[el,Sum.inl.injEq] at hg
      subst hg
      cases b<;>simp[G1]
    ·simp[el] at hg
  · apply mem_union_right
    simp only[Qb.Qy,Sum.elim_inr] at hg
    simp only[G2,mem_image,mem_filter,mem_univ,true_and]
    exact⟨w,hg,rfl⟩)
 rw[sum_union hdisj] at hends
 have hw: ∀r,1+wt S c r<=1+μ:=λ r=>by linarith[Qgk hG r]
 have hsum: ∑r,(1+wt S c r)*Qp S c ψ r (Sum.inl v)<=(1+μ)* ∑r,Qp S c ψ r (Sum.inl v):=by
  rw[mul_sum];exact sum_le_sum λ r _=>mul_le_mul_of_nonneg_right (hw r) (Ww r _)
 have hFx:Fx S c ω (Sum.inl v)=Zl S c (Sum.inl (v,false))+Zl S c (Sum.inl (v,true)):=by
  unfold Fx;simp only[om,Sum.elim_inl,one_mul]
  have:(univ.filter λ x:FV V S.Δ=>el x=Sum.inl v)={Sum.inl (v,false),Sum.inl (v,true)}:=by
   ext x;rcases x with⟨u,(_ | _)⟩ | k<;>simp[el,eq_comm]
  rw[this,sum_pair (by simp)]
 have hG1: ∑g∈G1,(QQ c g:ℝ)=QQ c (Sum.inl (Sum.inl (v,false)))+
   QQ c (Sum.inl (Sum.inl (v,true))):=by
  rw[sum_pair (by simp)]
 have hG2s: ∑g∈G2,(QQ c g:ℝ)<=B:=by
  have: ∑g∈G2,(QQ c g:ℝ)<= #G2•B:=by
   apply sum_le_card_nsmul;intro g hg;simp only[G2,mem_image] at hg;obtain⟨w,-,rfl⟩:=hg;exact hB w
  refine this.trans ?_;rw[nsmul_eq_mul];have hc:(#G2:ℝ)<=1:=by exact_mod_cast hG2
  nlinarith
 have hA:=Jn (c:=c) (Sum.inl (v,false))
 have hBb:=Jn (c:=c) (Sum.inl (v,true))
 have hA':(Zl S c (Sum.inl (v,false)):ℝ)+QQ c (Sum.inl (Sum.inl (v,false)))<=BX:=
  le_trans (by exact_mod_cast hA) (ZA _)
 have hB':(Zl S c (Sum.inl (v,true)):ℝ)+QQ c (Sum.inl (Sum.inl (v,true)))<=BX:=
  le_trans (by exact_mod_cast hBb) (ZA _)
 have W7:(0:ℝ)<=μ:=Nat.cast_nonneg _
 have d1:(0:ℝ)<=Zl S c (Sum.inl (v,false)):=Nat.cast_nonneg _
 have d2:(0:ℝ)<=Zl S c (Sum.inl (v,true)):=Nat.cast_nonneg _
 rw[hFx]
 nlinarith
lemma Qfh {μ m:ℕ} {β C BX:ℝ} (hG:c.Qn μ m β C) (Qbx:1<=μ) (hψA: ∀w,∃v,el (ψ w)=Sum.inl v)
  (ZA:QaY c BX) (Q9:1<=ω) (k:Fin S.Δ):
  Fx S c ω (Sum.inr k)+ ∑r,(1+wt S c r*om S ω (Sum.inr k))*Qp S c ψ r (Sum.inr k)<=
   (1+μ*ω)*BX:=by
 simp only[om,Sum.elim_inr]
 have hends:=QaO (ψ:=ψ) {Sum.inl (Sum.inr k)} (Sum.inr k) (by
  intro g hg;rcases g with x | w
  · simp only[Qb.Qy,Sum.elim_inl,id] at hg
    rcases x with⟨u,b⟩ | k'
    ·simp[el] at hg
    · simp only[el,Sum.inr.injEq] at hg
      subst hg;simp
  · simp only[Qb.Qy,Sum.elim_inr] at hg
    obtain⟨v,hv⟩:=hψA w
    rw[hv] at hg;exact absurd hg Sum.inl_ne_inr)
 rw[sum_singleton] at hends
 have hw: ∀r,1+wt S c r*ω<=1+μ*ω:=λ r=>by
  have:=mul_le_mul_of_nonneg_right (Qgk hG r) (by linarith:(0:ℝ)<=ω);linarith
 have hsum: ∑r,(1+wt S c r*ω)*Qp S c ψ r (Sum.inr k)<=(1+μ*ω)* ∑r,Qp S c ψ r (Sum.inr k):=by
  rw[mul_sum];exact sum_le_sum λ r _=>mul_le_mul_of_nonneg_right (hw r) (Ww r _)
 have hFx:Fx S c ω (Sum.inr k)=ω*Zl S c (Sum.inr k):=by
  unfold Fx;simp only[om,Sum.elim_inr]
  have:(univ.filter λ x:FV V S.Δ=>el x=Sum.inr k)={Sum.inr k}:=by
   ext x;rcases x with⟨u,b⟩ | k0<;>simp[el,eq_comm]
  rw[this,sum_singleton]
 have hA:=Jn (c:=c) (Sum.inr k)
 have hA':(Zl S c (Sum.inr k):ℝ)+QQ c (Sum.inl (Sum.inr k))<=BX:=
  le_trans (by exact_mod_cast hA) (ZA _)
 have W7:(0:ℝ)<=μ:=Nat.cast_nonneg _
 have d1:(0:ℝ)<=Zl S c (Sum.inr k):=Nat.cast_nonneg _
 have hμ1':(1:ℝ)<=μ:=by exact_mod_cast Qbx
 have hμω:ω<=1+μ*ω:=by nlinarith
 rw[hFx]
 nlinarith
lemma Qdq {μ m:ℕ} {β C hstar cV cC pV pC BX SV SC Mb:ℝ}
  (hG:c.Qn μ m β C) (hψ:Qb.ZW S c ψ)
  (ZA:QaY c BX) (hP:Qer S pV pC) (hN:Qei μ ω hstar cV cC pV pC BX SV SC Mb)
  (hMA:(#{v | S.Qs v/\hstar<Qt S v}:ℝ)<=Mb)
  (hMB:(#{v | S.QK v/\hstar<Qt S v}:ℝ)<=Mb)
  (hSVn:2*(Fintype.card (DA (S.Qc E C')):ℝ)+ ∑r,2*(A2.Ql S c ψ r:ℝ)*(1+wt S c r)<=SV)
  (hSCn:ω*(Fintype.card (DA (S.Qc E C')):ℝ)+ ∑r,(A2.Ql S c ψ r:ℝ)*(1+wt S c r*ω)<=SC)
  (h0V: ∀v,Fx S c ω (Sum.inl v)+ ∑r,(1+wt S c r*om S ω (Sum.inl v))*Qp S c ψ r (Sum.inl v)<=cV)
  (h0C: ∀k,Fx S c ω (Sum.inr k)+ ∑r,(1+wt S c r*om S ω (Sum.inr k))*Qp S c ψ r (Sum.inr k)<=cC):
  ∃zz:Fin c.nR->ℕ->FV V S.Δ,QaF S c ψ zz ω hstar cV cC c.nR:=by
 have hvalid:=λ r=>A2.Qey (ψ:=ψ) hG hψ r
 have hw:=Qh8 (S:=S) hG
 have hSV: ∀(zz':Fin c.nR->ℕ->FV V S.Δ) k,A2.QN S c ψ zz' (6*c.nR) k->
   ∑v,Q4 S c ψ zz' ω k (Sum.inl v)<=SV:=λ zz' k _=>(Qe8 k).trans hSVn
 have hSC: ∀(zz':Fin c.nR->ℕ->FV V S.Δ) k,A2.QN S c ψ zz' (6*c.nR) k->
   ∑c',Q4 S c ψ zz' ω k (Sum.inr c')<=SC:=λ zz' k hI=>(QeO hI hN.Q9).trans hSCn
 have key: ∀k≤c.nR,∃zz:Fin c.nR->ℕ->FV V S.Δ,QaF S c ψ zz ω hstar cV cC k:=by
  intro k
  induction k with
  | zero=>
   intro _;set zz0:Fin c.nR->ℕ->FV V S.Δ:=λ r _=>A2.es S c ψ r
   have hfp0: ∀e,A2.Qk S c ψ zz0 0 e=∅:=by
    intro e;ext p;simp[A2.Qk]
   refine⟨zz0,⟨⟨λ r hr=>absurd hr (by omega),λ r hr=>absurd hr (by omega),
    λ r hr=>absurd hr (by omega),λ r hr=>absurd hr (by omega),
    λ r r' _ hr=>absurd hr (by omega),λ r r' _ hr=>absurd hr (by omega),
    λ e=>Qaf _ e⟩, ?_, ?_,λ r hr=>absurd hr (by omega)⟩⟩
   ·intro v;unfold Q4;rw[hfp0,sum_empty,add_zero];exact h0V v
   ·intro k;unfold Q4;rw[hfp0,sum_empty,add_zero];exact h0C k
  | succ k ih=>
   intro hk;obtain⟨zz,hI⟩:=ih (by omega)
   exact Qil hG hψ hvalid ZA hw hP hN hMA hMB hSV hSC (by omega) hI
 exact key _ le_rfl
end Qi8
section QiU
variable {S : Qb V}
lemma Qdo (v:V):(S.Δ:ℝ)-Qt S v<= #{k | k∈S.P v}:=by
 unfold Qt;have e:=Finset.card_filter_add_card_filter_not (s:=(univ:Finset (Fin S.Δ))) (λ k=>k∈S.P v);simp only[card_univ,Fintype.card_fin] at e;have:(S.Δ:ℝ)= #{k | k∈S.P v}+ #{k | k∉S.P v}:=by exact_mod_cast e.symm
 linarith
lemma QhK {dmin ac lam:ℝ} (ZR: ∀v,dmin<=(S.H.degree v:ℝ))
  (hcA:dmin<=(#{u | S.Qs u}:ℝ))
  (WN: ∀k,(#{v | S.Qs v/\k∉S.P v}:ℝ)<=ac/\
   (#{v | S.QK v/\k∉S.P v}:ℝ)<=ac) (WI: ∀v,Qt S v<=lam)
  (QfD:0<=ac) (hlam0:0<=lam):
  Qer S (dmin-ac) (S.Δ-2*lam):=by
 have hA: ∀u,S.Qs u->(S.H.degree u:ℝ)<= #{z' | S.Qe (Sum.inl (u,false),z')}:=by
  intro u hz
  have h1: #{v | S.H.Adj u v}<= #{z' | S.Qe (Sum.inl (u,false),z')}:=by
   apply Finset.card_le_card_of_injOn (λ v=>(Sum.inl (v,true):FV V S.Δ))
   · intro v hv
     simp only[Finset.mem_coe,mem_filter,mem_univ,true_and] at hv
     exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_univ _,
      (show S.H.Adj u v/\S.Qs u/\S.QK v from ⟨hv,hz,S.WR hv hz⟩)⟩)
   ·intro v _ w _ h;simpa using h
  rw[S.JL] at h1;exact_mod_cast h1
 have hB: ∀u,S.QK u->(S.Δ:ℝ)-Qt S u<= #{z' | S.Qe (Sum.inl (u,true),z')}:=by
  intro u hz
  have h1: #{c | c∈S.P u}<= #{z' | S.Qe (Sum.inl (u,true),z')}:=by
   apply Finset.card_le_card_of_injOn (λ c=>(Sum.inr c:FV V S.Δ))
   · intro c hc
     simp only[Finset.mem_coe,mem_filter,mem_univ,true_and] at hc
     exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_univ _,(show c∈S.P u/\S.QK u from ⟨hc,hz⟩)⟩)
   ·intro v _ w _ h;simpa using h
  have:=Qdo (S:=S) u
  have h1':(#{c | c∈S.P u}:ℝ)<= #{z' | S.Qe (Sum.inl (u,true),z')}:=by
   exact_mod_cast h1
  linarith
 have hC: ∀c:Fin S.Δ,dmin-ac<= #{z' | S.Qe (Sum.inr c,z')}:=by
  intro c
  have h1: #{u | S.Qs u/\c∈S.P u}<= #{z' | S.Qe (Sum.inr c,z')}:=by
   apply Finset.card_le_card_of_injOn (λ u=>(Sum.inl (u,false):FV V S.Δ))
   · intro u hu
     simp only[Finset.mem_coe,mem_filter,mem_univ,true_and] at hu
     exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_univ _,(show c∈S.P u/\S.Qs u from ⟨hu.2,hu.1⟩)⟩)
   ·intro v _ w _ h;simpa using h
  have h2: #{u | S.Qs u}<= #{u | S.Qs u/\c∈S.P u}+ #{u | S.Qs u/\c∉S.P u}:=by
   refine(card_le_card ?_).trans (card_union_le _ _);intro u hu;simp only[mem_filter,mem_univ,true_and,mem_union] at hu⊢;by_cases h:c∈S.P u
   ·grind
   ·grind
  have h3:(#{u | S.Qs u}:ℝ)<= #{u | S.Qs u/\c∈S.P u}+ #{u | S.Qs u/\c∉S.P u}:=by exact_mod_cast h2
  have h4:(#{u | S.Qs u/\c∈S.P u}:ℝ)<= #{z' | S.Qe (Sum.inr c,z')}:=by exact_mod_cast h1
  have:=(WN c).1;linarith
 refine⟨?_, ?_, ?_, ?_⟩
 · intro z hz hc
   rcases z with⟨u,(_ | _)⟩ | c
   ·have:=hA u hz;have:=ZR u;linarith
   ·simp[cls] at hc
   ·exact hC c
 · intro z hz hc
   rcases z with⟨u,(_ | _)⟩ | c
   ·simp[cls] at hc
   ·have:=hB u hz;have:=WI u;linarith
   ·simp[cls] at hc
 · intro z t hz ht hc hc1
   rcases z with⟨u,(_ | _)⟩ | c<;>rcases t with⟨w,(_ | _)⟩ | d<;>simp[cls] at hc hc1
   ·
    have h1: #{v | S.H.Adj u v/\d∈S.P v}<=
      #{z' | S.Qe (Sum.inl (u,false),z')/\S.Qe (z',Sum.inr d)}:=by
     apply Finset.card_le_card_of_injOn (λ v=>(Sum.inl (v,true):FV V S.Δ))
     · intro v hv
       simp only[Finset.mem_coe,mem_filter,mem_univ,true_and] at hv
       exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_univ _,
        (show (S.H.Adj u v/\S.Qs u/\S.QK v)/\(d∈S.P v/\S.QK v) from
         ⟨⟨hv.1,hz,S.WR hv.1 hz⟩,hv.2,S.WR hv.1 hz⟩)⟩)
     ·intro v _ w _ h;simpa using h
    have h2: #{v | S.H.Adj u v}<=
      #{v | S.H.Adj u v/\d∈S.P v}+ #{v | S.QK v/\d∉S.P v}:=by
     refine(card_le_card ?_).trans (card_union_le _ _)
     intro v hv
     simp only[mem_filter,mem_univ,true_and,mem_union] at hv⊢
     by_cases h:d∈S.P v
     ·grind
     ·exact Or.inr ⟨S.WR hv hz,h⟩
    rw[S.JL] at h2
    have h3:((S.H.degree u:ℕ):ℝ)<= #{v | S.H.Adj u v/\d∈S.P v}+
      #{v | S.QK v/\d∉S.P v}:=by exact_mod_cast h2
    have h4:(#{v | S.H.Adj u v/\d∈S.P v}:ℝ)<=
      #{z' | S.Qe (Sum.inl (u,false),z')/\S.Qe (z',Sum.inr d)}:=by exact_mod_cast h1
    have:=(WN d).2;have:=ZR u;linarith
   ·
    have h1: #{v | S.H.Adj w v/\c∈S.P v}<=
      #{z' | S.Qe (Sum.inr c,z')/\S.Qe (z',Sum.inl (w,true))}:=by
     apply Finset.card_le_card_of_injOn (λ v=>(Sum.inl (v,false):FV V S.Δ))
     · intro v hv
       simp only[Finset.mem_coe,mem_filter,mem_univ,true_and] at hv
       have hA':S.Qs v:=S.Qbu hv.1.symm ht
       exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_univ _,
        (show (c∈S.P v/\S.Qs v)/\(S.H.Adj v w/\S.Qs v/\S.QK w) from
         ⟨⟨hv.2,hA'⟩,hv.1.symm,hA',ht⟩)⟩)
     ·intro v _ w _ h;simpa using h
    have h2: #{v | S.H.Adj w v}<=
      #{v | S.H.Adj w v/\c∈S.P v}+ #{v | S.Qs v/\c∉S.P v}:=by
     refine(card_le_card ?_).trans (card_union_le _ _)
     intro v hv
     simp only[mem_filter,mem_univ,true_and,mem_union] at hv⊢
     by_cases h:c∈S.P v
     ·grind
     ·exact Or.inr ⟨S.Qbu hv.symm ht,h⟩
    rw[S.JL] at h2
    have h3:((S.H.degree w:ℕ):ℝ)<= #{v | S.H.Adj w v/\c∈S.P v}+
      #{v | S.Qs v/\c∉S.P v}:=by exact_mod_cast h2
    have h4:(#{v | S.H.Adj w v/\c∈S.P v}:ℝ)<=
      #{z' | S.Qe (Sum.inr c,z')/\S.Qe (z',Sum.inl (w,true))}:=by exact_mod_cast h1
    have:=(WN c).1;have:=ZR w;linarith
 · intro z t hz ht hc hc1
   rcases z with⟨u,(_ | _)⟩ | c<;>rcases t with⟨w,(_ | _)⟩ | d<;>simp[cls] at hc hc1
   have h1: #{c | c∈S.P u/\c∈S.P w}<=
     #{z' | S.Qe (Sum.inl (u,true),z')/\S.Qe (z',Sum.inl (w,false))}:=by
    apply Finset.card_le_card_of_injOn (λ c=>(Sum.inr c:FV V S.Δ))
    · intro c hc
      simp only[Finset.mem_coe,mem_filter,mem_univ,true_and] at hc
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_univ _,
       (show (c∈S.P u/\S.QK u)/\(c∈S.P w/\S.Qs w) from ⟨⟨hc.1,hz⟩,hc.2,ht⟩)⟩)
    ·intro v _ w _ h;simpa using h
   have h2:(S.Δ:ℝ)<= #{c | c∈S.P u/\c∈S.P w}+
     #{c | c∉S.P u}+ #{c | c∉S.P w}:=by
    have:(univ:Finset (Fin S.Δ))⊆(univ.filter λ c=>c∈S.P u/\c∈S.P w)∪
      (univ.filter λ c=>c∉S.P u)∪(univ.filter λ c=>c∉S.P w):=by
     intro c _
     simp only[mem_filter,mem_univ,true_and,mem_union]
     by_cases h:c∈S.P u
     ·grind
     ·grind
    have h3:=(card_le_card this).trans ((card_union_le _ _).trans
     (Nat.add_le_add_right (card_union_le _ _) _))
    simp only[card_univ,Fintype.card_fin] at h3
    exact_mod_cast h3
   have h4:(#{c | c∈S.P u/\c∈S.P w}:ℝ)<=
     #{z' | S.Qe (Sum.inl (u,true),z')/\S.Qe (z',Sum.inl (w,false))}:=by
    exact_mod_cast h1
   have:=WI u
   have:=WI w
   unfold Qt at this
   have h5:Qt S u<=lam:=WI u
   unfold Qt at h5
   linarith
lemma QaR (P:V->Prop) {ac hstar:ℝ} (hac: ∀k,(#{v | P v/\k∉S.P v}:ℝ)<=ac)
  (hs:0<hstar):
  (#{v | P v/\hstar<Qt S v}:ℝ)<=S.Δ*ac/hstar:=by
 set g:V->ℝ:=λ v=>if P v then Qt S v else 0 with hg
 have hsum: ∑v,g v<=S.Δ*ac:=by
  have e1: ∀v,g v= ∑k:Fin S.Δ,(if P v/\k∉S.P v then(1:ℝ) else 0):=by
   intro v;simp only[hg,Qt];by_cases hv:P v
   ·simp only[hv,if_true,true_and];rw[<-sum_boole]
   ·simp[hv]
  simp_rw [e1];rw[sum_comm]
  calc _<= ∑_k:Fin S.Δ,ac:=sum_le_sum λ k _=>by
        rw[sum_boole];exact_mod_cast hac k
   _=S.Δ*ac:=by simp
 have h:=Wh g (λ v=>by simp only[hg];split_ifs<;>simp[Qt]) hs hsum
 refine le_trans (le_of_eq ?_) h
 congr 2;ext v;simp only[mem_filter,mem_univ,true_and,hg]
 split_ifs with hv<;>simp[hv,hs.not_gt]
end QiU
section Qjm
variable {S : Qb V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : Qg (FV V S.Δ) (S.Qc E C')}
def QfU (c:Qg (FV V S.Δ) (S.Qc E C')) (B:ℝ):Prop:=
 ∀w:Fin c.nW,(#(univ.filter λ a:DA (S.Qc E C')⊕Fin c.nR=>c.src a=Sum.inr w):ℝ)+
  #(univ.filter λ a:DA (S.Qc E C')⊕Fin c.nR=>c.tgt a=Sum.inr w)<=B
lemma QcF {μ m:ℕ} {β C B:ℝ} (hG:c.Qn μ m β C) (hB:QfU c B) (w:Fin c.nW):
  (#(A2.W0 c w):ℝ)<=2*μ*B:=by
 have hG':=hG
 obtain⟨g1,-⟩:=hG'
 set Fw:Finset (Fin c.nF):=univ.filter λ f=>Sum.inr w∈c.verts f
 set Inc:Finset (DA (S.Qc E C')⊕Fin c.nR):=
  univ.filter λ a=>c.src a=Sum.inr w\/c.tgt a=Sum.inr w
 have hInc:(#Inc:ℝ)<=B:=by
  refine le_trans ?_ (hB w)
  have: #Inc<= #(univ.filter λ a:DA (S.Qc E C')⊕Fin c.nR=>c.src a=Sum.inr w)+
    #(univ.filter λ a:DA (S.Qc E C')⊕Fin c.nR=>c.tgt a=Sum.inr w):=by
   refine(card_le_card ?_).trans (card_union_le _ _)
   intro a ha
   simp only[Inc,mem_filter,mem_univ,true_and] at ha
   simp only[mem_union,mem_filter,mem_univ,true_and]
   exact ha
  exact_mod_cast this
 have hFw: #Fw<=μ* #Inc:=by
  have hsub:Fw⊆Inc.biUnion (λ a=>univ.filter λ f:Fin c.nF=>a∈c.mem f):=by
   intro f hf;simp only[Fw,mem_filter,mem_univ,true_and,Qg.verts,mem_union,mem_image] at hf;simp only[mem_biUnion,Inc,mem_filter,mem_univ,true_and];rcases hf with⟨a,ha,h⟩ | ⟨a,ha,h⟩
   ·grind
   ·grind
  refine(card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑a∈Inc,#{f:Fin c.nF | a∈c.mem f}<= ∑a∈Inc,μ:=
        sum_le_sum λ a _=>by convert g1 a using 2<;>first | rfl | (ext;simp)
   _=μ* #Inc:=by rw[sum_const,smul_eq_mul];ring
 have hsub2:(A2.W0 c w).image (λ v=>some (Sum.inl v:V⊕Fin S.Δ))⊆
   Fw.biUnion (λ f=>((c.verts f).erase (Sum.inr w)).image A2.oel):=by
  intro o ho
  simp only[A2.W0,mem_image,mem_filter,mem_univ,true_and] at ho
  obtain⟨v,⟨f,hf,x,hx,hel⟩,rfl⟩:=ho
  simp only[mem_biUnion,Fw,mem_filter,mem_univ,true_and,mem_image]
  exact⟨f,hf,Sum.inl x,mem_erase.2 ⟨by simp,hx⟩,by simp[A2.oel,hel]⟩
 have h1: #(A2.W0 c w)<=2* #Fw:=by
  have e:=card_image_of_injective (A2.W0 c w) (f:=λ v=>some (Sum.inl v:V⊕Fin S.Δ))
   (λ a b h=>by simpa using h)
  rw[<-e];refine(card_le_card hsub2).trans (card_biUnion_le.trans ?_)
  calc ∑f∈Fw,#(((c.verts f).erase (Sum.inr w)).image A2.oel)<= ∑f∈Fw,2:=by
        refine sum_le_sum λ f hf=>card_image_le.trans ?_;have hw:(Sum.inr w:FV V S.Δ⊕Fin c.nW)∈c.verts f:=by grind
        rw[card_erase_of_mem hw];have:=A2.J0 hG f;omega
   _=2* #Fw:=by rw[sum_const,smul_eq_mul];ring
 have h2: #(A2.W0 c w)<=2*(μ* #Inc):=by grind
 have h3:(#(A2.W0 c w):ℝ)<=2*(μ* #Inc):=by exact_mod_cast h2
 have hμ0:(0:ℝ)<=μ:=Nat.cast_nonneg _
 nlinarith[mul_le_mul_of_nonneg_left hInc hμ0]
lemma Qea {μ m:ℕ} {β C B hstar:ℝ} (hG:c.Qn μ m β C) (hB:QfU c B) (hB0:0<=B)
  (hcard:2*μ*B+c.nW< #{u | S.Qs u/\Qt S u<=hstar}):
  ∃ψ:Fin c.nW->FV V S.Δ,Qb.ZW S c ψ/\(∀w,∃v,el (ψ w)=Sum.inl v)/\
   (∀w v,el (ψ w)=Sum.inl v->Qt S v<=hstar)/\ ∀w,cls (ψ w)=0:=by
 set M:ℕ:= ⌊2*μ*B⌋₊
 have hB0':0<=2*μ*B:=by positivity
 let Forb:ℕ->Finset V:=λ i=>if h:i<c.nW then A2.W0 c ⟨i,h⟩ else ∅
 have hF: ∀i<c.nW,#(Forb i)<=M:=by
  intro i hi;simp only[Forb,dif_pos hi];exact Nat.le_floor (QcF hG hB _)
 have hA:M+c.nW< #{u | S.Qs u/\Qt S u<=hstar}:=by
  have h1:(M:ℝ)<=2*μ*B:=Nat.floor_le hB0';have:((M+c.nW:ℕ):ℝ)< #{u | S.Qs u/\Qt S u<=hstar}:=by grind
  exact_mod_cast this
 obtain⟨g,hg1,hg2⟩:=A2.Qa6 _ Forb M c.nW hF hA
 refine⟨λ w=>Sum.inl (g w.val,false),⟨?_, ?_, ?_⟩,λ w=>⟨g w.val,rfl⟩, ?_,λ w=>rfl⟩
 · intro w w' h
   simp only[el,Sum.inl.injEq] at h
   exact Fin.ext (hg2 w.val w.isLt w'.val w'.isLt h)
 · intro w
   have:=(hg1 w.val w.isLt).1
   simp only[mem_filter,mem_univ,true_and] at this
   exact this.1
 · intro f x w hx hw h
   exfalso
   have:=(hg1 w.val w.isLt).2
   simp only[Forb,dif_pos w.isLt] at this
   apply this
   simp only[A2.W0,mem_filter,mem_univ,true_and]
   exact⟨f,hw,x,hx,by simpa[el] using h⟩
 · intro w v h
   simp only[el,Sum.inl.injEq] at h
   have:=(hg1 w.val w.isLt).1
   simp only[mem_filter,mem_univ,true_and] at this
   rw[<-h];exact this.2
end Qjm
end E4
end T8
end
end Qa.Qd
end
section
namespace Qa.Qd
open Finset
open scoped Classical
noncomputable section
namespace T8
namespace Wa
variable {V : Type} [Fintype V] {S : Qb V}
lemma Qf9 (u v:V):
  #(univ.filter λ p:V×V=>S.base ((Sum.inl (u,false):FV V S.Δ),(Sum.inl (v,true):FV V S.Δ))=
   some (Sum.inl s(p.1,p.2)))<=2:=by
 have e:(univ.filter λ p:V×V=>S.base ((Sum.inl (u,false):FV V S.Δ),(Sum.inl (v,true):FV V S.Δ))=
   some (Sum.inl s(p.1,p.2)))⊆{(u,v),(v,u)}:=by
  intro p hp
  simp only[mem_filter,mem_univ,true_and,Qb.base,Option.some.injEq,Sum.inl.injEq,
   Sym2.eq_iff] at hp
  simp only[mem_insert,mem_singleton,Prod.ext_iff]
  rcases hp with⟨h1,h2⟩ | ⟨h1,h2⟩
  ·left;exact⟨h1.symm,h2.symm⟩
  ·right;exact⟨h2.symm,h1.symm⟩
 exact(card_le_card e).trans card_le_two
lemma Qde {a:FV V S.Δ×FV V S.Δ} (h:S.Qe a):
  #{p:V×V | S.base a=some (Sum.inl s(p.1,p.2))}<=
   if cls a.1=0 then 2 else 0:=by
 rcases a with⟨(⟨u,(_ | _)⟩ | d),(⟨v,(_ | _)⟩ | e)⟩
 all_goals first
  | (exfalso;simp[Qb.Qe] at h;done)
  | (simpa[cls] using Qf9 (S:=S) u v)
  | (simp[Qb.base,cls])
lemma QdK (v:V) (k:Fin S.Δ):
  #(univ.filter λ p:V×Fin S.Δ=>(some (Sum.inr (v,k)):Option (Sym2 V⊕(V×Fin S.Δ)))=
   some (Sum.inr (p.1,p.2)))<=1:=by
 have e:(univ.filter λ p:V×Fin S.Δ=>(some (Sum.inr (v,k)):Option (Sym2 V⊕(V×Fin S.Δ)))=
   some (Sum.inr (p.1,p.2)))⊆{(v,k)}:=by
  intro p hp
  obtain⟨p1,p2⟩:=p
  simp only[mem_filter,mem_univ,true_and,Option.some.injEq,Sum.inr.injEq,Prod.mk.injEq] at hp
  simp only[mem_singleton,Prod.mk.injEq]
  exact⟨hp.1.symm,hp.2.symm⟩
 exact(card_le_card e).trans (by simp)
lemma Qc4 {a:FV V S.Δ×FV V S.Δ} (h:S.Qe a):
  #{p:V×Fin S.Δ | S.base a=some (Sum.inr (p.1,p.2))}<=
   if cls a.1=0 then 0 else 1:=by
 rcases a with⟨(⟨u,(_ | _)⟩ | d),(⟨v,(_ | _)⟩ | e)⟩
 all_goals first
  | (exfalso;simp[Qb.Qe] at h;done)
  | (simpa[cls,Qb.base] using QdK (S:=S) u e)
  | (simpa[cls,Qb.base] using QdK (S:=S) v d)
  | (simp[Qb.base,cls])
lemma Qi1 (A:Finset (FV V S.Δ×FV V S.Δ)) (hA: ∀a∈A,S.Qe a):
  #{p:V×V | JE S A p.1 p.2}<=2* #(A.filter λ a=>cls a.1=0):=by
 have h1:(univ.filter λ p:V×V=>JE S A p.1 p.2)⊆
   A.biUnion (λ a=>univ.filter λ p:V×V=>S.base a=some (Sum.inl s(p.1,p.2))):=by
  intro p hp
  simp only[mem_filter,mem_univ,true_and,mem_biUnion] at hp⊢
  exact hp
 refine(card_le_card h1).trans (card_biUnion_le.trans ?_)
 calc ∑a∈A,#{p:V×V | S.base a=some (Sum.inl s(p.1,p.2))}
    <= ∑a∈A,(if cls a.1=0 then 2 else 0):=sum_le_sum λ a ha=>Qde (hA a ha)
  _=2* #(A.filter λ a=>cls a.1=0):=by
       rw[<-sum_filter_add_sum_filter_not A (λ a=>cls a.1=0)]
       rw[sum_congr rfl (λ a ha=>if_pos (mem_filter.1 ha).2),
        sum_congr rfl (λ a ha=>if_neg (mem_filter.1 ha).2)]
       simp[mul_comm]
lemma Qeu (A:Finset (FV V S.Δ×FV V S.Δ)) (hA: ∀a∈A,S.Qe a):
  #{p:V×Fin S.Δ | JC S A p.1 p.2}<= #(A.filter λ a=> ¬cls a.1=0):=by
 have h1:(univ.filter λ p:V×Fin S.Δ=>JC S A p.1 p.2)⊆
   A.biUnion (λ a=>univ.filter λ p:V×Fin S.Δ=>S.base a=some (Sum.inr (p.1,p.2))):=by
  intro p hp
  simp only[mem_filter,mem_univ,true_and,mem_biUnion] at hp⊢
  exact hp
 refine(card_le_card h1).trans (card_biUnion_le.trans ?_)
 calc ∑a∈A,#{p:V×Fin S.Δ | S.base a=some (Sum.inr (p.1,p.2))}
    <= ∑a∈A,(if cls a.1=0 then 0 else 1):=sum_le_sum λ a ha=>Qc4 (hA a ha)
  _= #(A.filter λ a=> ¬cls a.1=0):=by
       rw[<-sum_filter_add_sum_filter_not A (λ a=>cls a.1=0)]
       rw[sum_congr rfl (λ a ha=>if_pos (mem_filter.1 ha).2),
        sum_congr rfl (λ a ha=>if_neg (mem_filter.1 ha).2)]
       simp
lemma Qb5 (A:Finset (FV V S.Δ×FV V S.Δ)) (f:FV V S.Δ×FV V S.Δ->FV V S.Δ) (k:ℕ):
  ∑x:FV V S.Δ,(if cls x=k then #(A.filter λ a=>f a=x) else 0)=
   #(A.filter λ a=>cls (f a)=k):=by
 rw[<-sum_filter]
 rw[card_eq_sum_card_fiberwise (f:=f) (t:=univ.filter λ x:FV V S.Δ=>cls x=k)]
 · refine sum_congr rfl λ b hb=> ?_
   have hbk:cls b=k:=(mem_filter.1 hb).2
   congr 1
   ext a
   simp only[mem_filter]
   constructor
   ·rintro⟨ha,h⟩;exact⟨⟨ha,by rw[h];exact hbk⟩,h⟩
   ·rintro⟨⟨ha,_⟩,h⟩;exact⟨ha,h⟩
 · intro a ha
   simp only[mem_coe,mem_filter,mem_univ,true_and] at ha⊢
   exact ha.2
lemma ZH (A:Finset (FV V S.Δ×FV V S.Δ)) (hA: ∀a∈A,S.Qe a) (hb:S.JO A) (k:ℕ):
  #(A.filter λ a=>cls a.1=k)= #(A.filter λ a=>cls a.2=k):=by
 rw[<-Qb5 A Prod.fst k,<-Qb5 A Prod.snd k]
 refine sum_congr rfl λ x _=> ?_
 rw[hb x]
lemma Z7 (A:Finset (FV V S.Δ×FV V S.Δ)) (hA: ∀a∈A,S.Qe a) (k:ℕ) (hk:k<3):
  #(A.filter λ a=>cls a.2=k)= #(A.filter λ a=>cls a.1=(k+2) % 3):=by
 congr 1
 ext a
 simp only[mem_filter]
 constructor
 · rintro⟨ha,h⟩
   have:=(Qb.Q2 S (a:=a.1) (b:=a.2) (hA a ha)).1
   refine⟨ha, ?_⟩
   have:=Zm a.1
   omega
 · rintro⟨ha,h⟩
   have:=(Qb.Q2 S (a:=a.1) (b:=a.2) (hA a ha)).1
   refine⟨ha, ?_⟩
   omega
theorem Qev (A:Finset (FV V S.Δ×FV V S.Δ)) (hA: ∀a∈A,S.Qe a) (hb:S.JO A)
  (h15: #A<=15):
  #{p:V×V | JE S A p.1 p.2}<=10/\
  #{p:V×Fin S.Δ | JC S A p.1 p.2}<=10/\
  #{v:V | ∃k,JC S A v k}<=10:=by
 have c0:=ZH A hA hb 0
 have c1:=ZH A hA hb 1
 have c2:=ZH A hA hb 2
 have s0:=Z7 A hA 0 (by norm_num)
 have s1:=Z7 A hA 1 (by norm_num)
 have s2:=Z7 A hA 2 (by norm_num)
 norm_num at s0 s1 s2
 have htot: #A= #(A.filter λ a=>cls a.1=0)+ #(A.filter λ a=>cls a.1=1)+
   #(A.filter λ a=>cls a.1=2):=by
  rw[card_eq_sum_card_fiberwise (f:=λ a=>cls a.1) (t:=range 3)]
  ·simp[sum_range_succ]
  · intro a ha
    simp only[mem_coe,mem_range]
    exact Zm a.1
 have hn: #(A.filter λ a=>cls a.1=0)<=5:=by omega
 have hcomp: #(A.filter λ a=>cls a.1=0)+ #(A.filter λ a=> ¬cls a.1=0)= #A:=
  card_filter_add_card_filter_not _
 have hE:=Qi1 A hA
 have hC:=Qeu A hA
 have hX: #{v:V | ∃k,JC S A v k}<=
   #{p:V×Fin S.Δ | JC S A p.1 p.2}:=by
  refine(card_le_card (t:=(univ.filter λ p:V×Fin S.Δ=>JC S A p.1 p.2).image Prod.fst) ?_).trans
   card_image_le
  intro v hv
  simp only[mem_filter,mem_univ,true_and,mem_image] at hv⊢
  obtain⟨k,hk⟩:=hv
  exact⟨(v,k),hk,rfl⟩
 refine⟨by omega,by omega, ?_⟩
 exact hX.trans (by omega)
section Qhn
variable {S : Qb V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : Qg (FV V S.Δ) (S.Qc E C')} {ι : Fin c.nW -> Fin S.Δ}
variable {tr : Fin c.nR -> List (FV V S.Δ × FV V S.Δ)} {m : ℕ} {β C : ℝ} {μ : ℕ}
theorem Qdu {ψ:Fin c.nW->FV V S.Δ} (hS:S.Sub E C') (hG:c.Qn μ m β C) {gT:ℝ}
  (hT:S.Zw E C' gT c ψ tr) (f:Fin c.nF):
  #{p:V×V | JE S (S.Qm c tr f) p.1 p.2}<=10/\
  #{p:V×Fin S.Δ | JC S (S.Qm c tr f) p.1 p.2}<=10/\
  #{v:V | ∃k,JC S (S.Qm c tr f) v k}<=10:=by
 obtain⟨h1,-,h3,-,h5⟩:=A2.Wg hS hT hG f
 exact Qev _ h1 h3 h5
end Qhn
end Wa
end T8
end
end Qa.Qd
end
section
namespace Qa.Qd
open Finset
open scoped Classical
noncomputable section
namespace T8
namespace E4
variable {V : Type} [Fintype V]
section QgK
variable {S : Qb V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : Qg (FV V S.Δ) (S.Qc E C')} {tr : Fin c.nR -> List (FV V S.Δ × FV V S.Δ)}
lemma Jw
  (huniq: ∀p:DA (S.Qc E C'),∃! f,(Sum.inl p:DA (S.Qc E C')⊕Fin c.nR)∈c.mem f)
  (x:FV V S.Δ):
  ∑f:Fin c.nF,(#((S.Qm c tr f).filter λ a=>a.1=x\/a.2=x):ℝ)<=
   Zl S c x+ ∑r,wt S c r* #((tr r).toFinset.filter λ a=>a.1=x\/a.2=x):=by
 set Dt:Finset (DA (S.Qc E C')):=univ.filter λ p=>p.1.1=x\/p.1.2=x with hDt
 set n:Fin c.nR->ℕ:=λ r=> #((tr r).toFinset.filter λ a=>a.1=x\/a.2=x)
 have h2: ∀f,#((S.Qm c tr f).filter λ a=>a.1=x\/a.2=x)<=
   #(Dt.filter λ p=>(Sum.inl p:DA (S.Qc E C')⊕Fin c.nR)∈c.mem f)+
    ∑r∈univ.filter (λ r=>(Sum.inr r:DA (S.Qc E C')⊕Fin c.nR)∈c.mem f),n r:=by
  intro f
  have hsub:((S.Qm c tr f).filter λ a=>a.1=x\/a.2=x)⊆
    ((Dt.filter λ p=>(Sum.inl p:DA (S.Qc E C')⊕Fin c.nR)∈c.mem f).image λ p=>p.1)∪
    (univ.filter (λ r=>(Sum.inr r:DA (S.Qc E C')⊕Fin c.nR)∈c.mem f)).biUnion
     (λ r=>(tr r).toFinset.filter λ a=>a.1=x\/a.2=x):=by
   intro a ha
   simp only[mem_filter] at ha
   obtain⟨hpa,hax⟩:=ha
   obtain⟨α,hα,hmatch⟩:=A2.Zg.1 hpa
   simp only[mem_union,mem_image,mem_filter,hDt,mem_univ,true_and,mem_biUnion,List.mem_toFinset]
   rcases α with p | r
   · left
     simp only at hmatch
     subst hmatch
     exact⟨p,⟨hax,hα⟩,rfl⟩
   · right
     simp only at hmatch
     exact⟨r,hα,hmatch,hax⟩
  exact(card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_biUnion_le))
 have hsum1: ∑f:Fin c.nF,#(Dt.filter λ p=>(Sum.inl p:DA (S.Qc E C')⊕Fin c.nR)∈c.mem f)= #Dt:=by
  simp_rw [card_filter];rw[Finset.sum_comm];rw[card_eq_sum_ones];refine sum_congr rfl λ p _=> ?_;obtain⟨f0,hf0,hu⟩:=huniq p;rw[Finset.sum_eq_single f0]
  ·simp[hf0]
  · intro f _ hf
    simp only[ite_eq_right_iff,one_ne_zero]
    intro h
    exact hf (hu f h)
  ·simp
 have hsum2: ∑f:Fin c.nF,∑r∈univ.filter (λ r=>(Sum.inr r:DA (S.Qc E C')⊕Fin c.nR)∈c.mem f),
   (n r:ℝ)= ∑r,wt S c r*n r:=by
  simp_rw [sum_filter]
  rw[Finset.sum_comm]
  refine sum_congr rfl λ r _=> ?_
  rw[<-sum_filter,sum_const,nsmul_eq_mul]
  rfl
 have h3: ∑f:Fin c.nF,(#((S.Qm c tr f).filter λ a=>a.1=x\/a.2=x):ℝ)<=
   ∑f:Fin c.nF,((#(Dt.filter λ p=>(Sum.inl p:DA (S.Qc E C')⊕Fin c.nR)∈c.mem f):ℝ)+
    ∑r∈univ.filter (λ r=>(Sum.inr r:DA (S.Qc E C')⊕Fin c.nR)∈c.mem f),(n r:ℝ)):=
  sum_le_sum λ f _=>by exact_mod_cast h2 f
 rw[sum_add_distrib,hsum2] at h3
 have h4:(∑f:Fin c.nF,(#(Dt.filter λ p=>(Sum.inl p:DA (S.Qc E C')⊕Fin c.nR)∈c.mem f):ℝ))=
   Zl S c x:=by
  unfold Zl;exact_mod_cast hsum1
 linarith
lemma QbD (harc: ∀f,∀a∈S.Qm c tr f,S.Qe a) (hbal: ∀f,S.JO (S.Qm c tr f))
  (x:FV V S.Δ):
  2*(#{f:Fin c.nF | ∃a∈S.Qm c tr f,a.1=x\/a.2=x}:ℝ)<=
   ∑f:Fin c.nF,(#((S.Qm c tr f).filter λ a=>a.1=x\/a.2=x):ℝ):=by
 have:2* #{f:Fin c.nF | ∃a∈S.Qm c tr f,a.1=x\/a.2=x}<=
   ∑f:Fin c.nF,#((S.Qm c tr f).filter λ a=>a.1=x\/a.2=x):=by
  calc _= ∑f∈univ.filter (λ f:Fin c.nF=> ∃a∈S.Qm c tr f,a.1=x\/a.2=x),2:=by
        rw[sum_const,smul_eq_mul];ring
   _<= ∑f∈univ.filter (λ f:Fin c.nF=> ∃a∈S.Qm c tr f,a.1=x\/a.2=x),
         #((S.Qm c tr f).filter λ a=>a.1=x\/a.2=x):=
        sum_le_sum λ f hf=>Qfi (harc f) (hbal f) (by simpa using(mem_filter.1 hf).2)
   _<=_:=sum_le_sum_of_subset (subset_univ _)
 exact_mod_cast this
end QgK
section QiT
variable {S : Qb V}
lemma Qbv (A:Finset (FV V S.Δ×FV V S.Δ)) (k:Fin S.Δ):
  #{v | JC S A v k}<= #(A.filter λ a=>a.1=Sum.inr k\/a.2=Sum.inr k):=by
 let g:V->FV V S.Δ×FV V S.Δ:=λ v=>
  if h:JC S A v k then h.choose else(Sum.inr k,Sum.inr k)
 have hg: ∀v,JC S A v k->g v∈A/\S.base (g v)=some (Sum.inr (v,k)):=by
  intro v h;simp only[g,dif_pos h];exact h.choose_spec
 refine card_le_card_of_injOn g ?_ ?_
 · intro v hv
   simp only[coe_filter,mem_univ,true_and,Set.mem_setOf_eq] at hv
   obtain⟨h1,h2⟩:=hg v hv
   simp only[coe_filter,Set.mem_setOf_eq]
   exact⟨h1,(A2.WY h2).2⟩
 · intro v hv w hw h
   simp only[coe_filter,mem_univ,true_and,Set.mem_setOf_eq] at hv hw
   have:=(hg v hv).2
   rw[h,(hg w hw).2] at this
   simp only[Option.some.injEq,Sum.inr.injEq,Prod.mk.injEq] at this
   exact this.1.symm
lemma Qge (A:Finset (FV V S.Δ×FV V S.Δ)) (hA: ∀a∈A,S.Qe a) (v:V):
  #{w | JE S A v w}+ #{k | JC S A v k}<=
   #(A.filter λ a=>Sum.inl v=el a.1\/Sum.inl v=el a.2):=by
 rw[<-card_disjSum]
 have hne:(A.filter λ a=>Sum.inl v=el a.1\/Sum.inl v=el a.2).Nonempty\/
   #((univ.filter λ w=>JE S A v w).disjSum (univ.filter λ k=>JC S A v k))=0:=by
  by_cases h: #((univ.filter λ w=>JE S A v w).disjSum (univ.filter λ k=>JC S A v k))=0
  ·exact Or.inr h
  left
  obtain⟨x,hx⟩:=Finset.card_pos.1 (Nat.pos_of_ne_zero h)
  rcases x with w | k
  · simp only[inl_mem_disjSum,mem_filter,mem_univ,true_and] at hx
    obtain⟨a,ha,hb⟩:=hx
    refine⟨a,mem_filter.2 ⟨ha, ?_⟩⟩
    rcases A2.Qbl (hA a ha) hb with h | h<;>simp[h,el]
  · simp only[inr_mem_disjSum,mem_filter,mem_univ,true_and] at hx
    obtain⟨a,ha,hb⟩:=hx
    refine⟨a,mem_filter.2 ⟨ha, ?_⟩⟩
    rcases (A2.WY hb).1 with h | h<;>simp[h,el]
 rcases hne with⟨a0,ha0⟩ | h0
 · let g:V⊕Fin S.Δ->FV V S.Δ×FV V S.Δ:=λ x=>match x with
    | Sum.inl w=>if h:JE S A v w then h.choose else a0
    | Sum.inr k=>if h:JC S A v k then h.choose else a0
   refine card_le_card_of_injOn g ?_ ?_
   · intro x hx
     rw[mem_coe] at hx
     simp only[coe_filter,Set.mem_setOf_eq]
     rcases x with w | k
     · simp only[inl_mem_disjSum,mem_filter,mem_univ,true_and] at hx
       simp only[g,dif_pos hx]
       obtain⟨h1,h2⟩:=hx.choose_spec
       refine⟨h1, ?_⟩
       rcases A2.Qbl (hA _ h1) h2 with h | h<;>simp[h,el]
     · simp only[inr_mem_disjSum,mem_filter,mem_univ,true_and] at hx
       simp only[g,dif_pos hx]
       obtain⟨h1,h2⟩:=hx.choose_spec
       refine⟨h1, ?_⟩
       rcases (A2.WY h2).1 with h | h<;>simp[h,el]
   · intro x hx y hy h
     rw[mem_coe] at hx hy
     rcases x with w | k<;>rcases y with w' | k'<;>
      simp only[inl_mem_disjSum,inr_mem_disjSum,mem_filter,mem_univ,true_and] at hx hy<;>
      simp only[g,dif_pos hx,dif_pos hy] at h
     · have e1:=hx.choose_spec.2;rw[h,hy.choose_spec.2] at e1
       simp only[Option.some.injEq,Sum.inl.injEq,Sym2.eq_iff] at e1
       rcases e1 with⟨-,e⟩ | ⟨e1,e2⟩
       ·rw[e]
       ·rw[<-e1,e2]
     ·have e1:=hx.choose_spec.2;rw[h,hy.choose_spec.2] at e1;simp at e1
     ·have e1:=hx.choose_spec.2;rw[h,hy.choose_spec.2] at e1;simp at e1
     · have e1:=hx.choose_spec.2;rw[h,hy.choose_spec.2] at e1
       simp only[Option.some.injEq,Sum.inr.injEq,Prod.mk.injEq] at e1
       rw[e1.2]
 ·rw[h0];exact Nat.zero_le _
lemma QfA (A:Finset (FV V S.Δ×FV V S.Δ)) (hA: ∀a∈A,S.Qe a) (v:V):
  #(A.filter λ a=>a.1=Sum.inl (v,false)\/a.2=Sum.inl (v,false))+
   #(A.filter λ a=>a.1=Sum.inl (v,true)\/a.2=Sum.inl (v,true))<=
   #(A.filter λ a=>Sum.inl v=el a.1\/Sum.inl v=el a.2):=by
 rw[<-card_union_of_disjoint]
 · refine card_le_card λ a ha=> ?_
   simp only[mem_union,mem_filter] at ha⊢
   rcases ha with⟨h1,h | h⟩ | ⟨h1,h | h⟩<;>exact⟨h1,by simp[h,el]⟩
 · rw[disjoint_left]
   intro a h1 h2
   simp only[mem_filter] at h1 h2
   have harc:=hA a h1.1
   obtain⟨⟨x,y⟩,-⟩:=(⟨a,rfl⟩: ∃b,b=a)
   rcases h1.2 with h | h<;>rcases h2.2 with h' | h'
   ·rw[h] at h';simp at h'
   · rcases a with⟨a1,a2⟩;simp only at h h';subst h;subst h'
     simp[Qb.Qe] at harc
   · rcases a with⟨a1,a2⟩;simp only at h h';subst h;subst h'
     simp[Qb.Qe] at harc
   ·rw[h] at h';simp at h'
end QiT
section Trl
variable {S : Qb V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : Qg (FV V S.Δ) (S.Qc E C')} {ψ : Fin c.nW -> FV V S.Δ}
variable {zz : Fin c.nR -> ℕ -> FV V S.Δ}
def WQ (zz:Fin c.nR->ℕ->FV V S.Δ) (r:Fin c.nR) (e:V⊕Fin S.Δ):Finset (Fin c.nR×ℕ):=
 (A2.Qk S c ψ zz c.nR e).filter λ p=>p.1=r
lemma W8 {Q:ℝ} (hI:A2.QN S c ψ zz Q c.nR) (r:Fin c.nR) (e:V⊕Fin S.Δ):
  (#((A2.Qx S c ψ zz r).toFinset.filter λ a=>e=el a.1\/e=el a.2):ℝ)<=
   Qp S c ψ r e + 2 * #(WQ (ψ := ψ) zz r e) := by
 set FP:=WQ (ψ:=ψ) zz r e
 set St:Finset (FV V S.Δ×FV V S.Δ):=if el (A2.es S c ψ r)=e then{(zz r 0,zz r 1)} else ∅
 set En:Finset (FV V S.Δ×FV V S.Δ):=
  if el (A2.et S c ψ r)=e then{(zz r (A2.Ql S c ψ r-1),zz r (A2.Ql S c ψ r))} else ∅
 have hsub:((A2.Qx S c ψ zz r).toFinset.filter λ a=>e=el a.1\/e=el a.2)⊆
   (FP.image λ p=>(zz p.1 p.2,zz p.1 (p.2+1)))∪(FP.image λ p=>(zz p.1 (p.2-1),zz p.1 p.2))∪
   St∪En:=by
  intro a ha
  simp only[mem_filter,List.mem_toFinset] at ha
  obtain⟨hat,h⟩:=ha
  obtain⟨i,hi,rfl⟩:=A2.Zh.1 hat
  have hl5:=A2.W6 (S:=S) (c:=c) (ψ:=ψ) r
  obtain⟨e0,eL⟩:=hI.Zf r r.isLt
  simp only[mem_union,mem_image,FP,WQ,A2.Qk,mem_filter,mem_product,mem_univ,mem_range,
   true_and,Prod.exists,St,En]
  rcases h with h | h
  · by_cases hi0:i=0
    · subst hi0
      left;right
      rw[if_pos (by rw[<-e0];exact h.symm)];simp
    · left;left;left
      exact⟨r,i,⟨⟨by omega,r.isLt,by omega,hi,h.symm⟩,rfl⟩,rfl⟩
  · by_cases hiL:i+1=A2.Ql S c ψ r
    · right
      rw[if_pos (by rw[<-eL,<-hiL];exact h.symm)]
      rw[<-hiL];simp
    · left;left;right
      exact⟨r,i+1,⟨⟨by omega,r.isLt,by omega,by omega,h.symm⟩,rfl⟩,by simp⟩
 have hc:=(card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
  ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
   (Nat.add_le_add card_image_le card_image_le)) le_rfl)) le_rfl))
 have hSt:(#St:ℝ)=if el (A2.es S c ψ r)=e then 1 else 0:=by
  simp only[St];split_ifs<;>simp
 have hEn:(#En:ℝ)=if el (A2.et S c ψ r)=e then 1 else 0:=by
  simp only[En];split_ifs<;>simp
 have hc':(#((A2.Qx S c ψ zz r).toFinset.filter λ a=>e=el a.1\/e=el a.2):ℝ)<=
   #FP+ #FP+ #St+ #En:=by exact_mod_cast hc
 unfold Qp
 linarith
lemma QaU (e:V⊕Fin S.Δ) (g:Fin c.nR->ℝ):
  ∑p∈A2.Qk S c ψ zz c.nR e,g p.1= ∑r,g r* #(WQ (ψ:=ψ) zz r e):=by
 rw[<-sum_fiberwise_of_maps_to (g:=Prod.fst) (t:=univ) (λ _ _=>mem_univ _)]
 refine sum_congr rfl λ r _=> ?_
 rw[mul_comm,<-nsmul_eq_mul,<-sum_const]
 exact sum_congr rfl λ p hp=>by rw[(mem_filter.1 hp).2]
end Trl
section Qjh
variable {S : Qb V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : Qg (FV V S.Δ) (S.Qc E C')} {ψ : Fin c.nW -> FV V S.Δ}
variable {zz : Fin c.nR -> ℕ -> FV V S.Δ} {μ m : ℕ} {β C : ℝ}
lemma Qib (ω:ℝ) (v:V):
  Fx S c ω (Sum.inl v)=Zl S c (Sum.inl (v,false))+Zl S c (Sum.inl (v,true)):=by
 unfold Fx;simp only[om,Sum.elim_inl,one_mul]
 have:(univ.filter λ x:FV V S.Δ=>el x=Sum.inl v)={Sum.inl (v,false),Sum.inl (v,true)}:=by
  ext x;rcases x with⟨u,(_ | _)⟩ | k<;>simp[el,eq_comm]
 rw[this,sum_pair (by simp)]
lemma Qhu (ω:ℝ) (k:Fin S.Δ):Fx S c ω (Sum.inr k)=ω*Zl S c (Sum.inr k):=by
 unfold Fx;simp only[om,Sum.elim_inr]
 have:(univ.filter λ x:FV V S.Δ=>el x=Sum.inr k)={Sum.inr k}:=by
  ext x;rcases x with⟨u,b⟩ | k0<;>simp[el,eq_comm]
 rw[this,sum_singleton]
lemma QfQ {Q:ℝ} (hI:A2.QN S c ψ zz Q c.nR) (r:Fin c.nR):
  ∀a∈(A2.Qx S c ψ zz r).toFinset,S.Qe a:=
 λ a ha=>(A2.Wy hI (List.mem_toFinset.1 ha)).1
lemma Qhw (hS:S.Sub E C') (hG:c.Qn μ m β C) {gT Q:ℝ}
  (hT:S.Zw E C' gT c ψ (A2.Qx S c ψ zz)) (hI:A2.QN S c ψ zz Q c.nR) (ω:ℝ) (v:V):
  2*(J4 S (λ f=>JC S (Q6 S c (A2.Qx S c ψ zz) f)) 0 c.nF v:ℝ)<=
   Fx S c ω (Sum.inl v)+ ∑r,wt S c r*(Qp S c ψ r (Sum.inl v)+2* #(WQ (ψ:=ψ) zz r (Sum.inl v))):=by
 set tr:=A2.Qx S c ψ zz
 set T:FV V S.Δ->Finset (Fin c.nF):=λ x=>univ.filter λ f=> ∃a∈S.Qm c tr f,a.1=x\/a.2=x
 have hsub:((Ico 0 c.nF).filter λ f=>v∈Qr S (JC S (Q6 S c tr f)))⊆
   (T (Sum.inl (v,false))).image Fin.val∪(T (Sum.inl (v,true))).image Fin.val:=by
  intro f hf
  simp only[mem_filter,mem_Ico,Qr,mem_univ,true_and] at hf
  obtain⟨⟨-,hfn⟩,k,a,ha,hb⟩:=hf
  rw[A2.Ze hfn] at ha
  simp only[mem_union,mem_image,T,mem_filter,mem_univ,true_and]
  rcases (A2.WY hb).1 with h | h
  ·right;exact⟨⟨f,hfn⟩,⟨a,ha,Or.inl h⟩,rfl⟩
  ·left;exact⟨⟨f,hfn⟩,⟨a,ha,Or.inr h⟩,rfl⟩
 have hcmt:(J4 S (λ f=>JC S (Q6 S c tr f)) 0 c.nF v:ℝ)<= #(T (Sum.inl (v,false)))+ #(T (Sum.inl (v,true))):=by
  unfold J4;have:=(card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le));exact_mod_cast this
 have harc:=λ f=>(A2.Wg hS hT hG f).1
 have hbal:=λ f=>(A2.Wg hS hT hG f).2.2.1
 have huniq:=hG.2.1
 have hx: ∀x,2*(#(T x):ℝ)<=Zl S c x+ ∑r,wt S c r* #((tr r).toFinset.filter λ a=>a.1=x\/a.2=x):=
  λ x=>(QbD harc hbal x).trans (Jw huniq x)
 have hsplit: ∀r,(#((tr r).toFinset.filter λ a=>a.1=Sum.inl (v,false)\/a.2=Sum.inl (v,false)):ℝ)+
   #((tr r).toFinset.filter λ a=>a.1=Sum.inl (v,true)\/a.2=Sum.inl (v,true))<=
   Qp S c ψ r (Sum.inl v) + 2 * #(WQ (ψ := ψ) zz r (Sum.inl v)) := by
  intro r
  have h1:=QfA _ (QfQ hI r) v
  have h2:=W8 hI r (Sum.inl v)
  have h1':(#((tr r).toFinset.filter λ a=>a.1=Sum.inl (v,false)\/a.2=Sum.inl (v,false)):ℝ)+
   #((tr r).toFinset.filter λ a=>a.1=Sum.inl (v,true)\/a.2=Sum.inl (v,true))<=
   #((tr r).toFinset.filter λ a=>Sum.inl v=el a.1\/Sum.inl v=el a.2):=by exact_mod_cast h1
  linarith
 have hsum: ∑r,wt S c r*(#((tr r).toFinset.filter λ a=>a.1=Sum.inl (v,false)\/a.2=Sum.inl (v,false)):ℝ)+
   ∑r,wt S c r* #((tr r).toFinset.filter λ a=>a.1=Sum.inl (v,true)\/a.2=Sum.inl (v,true))<=
   ∑r,wt S c r*(Qp S c ψ r (Sum.inl v)+2* #(WQ (ψ:=ψ) zz r (Sum.inl v))):=by
  rw[<-sum_add_distrib]
  refine sum_le_sum λ r _=> ?_
  rw[<-mul_add]
  exact mul_le_mul_of_nonneg_left (hsplit r) (ZP r)
 have:=hx (Sum.inl (v,false));have:=hx (Sum.inl (v,true))
 rw[Qib]
 linarith
lemma QhL (hS:S.Sub E C') (hG:c.Qn μ m β C) {gT Q:ℝ}
  (hT:S.Zw E C' gT c ψ (A2.Qx S c ψ zz)) (hI:A2.QN S c ψ zz Q c.nR) {ω:ℝ} (Q9:0<=ω)
  (k:Fin S.Δ):
  ω*(WJ S (λ f=>JC S (Q6 S c (A2.Qx S c ψ zz) f)) 0 c.nF k:ℝ)<=
   Fx S c ω (Sum.inr k)+ ∑r,wt S c r*ω*(Qp S c ψ r (Sum.inr k)+2* #(WQ (ψ:=ψ) zz r (Sum.inr k))):=by
 set tr:=A2.Qx S c ψ zz
 have h1:(WJ S (λ f=>JC S (Q6 S c tr f)) 0 c.nF k:ℝ)<=
   ∑f:Fin c.nF,(#((S.Qm c tr f).filter λ a=>a.1=Sum.inr k\/a.2=Sum.inr k):ℝ):=by
  unfold WJ
  rw[<-range_eq_Ico]
  push_cast
  rw[<-Fin.sum_univ_eq_sum_range (λ f=>(Qw S (JC S (Q6 S c tr f)) k:ℝ))]
  refine sum_le_sum λ f _=> ?_
  rw[A2.Ze f.isLt]
  unfold Qw
  exact_mod_cast Qbv _ k
 have h2:=Jw (tr:=tr) hG.2.1 (Sum.inr k)
 have h3: ∀r,(#((tr r).toFinset.filter λ a=>a.1=Sum.inr k\/a.2=Sum.inr k):ℝ)<=
   Qp S c ψ r (Sum.inr k) + 2 * #(WQ (ψ := ψ) zz r (Sum.inr k)) := by
  intro r
  have:=W8 hI r (Sum.inr k)
  have e:((tr r).toFinset.filter λ a=>a.1=Sum.inr k\/a.2=Sum.inr k)=
    ((tr r).toFinset.filter λ a=>Sum.inr k=el a.1\/Sum.inr k=el a.2):=by
   congr 1;ext a
   constructor
   ·rintro(h | h)<;>simp[h,el]
   · rintro(h | h)
     ·left;rcases a with⟨(⟨u,b⟩ | k'),a2⟩<;>simp_all[el]
     ·right;rcases a with⟨a1,(⟨u,b⟩ | k')⟩<;>simp_all[el]
  rw[e];exact this
 have h4: ∑r,wt S c r*(#((tr r).toFinset.filter λ a=>a.1=Sum.inr k\/a.2=Sum.inr k):ℝ)<=
   ∑r,wt S c r*(Qp S c ψ r (Sum.inr k)+2* #(WQ (ψ:=ψ) zz r (Sum.inr k))):=
  sum_le_sum λ r _=>mul_le_mul_of_nonneg_left (h3 r) (ZP r)
 rw[Qhu]
 have h5: ∑r,wt S c r*ω*(Qp S c ψ r (Sum.inr k)+2* #(WQ (ψ:=ψ) zz r (Sum.inr k)))=
   ω* ∑r,wt S c r*(Qp S c ψ r (Sum.inr k)+2* #(WQ (ψ:=ψ) zz r (Sum.inr k))):=by
  rw[mul_sum];refine sum_congr rfl λ r _=>by ring
 rw[h5,<-mul_add]
 exact mul_le_mul_of_nonneg_left (h1.trans (h2.trans (by linarith))) Q9
end Qjh
section QiE
variable {S : Qb V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : Qg (FV V S.Δ) (S.Qc E C')} {ψ : Fin c.nW -> FV V S.Δ}
variable {zz : Fin c.nR -> ℕ -> FV V S.Δ} {μ m : ℕ} {β C : ℝ}
lemma Jy {Q:ℝ} (hI:A2.QN S c ψ zz Q c.nR) (e:V⊕Fin S.Δ):
  (#((QE c (A2.Qx S c ψ zz)).filter λ a=>e=el a.1\/e=el a.2):ℝ)<=
   ∑r,(Qp S c ψ r e+2* #(WQ (ψ:=ψ) zz r e)):=by
 have h1:((QE c (A2.Qx S c ψ zz)).filter λ a=>e=el a.1\/e=el a.2)=
   univ.biUnion λ r=>(A2.Qx S c ψ zz r).toFinset.filter λ a=>e=el a.1\/e=el a.2:=by
  unfold QE;rw[filter_biUnion]
 rw[h1]
 have:=card_biUnion_le (s:=univ) (t:=λ r=>(A2.Qx S c ψ zz r).toFinset.filter λ a=>e=el a.1\/e=el a.2)
 have h2:(#(univ.biUnion λ r=>(A2.Qx S c ψ zz r).toFinset.filter λ a=>e=el a.1\/e=el a.2):ℝ)<=
   ∑r,(#((A2.Qx S c ψ zz r).toFinset.filter λ a=>e=el a.1\/e=el a.2):ℝ):=by exact_mod_cast this
 exact h2.trans (sum_le_sum λ r _=>W8 hI r e)
lemma sum_pos (e:V⊕Fin S.Δ): ∑r,(Qp S c ψ r e+2*(#(WQ (ψ:=ψ) zz r e):ℝ))=
  ∑r,Qp S c ψ r e+2* #(A2.Qk S c ψ zz c.nR e):=by
 rw[sum_add_distrib,<-mul_sum]
 have:=QaU (ψ:=ψ) (zz:=zz) e (λ _=>(1:ℝ))
 simp only[sum_const,nsmul_eq_mul,mul_one,one_mul] at this
 rw[this]
lemma JX {Q:ℝ} (hI:A2.QN S c ψ zz Q c.nR) (v:V):
  (QM S (S.Zr c (A2.Qx S c ψ zz)) (S.QH c (A2.Qx S c ψ zz)) v:ℝ)<=
   ∑r,Qp S c ψ r (Sum.inl v)+2* #(A2.Qk S c ψ zz c.nR (Sum.inl v)):=by
 unfold QM
 rw[A2.Qav,A2.Jv]
 have h1:=Qge (QE c (A2.Qx S c ψ zz)) (λ a ha=>by simp only[QE,mem_biUnion,mem_univ,true_and,List.mem_toFinset] at ha;obtain⟨r,hr⟩:=ha;exact(A2.Wy hI hr).1) v
 have h2:=Jy hI (Sum.inl v)
 rw[sum_pos] at h2
 have h1':((#{w | JE S (QE c (A2.Qx S c ψ zz)) v w}+
   #{k | JC S (QE c (A2.Qx S c ψ zz)) v k}:ℕ):ℝ)<=
   #((QE c (A2.Qx S c ψ zz)).filter λ a=>Sum.inl v=el a.1\/Sum.inl v=el a.2):=by exact_mod_cast h1
 push_cast at h1'⊢
 linarith
lemma QaQ {Q:ℝ} (hI:A2.QN S c ψ zz Q c.nR) (k:Fin S.Δ):
  (Qw S (S.QH c (A2.Qx S c ψ zz)) k:ℝ)<=
   ∑r,(Qp S c ψ r (Sum.inr k)+2* #(WQ (ψ:=ψ) zz r (Sum.inr k))):=by
 unfold Qw
 rw[A2.Jv]
 have h1:=Qbv (QE c (A2.Qx S c ψ zz)) k
 have h2:=Jy hI (Sum.inr k)
 have e:((QE c (A2.Qx S c ψ zz)).filter λ a=>a.1=Sum.inr k\/a.2=Sum.inr k)=
   ((QE c (A2.Qx S c ψ zz)).filter λ a=>Sum.inr k=el a.1\/Sum.inr k=el a.2):=by
  congr 1;ext a
  constructor
  ·rintro(h | h)<;>simp[h,el]
  · rintro(h | h)
    ·left;rcases a with⟨(⟨u,b⟩ | k'),a2⟩<;>simp_all[el]
    ·right;rcases a with⟨a1,(⟨u,b⟩ | k')⟩<;>simp_all[el]
 rw[e] at h1
 have h1':(#{v | JC S (QE c (A2.Qx S c ψ zz)) v k}:ℝ)<=
   #((QE c (A2.Qx S c ψ zz)).filter λ a=>Sum.inr k=el a.1\/Sum.inr k=el a.2):=by exact_mod_cast h1
 linarith
def Qbw (zz:Fin c.nR->ℕ->FV V S.Δ) (p:Fin c.nR×ℕ):V⊕Fin S.Δ:=
 if p.2=0 then el (zz p.1 1) else if p.2=A2.Ql S c ψ p.1 then el (zz p.1 (A2.Ql S c ψ p.1-1))
 else if cls (zz p.1 p.2)=0 then el (zz p.1 (p.2-1)) else el (zz p.1 (p.2+1))
lemma Wj {a:FV V S.Δ×FV V S.Δ} {v:V} {k:Fin S.Δ}
  (hb:S.base a=some (Sum.inr (v,k))):
  (a.1=Sum.inl (v,true)/\a.2=Sum.inr k)\/(a.1=Sum.inr k/\a.2=Sum.inl (v,false)):=by
 rcases a with⟨(⟨u',(_ | _)⟩ | d),(⟨v',(_ | _)⟩ | e)⟩<;>
  simp only[Qb.base,reduceCtorEq,Option.some.injEq,Sum.inr.injEq,Prod.mk.injEq] at hb<;>
  simp only
 ·obtain⟨rfl,rfl⟩:=hb;simp
 ·obtain⟨rfl,rfl⟩:=hb;simp
lemma Qgx {Q:ℝ} (hI:A2.QN S c ψ zz Q c.nR) (v:V):
  (#{k | S.QH c (A2.Qx S c ψ zz) v k}:ℝ)<=
   ∑r,Qp S c ψ r (Sum.inl v)+ #(A2.Qk S c ψ zz c.nR (Sum.inl v)):=by
 set St:Finset (Fin c.nR×ℕ):=(univ.filter λ r:Fin c.nR=>el (A2.es S c ψ r)=Sum.inl v).image λ r=>(r,0)
 set En:Finset (Fin c.nR×ℕ):=(univ.filter λ r:Fin c.nR=>el (A2.et S c ψ r)=Sum.inl v).image
  λ r=>(r,A2.Ql S c ψ r)
 set FP:=A2.Qk S c ψ zz c.nR (Sum.inl v)
 have hsub:(univ.filter λ k=>S.QH c (A2.Qx S c ψ zz) v k).image Sum.inr⊆
   (St∪En∪FP).image (Qbw (ψ:=ψ) zz):=by
  intro x hx
  simp only[mem_image,mem_filter,mem_univ,true_and] at hx
  obtain⟨k,⟨r,a,ha,hb⟩,rfl⟩:=hx
  obtain⟨i,hi,rfl⟩:=A2.Zh.1 ha
  obtain⟨e0,eL⟩:=hI.Zf r r.isLt
  have hl5:=A2.W6 (S:=S) (c:=c) (ψ:=ψ) r
  simp only[mem_image,mem_union,St,En,FP,A2.Qk,mem_filter,mem_univ,true_and,mem_product,
   mem_range,Prod.exists]
  rcases Wj hb with⟨h1,h2⟩ | ⟨h1,h2⟩
  · simp only at h1 h2
    by_cases hi0:i=0
    · subst hi0
      refine⟨r,0,Or.inl (Or.inl ⟨r,by rw[<-e0,h1];rfl,rfl⟩), ?_⟩
      simp[Qbw,h2,el]
    · refine⟨r,i,Or.inr ⟨by omega,r.isLt,by omega,hi,by rw[h1];rfl⟩, ?_⟩
      simp only[Qbw,if_neg hi0,if_neg (show i≠A2.Ql S c ψ r by omega),h1,cls]
      simp[h2,el]
  · simp only at h1 h2
    by_cases hiL:i+1=A2.Ql S c ψ r
    · refine⟨r,i+1,Or.inl (Or.inr ⟨r,by rw[<-eL,<-hiL,h2];rfl,by rw[hiL]⟩), ?_⟩
      simp only[Qbw,if_neg (show i+1≠0 by omega),if_pos hiL]
      rw[<-hiL,show i+1-1=i by omega,h1];rfl
    · refine⟨r,i+1,Or.inr ⟨by omega,r.isLt,by omega,by omega,by rw[h2];rfl⟩, ?_⟩
      simp only[Qbw,if_neg (show i+1≠0 by omega),if_neg hiL,h2,cls,if_true,
       show i+1-1=i by omega,h1]
      rfl
 have hc:=(card_le_card hsub).trans card_image_le
 rw[card_image_of_injective _ Sum.inr_injective] at hc
 have hc2:=hc.trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
 have hSt: #St<= #{r:Fin c.nR | el (A2.es S c ψ r)=Sum.inl v}:=card_image_le
 have hEn: #En<= #{r:Fin c.nR | el (A2.et S c ψ r)=Sum.inl v}:=card_image_le
 have hends: ∑r,Qp S c ψ r (Sum.inl v)=(#{r:Fin c.nR | el (A2.es S c ψ r)=Sum.inl v}:ℝ)+
   #{r:Fin c.nR | el (A2.et S c ψ r)=Sum.inl v}:=by
  unfold Qp
  rw[sum_add_distrib]
  simp only[sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,mul_one]
 rw[hends]
 have:(#{k | S.QH c (A2.Qx S c ψ zz) v k}:ℝ)<= #St+ #En+ #FP:=by exact_mod_cast hc2
 have h1:(#St:ℝ)<= #{r:Fin c.nR | el (A2.es S c ψ r)=Sum.inl v}:=by exact_mod_cast hSt
 have h2:(#En:ℝ)<= #{r:Fin c.nR | el (A2.et S c ψ r)=Sum.inl v}:=by exact_mod_cast hEn
 linarith
end QiE
section QiB
variable {S : Qb V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : Qg (FV V S.Δ) (S.Qc E C')} {ψ : Fin c.nW -> FV V S.Δ}
variable {zz : Fin c.nR -> ℕ -> FV V S.Δ} {μ m : ℕ} {β C : ℝ}
lemma QiY (hG:c.Qn μ m β C) (f:Fin c.nF):
  #((c.verts f).filter λ g=> ∃y:V×Bool,g=Sum.inl (Sum.inl y))<=2:=by
 obtain⟨-,-,h3,h4,-⟩:=hG
 by_cases hp: ∃p,(Sum.inl p:DA (S.Qc E C')⊕Fin c.nR)∈c.mem f
 · obtain⟨p,hp⟩:=hp
   obtain⟨w,-,hv⟩:=h3 f p hp
   rw[hv]
   refine(card_le_card (t:={Sum.inl p.1.1,Sum.inl p.1.2}) ?_).trans card_le_two
   intro g hg
   simp only[mem_filter,mem_insert,mem_singleton] at hg⊢
   obtain⟨hm,y,hy⟩:=hg
   rcases hm with h | h | h
   ·exact Or.inl h
   ·exact Or.inr h
   ·rw[h] at hy;simp at hy
 · push Not at hp
   have:=h4 f (λ a ha=>by
    rcases a with p | r
    ·exact absurd ha (hp p)
    ·exact⟨r,rfl⟩)
   refine(card_le_card ?_).trans (this.trans (by norm_num))
   intro g hg
   simp only[mem_filter] at hg⊢
   obtain⟨y,rfl⟩:=hg.2
   exact⟨hg.1,_,rfl⟩
lemma Qfs {hstar cV cC ω:ℝ} (hI:QaF S c ψ zz ω hstar cV cC c.nR)
  (hψr: ∀w v,el (ψ w)=Sum.inl v->Qt S v<=hstar) (f:Fin c.nF) (x:V)
  (hx: ∃k,JC S (S.Qm c (A2.Qx S c ψ zz) f) x k) (hu:hstar<Qt S x):
  ∃b,(Sum.inl (Sum.inl (x,b)):FV V S.Δ⊕Fin c.nW)∈c.verts f:=by
 obtain⟨k,a,ha,hb⟩:=hx
 obtain⟨α,hα,hmatch⟩:=A2.Zg.1 ha
 rcases α with p | r
 · simp only at hmatch
   subst hmatch
   rcases Wj hb with⟨h1,-⟩ | ⟨-,h2⟩
   ·exact⟨true,by have:=A2.QP (c:=c) hα;simpa[Qg.src,h1] using this⟩
   ·exact⟨false,by have:=A2.QO (c:=c) hα;simpa[Qg.tgt,h2] using this⟩
 · simp only at hmatch
   obtain⟨i,hi,rfl⟩:=A2.Zh.1 hmatch
   obtain⟨e0,eL⟩:=hI.base.Zf r r.isLt
   rcases Wj hb with⟨h1,-⟩ | ⟨-,h2⟩
   · simp only at h1
     by_cases hi0:i=0
     · subst hi0
       rw[e0] at h1
       unfold A2.es at h1
       rcases hrs:c.rs r with y | w<;>rw[hrs] at h1<;>
        simp only[Qb.Qy,Sum.elim_inl,id,Sum.elim_inr] at h1
       ·subst h1;exact⟨true,by have:=A2.QP (c:=c) hα;simpa[Qg.src,hrs] using this⟩
       ·exact absurd (hψr w x (by rw[h1];rfl)) (not_le.2 hu)
     ·exact absurd (hI.restr r r.isLt i (by omega) hi x (by rw[h1];rfl)) (not_le.2 hu)
   · simp only at h2
     by_cases hiL:i+1=A2.Ql S c ψ r
     · rw[hiL,eL] at h2
       unfold A2.et at h2
       rcases hrt:c.rt r with y | w<;>rw[hrt] at h2<;>
        simp only[Qb.Qy,Sum.elim_inl,id,Sum.elim_inr] at h2
       ·subst h2;exact⟨false,by have:=A2.QO (c:=c) hα;simpa[Qg.tgt,hrt] using this⟩
       ·exact absurd (hψr w x (by rw[h2];rfl)) (not_le.2 hu)
     ·exact absurd (hI.restr r r.isLt (i+1) (by omega) (by omega) x (by rw[h2];rfl)) (not_le.2 hu)
lemma QeX (hG:c.Qn μ m β C) {hstar lam cV cC ω:ℝ} (hI:QaF S c ψ zz ω hstar cV cC c.nR)
  (hψr: ∀w v,el (ψ w)=Sum.inl v->Qt S v<=hstar) (WI: ∀v,Qt S v<=lam)
  (Wu:0<=hstar) (hsl:hstar<=lam) (f:Fin c.nF)
  (hX: #(Qr S (JC S (S.Qm c (A2.Qx S c ψ zz) f)))<=10):
  ∑x∈Qr S (JC S (S.Qm c (A2.Qx S c ψ zz) f)),Qt S x<=2*lam+8*hstar:=by
 set X:=Qr S (JC S (S.Qm c (A2.Qx S c ψ zz) f))
 set U:=X.filter λ x=>hstar<Qt S x
 have hU: #U<=2:=by
  let g:V->FV V S.Δ⊕Fin c.nW:=λ x=>
   if h: ∃b,(Sum.inl (Sum.inl (x,b)):FV V S.Δ⊕Fin c.nW)∈c.verts f then Sum.inl (Sum.inl (x,h.choose))
   else Sum.inl (Sum.inl (x,false))
  refine le_trans (card_le_card_of_injOn g ?_ ?_) (QiY hG f)
  · intro x hx
    simp only[U,X,coe_filter,Qr,mem_univ,true_and,Set.mem_setOf_eq] at hx
    have hb:=Qfs hI hψr f x (by simpa using hx.1) hx.2
    simp only[coe_filter,Set.mem_setOf_eq,g,dif_pos hb]
    exact⟨hb.choose_spec,_,rfl⟩
  · intro x _ y _ h
    simp only[g] at h
    split_ifs at h<;>simp_all
 have hsplit:=sum_filter_add_sum_filter_not X (λ x=>hstar<Qt S x) (Qt S)
 have h1: ∑x∈U,Qt S x<= #U*lam:=by
  rw[<-nsmul_eq_mul];exact sum_le_card_nsmul _ _ _ λ x _=>WI x
 have h2: ∑x∈X.filter (λ x=> ¬hstar<Qt S x),Qt S x<= #(X.filter λ x=> ¬hstar<Qt S x)*hstar:=by
  rw[<-nsmul_eq_mul];exact sum_le_card_nsmul _ _ _ λ x hx=>not_lt.1 (mem_filter.1 hx).2
 have hc:=card_filter_add_card_filter_not (s:=X) (λ x=>hstar<Qt S x)
 have hU':(#U:ℝ)<=2:=by exact_mod_cast hU
 have hX':(#U:ℝ)+ #(X.filter λ x=> ¬hstar<Qt S x)<=10:=by
  have: #U+ #(X.filter λ x=> ¬hstar<Qt S x)<=10:=by rw[hc];exact hX
  exact_mod_cast this
 have hU0:(0:ℝ)<= #U:=Nat.cast_nonneg _
 rw[<-hsplit]
 nlinarith
end QiB
section QiJ
variable {S : Qb V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : Qg (FV V S.Δ) (S.Qc E C')} {ψ : Fin c.nW -> FV V S.Δ}
variable {zz : Fin c.nR -> ℕ -> FV V S.Δ}
lemma Qel (A:Finset (FV V S.Δ×FV V S.Δ)) (hA: ∀a∈A,S.Qe a) (hb:S.JO A):
  3* #(Qr S (JC S A))<=2* #A:=by
 have c0:=Wa.ZH A hA hb 0
 have c1:=Wa.ZH A hA hb 1
 have c2:=Wa.ZH A hA hb 2
 have s0:=Wa.Z7 A hA 0 (by norm_num)
 have s1:=Wa.Z7 A hA 1 (by norm_num)
 have s2:=Wa.Z7 A hA 2 (by norm_num)
 norm_num at s0 s1 s2
 have htot: #A= #(A.filter λ a=>cls a.1=0)+ #(A.filter λ a=>cls a.1=1)+
   #(A.filter λ a=>cls a.1=2):=by
  rw[card_eq_sum_card_fiberwise (f:=λ a=>cls a.1) (t:=range 3)]
  ·simp[sum_range_succ]
  · intro a ha
    simp only[mem_coe,mem_range]
    exact Zm a.1
 have hcomp: #(A.filter λ a=>cls a.1=0)+ #(A.filter λ a=> ¬cls a.1=0)= #A:=
  card_filter_add_card_filter_not _
 have hC:=Wa.Qeu A hA
 have hX: #(Qr S (JC S A))<= #{p:V×Fin S.Δ | JC S A p.1 p.2}:=by
  refine(card_le_card (t:=(univ.filter λ p:V×Fin S.Δ=>JC S A p.1 p.2).image Prod.fst) ?_).trans
   card_image_le
  intro v hv;simp only[Qr,mem_filter,mem_univ,true_and,mem_image] at hv⊢;obtain⟨k,hk⟩:=hv;exact⟨(v,k),hk,rfl⟩
 omega
lemma Qc8 {μ m:ℕ} {β C gT:ℝ} (hG:c.Qn μ m β C) (hT:S.Zw E C' gT c ψ (A2.Qx S c ψ zz)):
  ∑f:Fin c.nF,(#(S.Qm c (A2.Qx S c ψ zz) f):ℝ)<=
   Fintype.card (DA (S.Qc E C'))+ ∑r,(A2.Ql S c ψ r:ℝ)*wt S c r:=by
 set w:DA (S.Qc E C')⊕Fin c.nR->ℝ:=λ α=>Sum.elim (λ _=>1) (λ r=>(A2.Ql S c ψ r:ℝ)) α
 have h1: ∀f,(#(S.Qm c (A2.Qx S c ψ zz) f):ℝ)<= ∑α∈c.mem f,w α:=by
  intro f;unfold Qb.Qm;refine(Nat.cast_le.2 card_biUnion_le).trans ?_;push_cast;refine sum_le_sum λ α _=> ?_;rcases α with p | r
  ·simp[w]
  · simp only[w,Sum.elim_inr]
    exact_mod_cast(List.toFinset_card_le _).trans (le_of_eq (A2.Qay r))
 have h2: ∑f:Fin c.nF,∑α∈c.mem f,w α= ∑α,w α* #{f | α∈c.mem f}:=by
  have e: ∀f,∑α∈c.mem f,w α= ∑α,if α∈c.mem f then w α else 0:=λ f=>by
   rw[<-sum_filter];congr 1;ext;simp
  simp_rw [e];rw[sum_comm];refine sum_congr rfl λ α _=> ?_;rw[<-sum_filter,sum_const,nsmul_eq_mul];ring
 have h3: ∀p:DA (S.Qc E C'),#{f | (Sum.inl p:DA (S.Qc E C')⊕Fin c.nR)∈c.mem f}=1:=by
  intro p;obtain⟨f0,hf0,hu⟩:=hG.2.1 p;rw[card_eq_one];refine⟨f0, ?_⟩;ext f;simp only[mem_filter,mem_univ,true_and,mem_singleton];exact⟨λ h=>hu f h,λ h=>h▸hf0⟩
 calc ∑f:Fin c.nF,(#(S.Qm c (A2.Qx S c ψ zz) f):ℝ)<= ∑f:Fin c.nF,∑α∈c.mem f,w α:=
       sum_le_sum λ f _=>h1 f
  _=_:=h2
  _=Fintype.card (DA (S.Qc E C'))+ ∑r,(A2.Ql S c ψ r:ℝ)*wt S c r:=by
       rw[Fintype.sum_sum_type]
       simp only[w,Sum.elim_inl,Sum.elim_inr,one_mul,h3,Nat.cast_one,mul_one,sum_const,card_univ,
        nsmul_eq_mul]
       rfl
lemma Qfg: ∑v,(∑r,Qp S c ψ r (Sum.inl v)+2*(#(A2.Qk S c ψ zz c.nR (Sum.inl v)):ℝ))<=
  10*c.nR:=by
 rw[sum_add_distrib,sum_comm,<-mul_sum]
 have hb: ∑r,∑v,Qp S c ψ r (Sum.inl v)<= ∑_r:Fin c.nR,(2:ℝ):=
  sum_le_sum λ r _=>QaT r Sum.inl Sum.inl_injective
 have hc: ∑v,(#(A2.Qk S c ψ zz c.nR (Sum.inl v)):ℝ)<=4* ∑_r:Fin c.nR,(1:ℝ):=by
  have e: ∀v,(#(A2.Qk S c ψ zz c.nR (Sum.inl v)):ℝ)= ∑p∈A2.Qk S c ψ zz c.nR (Sum.inl v),(1:ℝ):=by
   intro v;simp
  simp_rw [e,JP]
  refine(Wt (FA (S:=S) (c:=c) (ψ:=ψ) c.nR) (λ v p=>el (zz p.1 p.2)=Sum.inl v)
   (λ a b b' h1 h2=>Sum.inl_injective (h1.symm.trans h2)) (λ _=>(1:ℝ)) (λ _=>zero_le_one)).trans ?_
  exact QeW c.nR (λ _=>1) (λ _=>zero_le_one)
 simp only[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hb hc
 linarith
end QiJ
end E4
end T8
end
end Qa.Qd
end
section
namespace Qa.Qd
open Finset
open scoped Classical
noncomputable section
namespace T8
namespace E4
variable {V : Type} [Fintype V]
def QfX {S:Qb V} {D:FV V S.Δ->FV V S.Δ->Prop} (c:Qg (FV V S.Δ) D) (g:FV V S.Δ⊕Fin c.nW):ℕ:=
 Sum.elim cls (λ _=>0) g
def Qc9 {S:Qb V} {D:FV V S.Δ->FV V S.Δ->Prop} (c:Qg (FV V S.Δ) D) (r:Fin c.nR):ℕ:=
 3+(QfX c (c.rt r)+3-QfX c (c.rs r)) % 3
lemma QhY {S:Qb V} {E:V->V->Prop} {C':V->Fin S.Δ->Prop} {c:Qg (FV V S.Δ) (S.Qc E C')}
  {ψ:Fin c.nW->FV V S.Δ} (hψ0: ∀w,cls (ψ w)=0) (r:Fin c.nR):
  A2.Ql S c ψ r=Qc9 c r:=by
 unfold A2.Ql ZV A2.es A2.et Qc9 QfX
 rcases c.rs r with x | w<;>rcases c.rt r with y | w'<;>simp[Qb.Qy,hψ0]
structure ZB (S:Qb V) (E:V->V->Prop) (C':V->Fin S.Δ->Prop) where
 c:Qg (FV V S.Δ) (S.Qc E C')
 μ:ℕ
 m:ℕ
 β:ℝ
 C:ℝ
 hG:c.Qn μ m β C
 Qbx:1<=μ
 B:ℝ
 BX:ℝ
 nR:ℝ
 P:ℝ
 ZA:QaY c BX
 QeA:0<=BX
 hB:QfU c B
 hnW:(c.nW:ℝ)<=B
 hnR:(c.nR:ℝ)<=nR
 hP:(Fintype.card (DA (S.Qc E C')):ℝ)+ ∑r,(Qc9 c r:ℝ)*wt S c r<=3*P
def Qaa {S:Qb V} {E:V->V->Prop} {C':V->Fin S.Δ->Prop} (X:ZB S E C') (L:ℕ) (N:ℝ):ℝ:=
 4*L*X.P+10*X.nR+2*N
section QiC
variable {S : Qb V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : Qg (FV V S.Δ) (S.Qc E C')} {ψ : Fin c.nW -> FV V S.Δ}
variable {zz : Fin c.nR -> ℕ -> FV V S.Δ} {ω : ℝ}
lemma QdR (Q9:1<=ω) (k:ℕ) (e:V⊕Fin S.Δ):
  ∑r,Qp S c ψ r e+2*(#(A2.Qk S c ψ zz k e):ℝ)<=Q4 S c ψ zz ω k e:=by
 unfold Q4
 have h1:=Qeh (c:=c) Q9 e
 have h2: ∑r,Qp S c ψ r e<= ∑r,(1+wt S c r*om S ω e)*Qp S c ψ r e:=
  sum_le_sum λ r _=>by
   linarith[mul_nonneg (mul_nonneg (ZP (S:=S) (c:=c) r) (QaH (S:=S) Q9 e))
    (Ww (S:=S) (c:=c) (ψ:=ψ) r e)]
 have h3:2*(#(A2.Qk S c ψ zz k e):ℝ)<= ∑p∈A2.Qk S c ψ zz k e,2*(1+wt S c p.1*om S ω e):=by
  have: ∑p∈A2.Qk S c ψ zz k e,(2:ℝ)<= ∑p∈A2.Qk S c ψ zz k e,2*(1+wt S c p.1*om S ω e):=
   sum_le_sum λ p _=>by have:=ZP (S:=S) (c:=c) p.1;have:=QaH (S:=S) Q9 e;linarith[mul_nonneg ‹0<=wt S c p.1› ‹0<=om S ω e›]
  rw[sum_const,nsmul_eq_mul] at this;linarith
 linarith
lemma QdT (ω:ℝ) (e:V⊕Fin S.Δ):Q4 S c ψ zz ω c.nR e=
  Fx S c ω e+ ∑r,(1+wt S c r*om S ω e)*(Qp S c ψ r e+2* #(WQ (ψ:=ψ) zz r e)):=by
 unfold Q4
 rw[QaU (ψ:=ψ) (zz:=zz) e (λ r=>2*(1+wt S c r*om S ω e))]
 rw[add_assoc,<-sum_add_distrib]
 congr 1;refine sum_congr rfl λ r _=>by ring
end QiC
lemma Qgz {E1 E2:V->V->Prop} {C1 C2:V->Fin S.Δ->Prop} (v:V):
  (QM S (λ u w=>E1 u w\/E2 u w) (λ u k=>C1 u k\/C2 u k) v:ℝ)<=
   QM S E1 C1 v+QM S E2 C2 v:=by
 unfold QM
 have a:=card_union_le (univ.filter λ w=>E1 v w) (univ.filter λ w=>E2 v w)
 have b:=card_union_le (univ.filter λ k=>C1 v k) (univ.filter λ k=>C2 v k)
 rw[<-filter_or] at a b
 push_cast
 have a':(#{w | E1 v w\/E2 v w}:ℝ)<= #{w | E1 v w}+ #{w | E2 v w}:=by
  exact_mod_cast a
 have b':(#{k | C1 v k\/C2 v k}:ℝ)<= #{k | C1 v k}+ #{k | C2 v k}:=by
  exact_mod_cast b
 linarith
lemma QfO {C1 C2:V->Fin S.Δ->Prop} (k:Fin S.Δ):
  (Qw S (λ u k=>C1 u k\/C2 u k) k:ℝ)<=Qw S C1 k+Qw S C2 k:=by
 unfold Qw
 have b:=card_union_le (univ.filter λ v=>C1 v k) (univ.filter λ v=>C2 v k)
 rw[<-filter_or] at b
 have b':(#{v | C1 v k\/C2 v k}:ℝ)<= #{v | C1 v k}+ #{v | C2 v k}:=by
  exact_mod_cast b
 convert b' using 3;ext;simp
lemma Qd3 (S:Qb V) (v:V):S.Qs v\/S.QK v:=by
 unfold Qb.Qs Qb.QK
 cases S.Qj<;>cases S.side v<;>simp
structure Qca (S:Qb V) {E:V->V->Prop} {C':V->Fin S.Δ->Prop} (X:ZB S E C')
  (L:ℕ) (gD gC N Qu QD ZM ZS hstar lam ac dmin:ℝ):Prop where
 hL:Odd L
 ZD:3<=L
 ZR: ∀v,dmin<=(S.H.degree v:ℝ)
 hcA:dmin<=(#{u | S.Qs u}:ℝ)
 WN: ∀k,(#{v | S.Qs v/\k∉S.P v}:ℝ)<=ac/\
  (#{v | S.QK v/\k∉S.P v}:ℝ)<=ac
 WI: ∀v,Qt S v<=lam
 Wu:0<hstar
 QfD:0<=ac
 J5:0<=gD
 hsl:hstar<=lam
 JM:(1+X.μ)*(2*X.BX+X.B)<=Qu-gD
 fixC:(1+X.μ*(((L:ℝ)-1)/2))*X.BX<=QD-gC
 psi:2*X.μ*X.B+X.B<dmin-S.Δ*ac/hstar
 Qiv:Qei X.μ (((L:ℝ)-1)/2) hstar (Qu-gD) (QD-gC) (dmin-ac) (S.Δ-2*lam) X.BX
  (6*X.P+10*X.nR) (3*(((L:ℝ)-1)/2)*X.P+5*X.nR) (S.Δ*ac/hstar)
 QeF:0<ZM
 QcH:0<ZS
 Qa9:ZM+4<=Qu
 Qbr:ZS+((L:ℝ)+1)*(10/2)<=QD
 c0:(10:ℝ)+(2*lam+8*hstar)+10*((Qu+(gD+(2*X.BX+X.B)))/2)+
  (Qaa X L N/2)/ZS<S.Δ
 path:JG S L Qu (Qaa X L N) (Qaa X L N/ZM+2*(2*ac+QD)) (10*(L+2))
set_option maxHeartbeats 4000000 in
theorem Qjc (S:Qb V) {E:V->V->Prop} {C':V->Fin S.Δ->Prop} (X:ZB S E C') (L:ℕ)
  {gD gC N Qu QD ZM ZS hstar lam ac dmin:ℝ}
  (hb:Qca S X L gD gC N Qu QD ZM ZS hstar lam ac dmin)
  (hS:S.Sub E C') (hDv: ∀v,(QM S E C' v:ℝ)<=gD) (hDc: ∀k,(Qw S C' k:ℝ)<=gC)
  (hDt:((tot E:ℕ):ℝ)+ #{p:V×Fin S.Δ | C' p.1 p.2}<=2*N)
  (hDc':(#{p:V×Fin S.Δ | C' p.1 p.2}:ℝ)<=N):
  ∃(Re:V->V->Prop) (Rc:V->Fin S.Δ->Prop),S.Sub Re Rc/\S.Zb Re Rc/\
   (∀u v,Re u v-> ¬E u v)/\(∀v k,Rc v k-> ¬C' v k)/\S.Dg2 Re Rc Qu QD/\
   ((tot Re:ℕ):ℝ)<=Qaa X L N/\
   ∀(J1:V->V->Prop) (J2:V->Fin S.Δ->Prop),S.Sub J1 J2->S.Zb J1 J2->
    (∀u v,J1 u v->E u v)->(∀v k,J2 v k->C' v k)->
    S.Wd (λ u v=>Re u v\/J1 u v) (λ v k=>Rc v k\/J2 v k):=by
 obtain⟨c,μ,m,β,C,hG,Qbx,B,BX,nR,P,ZA,QeA,hB,hnW,hnR,hP⟩:=X
 simp only[Qaa] at hb⊢
 set ω:ℝ:=((L:ℝ)-1)/2 with hωdef
 have ZD:(3:ℝ)<=L:=by exact_mod_cast hb.ZD
 have Q9:1<=ω:=by rw[hωdef];linarith
 have hB0:0<=B:=le_trans (Nat.cast_nonneg _) hnW
 have hlam0:0<=lam:=le_trans hb.Wu.le hb.hsl
 have hN0:0<=N:=le_trans (Nat.cast_nonneg _) hDc'
 have hwnn:0<= ∑r,wt S c r:=sum_nonneg λ r _=>ZP r
 have hP0:0<=P:=by
  have:(0:ℝ)<=Fintype.card (DA (S.Qc E C')):=Nat.cast_nonneg _;have:0<= ∑r,(Qc9 c r:ℝ)*wt S c r:=sum_nonneg λ r _=>mul_nonneg (Nat.cast_nonneg _) (ZP r);linarith
 have hM:=QaR (S:=S) S.Qs (λ k=>(hb.WN k).1) hb.Wu
 have hres:(#{u | S.Qs u}:ℝ)<= #{u | S.Qs u/\Qt S u<=hstar}+
   #{v | S.Qs v/\hstar<Qt S v}:=by
  have: #{u | S.Qs u}<= #{u | S.Qs u/\Qt S u<=hstar}+
    #{v | S.Qs v/\hstar<Qt S v}:=by
   refine(card_le_card ?_).trans (card_union_le _ _)
   intro u hu;simp only[mem_filter,mem_univ,true_and,mem_union] at hu⊢
   by_cases h:Qt S u<=hstar
   ·exact Or.inl ⟨hu,h⟩
   ·exact Or.inr ⟨hu,not_le.1 h⟩
  exact_mod_cast this
 obtain⟨ψ,hψ,hψA,hψr,hψ0⟩:=Qea (S:=S) (hstar:=hstar) hG hB hB0 (by
  have:=hb.psi;have:=hb.hcA;linarith)
 have hBaux: ∀w:Fin c.nW,(QQ c (Sum.inr w):ℝ)<=B:=λ w=>by
  unfold QQ;push_cast;exact(A2.Qc3 (Sum.inr w)).trans (hB w)
 have hPell:(Fintype.card (DA (S.Qc E C')):ℝ)+ ∑r,(A2.Ql S c ψ r:ℝ)*wt S c r<=3*P:=by
  simp_rw [QhY hψ0];exact hP
 have hellsum: ∑r,(A2.Ql S c ψ r:ℝ)<=5*nR:=by
  have: ∑r,(A2.Ql S c ψ r:ℝ)<= ∑_r:Fin c.nR,(5:ℝ):=
   sum_le_sum λ r _=>by exact_mod_cast A2.W6 (S:=S) (c:=c) (ψ:=ψ) r
  simp only[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at this;linarith
 have hSVn:2*(Fintype.card (DA (S.Qc E C')):ℝ)+ ∑r,2*(A2.Ql S c ψ r:ℝ)*(1+wt S c r)<=
   6*P+10*nR:=by
  have e: ∑r,2*(A2.Ql S c ψ r:ℝ)*(1+wt S c r)=
    2* ∑r,(A2.Ql S c ψ r:ℝ)+2* ∑r,(A2.Ql S c ψ r:ℝ)*wt S c r:=by
   rw[mul_sum,mul_sum,<-sum_add_distrib];exact sum_congr rfl λ r _=>by ring
  rw[e];linarith
 have hSCn:ω*(Fintype.card (DA (S.Qc E C')):ℝ)+ ∑r,(A2.Ql S c ψ r:ℝ)*(1+wt S c r*ω)<=
   3*ω*P+5*nR:=by
  have e: ∑r,(A2.Ql S c ψ r:ℝ)*(1+wt S c r*ω)=
    ∑r,(A2.Ql S c ψ r:ℝ)+ω* ∑r,(A2.Ql S c ψ r:ℝ)*wt S c r:=by
   rw[mul_sum,<-sum_add_distrib];exact sum_congr rfl λ r _=>by ring
  rw[e]
  have:=mul_le_mul_of_nonneg_left hPell (by linarith:(0:ℝ)<=ω)
  linarith
 obtain⟨zz,hI⟩:=Qdq (ω:=ω) hG hψ ZA (QhK hb.ZR hb.hcA hb.WN hb.WI hb.QfD hlam0) hb.Qiv
  hM (QaR (S:=S) S.QK (λ k=>(hb.WN k).2) hb.Wu) hSVn hSCn (λ v=>(Qfl hG hψ ZA hBaux hB0 v).trans hb.JM)
  (λ k=>(Qfh hG Qbx hψA ZA Q9 k).trans hb.fixC)
 set tr:=A2.Qx S c ψ zz with htr
 have hI0:=hI.base
 have hchiV: ∀v,∑r,Qp S c ψ r (Sum.inl v)+2*(#(A2.Qk S c ψ zz c.nR (Sum.inl v)):ℝ)<=Qu-gD:=
  λ v=>(QdR Q9 _ _).trans (hI.Qu v)
 have hchiC: ∀k,∑r,Qp S c ψ r (Sum.inr k)+2*(#(A2.Qk S c ψ zz c.nR (Sum.inr k)):ℝ)<=QD-gC:=
  λ k=>(QdR Q9 _ _).trans (hI.QD k)
 have hT:S.Zw E C' (max (Qu-gD) (QD-gC)) c ψ tr:=by
  refine⟨hψ, ?_, ?_,λ f=>A2.Qin hG hψ hI0 f, ?_⟩
  · intro r
    have hl3:=A2.Jx (S:=S) (c:=c) (ψ:=ψ) r
    have hl5:=A2.W6 (S:=S) (c:=c) (ψ:=ψ) r
    refine⟨A2.Qb7 hI0 r.isLt,by rw[A2.Qay];exact hl3,by rw[A2.Qay];exact hl5,
     A2.Qcc r, ?_, ?_,λ a ha=>A2.Wy hI0 ha⟩
    ·rw[A2.QcO,(hI0.Zf r r.isLt).1];rfl
    ·rw[A2.Qc7,(hI0.Zf r r.isLt).2];rfl
  · intro r r' a a' ha ha' h
    exact A2.QaP hI0 ha ha' h
  · refine⟨λ v=> ?_,λ k=> ?_⟩
    · have:=JX hI0 v
      unfold QM at this;push_cast at this
      have:=hchiV v
      linarith[le_max_left (Qu-gD) (QD-gC)]
    · have h1:=QaQ hI0 k
      rw[sum_pos] at h1
      unfold Qw at h1
      have:=hchiC k
      linarith[le_max_right (Qu-gD) (QD-gC)]
 have hSaux:S.Sub (S.Zr c tr) (S.QH c tr):=by
  rw[A2.Qav,A2.Jv];exact Qgq (λ a ha=>(A2.Jj hT ha).1)
 obtain⟨F0e,hF0e⟩: ∃F0e:V->V->Prop,F0e=λ u v=>E u v\/S.Zr c tr u v:=⟨_,rfl⟩
 obtain⟨F0c,hF0c⟩: ∃F0c:V->Fin S.Δ->Prop,F0c=λ v k=>C' v k\/S.QH c tr v k:=⟨_,rfl⟩
 set F0w:V->ℝ:=λ v=>(QM S E C' v:ℝ)+ ∑r,Qp S c ψ r (Sum.inl v)+
  2*(#(A2.Qk S c ψ zz c.nR (Sum.inl v)):ℝ) with hF0w
 have hF0:S.Sub F0e F0c:=by
  subst hF0e hF0c;constructor
  · intro u v h
    rcases h with h | h
    ·obtain⟨a,b⟩:=hS.1 u v h;exact⟨a,Or.inl b⟩
    ·obtain⟨a,b⟩:=hSaux.1 u v h;exact⟨a,Or.inr b⟩
  · intro v k h
    rcases h with h | h
    ·exact hS.2 v k h
    ·exact hSaux.2 v k h
 have hends_v: ∀v,∑r,Qp S c ψ r (Sum.inl v)<=2*BX+B:=by
  intro v;have:=A2.Qdy hψ ZA hB hB0 v;unfold Qp;rw[sum_add_distrib];simp only[sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,mul_one];exact this
 have hsumX: ∑f∈range c.nF,(#(Qr S (JC S (Q6 S c tr f))):ℝ)<=2*P:=by
  rw[<-Fin.sum_univ_eq_sum_range (λ f=>(#(Qr S (JC S (Q6 S c tr f))):ℝ))]
  have h1: ∀f:Fin c.nF,3*(#(Qr S (JC S (Q6 S c tr f))):ℝ)<=2* #(S.Qm c tr f):=by
   intro f;rw[A2.Ze f.isLt];obtain⟨ha,-,hbal,-⟩:=A2.Wg hS hT hG f;exact_mod_cast Qel _ ha hbal
  have h2:=Qc8 hG hT
  have h3:3* ∑f:Fin c.nF,(#(Qr S (JC S (Q6 S c tr f))):ℝ)<=2* ∑f:Fin c.nF,(#(S.Qm c tr f):ℝ):=by
   rw[mul_sum,mul_sum];exact sum_le_sum λ f _=>h1 f
  linarith
 have hH:Qd7 S L 10 Qu QD ZM ZS F0e F0c F0w (λ f=>JE S (Q6 S c tr f)) (λ f=>JC S (Q6 S c tr f))
   c.nF (4*L*P+10*nR+2*N) ((4*L*P+10*nR+2*N)/2) (gD+(2*BX+B))
   (2*lam+8*hstar):=by
  refine⟨hb.ZD,hF0, ?_, ?_, ?_, ?_, ?_, ?_,hb.QeF,hb.QcH,hb.Qa9, ?_, ?_, ?_⟩
  · intro v
    have h1:=Qgz (S:=S) (E1:=E) (E2:=S.Zr c tr) (C1:=C') (C2:=S.QH c tr) v
    rw[<-hF0e,<-hF0c] at h1
    have h2:=JX hI0 v
    rw[<-htr] at h2
    simp only[hF0w];linarith
  · intro v
    have:=Ww (S:=S) (c:=c) (ψ:=ψ)
    simp only[hF0w]
    have:0<= ∑r,Qp S c ψ r (Sum.inl v):=sum_nonneg λ r _=>Ww r _
    positivity
  · intro v
    have h1:(#{k | F0c v k}:ℝ)<= #{k | C' v k}+
      #{k | S.QH c tr v k}:=by
     have:=card_union_le (univ.filter λ k=>C' v k) (univ.filter λ k=>S.QH c tr v k)
     rw[<-filter_or] at this
     have e:(univ.filter λ k=>F0c v k)=univ.filter λ k=>C' v k\/S.QH c tr v k:=by
      subst hF0c;ext;simp
     rw[e];exact_mod_cast this
    have h2:=Qgx hI0 v
    rw[<-htr] at h2
    have h3:=hDv v
    have h4:(#{k | C' v k}:ℝ)<=QM S E C' v:=by
     unfold QM;push_cast;linarith[(Nat.cast_nonneg _:(0:ℝ)<= #{w | E v w})]
    have h5:=hends_v v
    simp only[hF0w];linarith
  · intro f hf
    obtain⟨a1,a2,a3,-,a5,a6⟩:=A2.Ja hS hG hT hf
    have hX10: #(Qr S (JC S (Q6 S c tr f)))<=10:=by
     rw[A2.Ze hf];exact(Wa.Qdu hS hG hT ⟨f,hf⟩).2.2
    refine⟨a1,a2,a3,hX10,λ u v h=>by rw[hF0e];exact a5 u v h,
     λ v k h=>by rw[hF0c];exact a6 v k h, ?_⟩
    have:=QeX hG hI hψr hb.WI hb.Wu.le hb.hsl ⟨f,hf⟩ (by rw[<-A2.Ze hf];exact hX10)
    rw[A2.Ze hf];exact this
  · have h1: ∑v,F0w v<=2*N+10*nR:=by
     simp only[hF0w];rw[sum_add_distrib,sum_add_distrib]
     have e1: ∑v,(QM S E C' v:ℝ)=(tot E:ℝ)+ #{p:V×Fin S.Δ | C' p.1 p.2}:=by
      have:=QcD S E C';unfold tot;exact_mod_cast this
     have h2:=Qfg (S:=S) (c:=c) (ψ:=ψ) (zz:=zz);rw[sum_add_distrib] at h2;rw[e1];linarith
    have:=mul_le_mul_of_nonneg_left hsumX (by positivity:(0:ℝ)<=2*L)
    linarith
  · have h1:(#{p:V×Fin S.Δ | F0c p.1 p.2}:ℝ)<=N+5*nR:=by
     have a:=card_union_le (univ.filter λ p:V×Fin S.Δ=>C' p.1 p.2)
      (univ.filter λ p:V×Fin S.Δ=>S.QH c tr p.1 p.2)
     rw[<-filter_or] at a;have b:=Wa.Qeu (QE c tr) (λ a ha=>(A2.Jj hT ha).1);have b2:=A2.J7 hT
     have b3: #{p:V×Fin S.Δ | S.QH c tr p.1 p.2}<=5*c.nR:=by
      rw[A2.Jv];exact b.trans ((card_le_card (filter_subset _ _)).trans b2)
     have:(#{p:V×Fin S.Δ | F0c p.1 p.2}:ℝ)<= #{p:V×Fin S.Δ | C' p.1 p.2}+
       5*c.nR:=by
      have e:(univ.filter λ p:V×Fin S.Δ=>F0c p.1 p.2)=
        univ.filter λ p:V×Fin S.Δ=>C' p.1 p.2\/S.QH c tr p.1 p.2:=by subst hF0c;ext;simp
      rw[e]
      have:=a.trans (Nat.add_le_add_left b3 _);exact_mod_cast this
     linarith
    have:=mul_le_mul_of_nonneg_left hsumX (by positivity:(0:ℝ)<=L)
    have e:(L:ℝ)*(2*P)=2*L*P:=by ring
    linarith
  ·norm_num;have:=hb.Qbr;linarith
  · have:=hb.JM;have:(0:ℝ)<=(1+μ)*(2*BX+B):=by positivity
    have:=hb.J5;linarith
  ·have:=hb.c0;simp only[Qaa] at this;norm_num at this⊢;linarith
 have T7:Qeo S L 10 Qu QD (4*L*P+10*nR+2*N) ((4*L*P+10*nR+2*N)/ZM):=by
  intro Je' Jc' h1 h2 h3 h4 Fe Fc h5 h6 h7 Zv Zc h8 h9
  have hcap0:0<=Qu:=by
   have:=hb.JM;have:(0:ℝ)<=(1+μ)*(2*BX+B):=by positivity
   have:=hb.J5;linarith
  have hac2: ∀k,(#{v | k∉S.P v}:ℝ)<=2*ac:=by
   intro k
   have: #{v | k∉S.P v}<= #{v | S.Qs v/\k∉S.P v}+
     #{v | S.QK v/\k∉S.P v}:=by
    refine(card_le_card ?_).trans (card_union_le _ _)
    intro v hv;simp only[mem_filter,mem_univ,true_and,mem_union] at hv⊢
    rcases Qd3 S v with h | h
    ·exact Or.inl ⟨h,hv⟩
    ·exact Or.inr ⟨h,hv⟩
   have h':(#{v | k∉S.P v}:ℝ)<= #{v | S.Qs v/\k∉S.P v}+
     #{v | S.QK v/\k∉S.P v}:=by exact_mod_cast this
   linarith[(hb.WN k).1,(hb.WN k).2]
  exact Qf7 L 10 hb.hL hb.ZD (2*ac) Qu QD _ _ hcap0 S hb.path hac2 Je' Jc' h1 h2 h3 h4 Fe Fc h5 h6 h7
   Zv Zc h8 h9
 have hsplit1: ∀(a:Fin c.nR->ℝ) (x:Fin c.nR->ℝ),∑r,(1+a r)*x r= ∑r,x r+ ∑r,a r*x r:=by
  intro a x;rw[<-sum_add_distrib];exact sum_congr rfl λ r _=>by ring
 have h0V: ∀v,Z9 S F0w (λ f=>JC S (Q6 S c tr f)) c.nF (λ _ _ _=>False) (λ _ _ _=>False) 0 v<=Qu:=by
  intro v;unfold Z9;have hl:ZE S (λ _ _ _=>False) (λ _ _ _=>False) 0 v=0:=by simp[ZE]
  rw[hl];have h1:=Qhw hS hG hT hI0 ω v;have h2:=QdT (ψ:=ψ) (zz:=zz) ω (Sum.inl v);simp only[om,Sum.elim_inl,mul_one] at h2;rw[hsplit1] at h2;have h3:=sum_pos (c:=c) (ψ:=ψ) (zz:=zz) (Sum.inl v);have h4:=hI.Qu v;have h5:=hDv v;simp only[hF0w];push_cast;linarith
 have h0C: ∀k,ZY S L F0c (λ f=>JC S (Q6 S c tr f)) c.nF (λ _ _ _=>False) 0 k<=QD:=by
  intro k;unfold ZY;have hl:Zz S (λ _ _ _=>False) 0 k=0:=by simp[Zz]
  rw[hl];have h1:=QhL hS hG hT hI0 (by linarith:(0:ℝ)<=ω) k
  have h2:=QdT (ψ:=ψ) (zz:=zz) ω (Sum.inr k);simp only[om,Sum.elim_inr] at h2;rw[hsplit1 (λ r=>wt S c r*ω)] at h2;have h3:=QaQ hI0 k;rw[<-htr] at h3;have h4:=hI.QD k;have h5:=hDc k;have h6:=QfO (S:=S) (C1:=C') (C2:=S.QH c tr) k;rw[<-hF0c] at h6;rw[<-hωdef];push_cast;linarith
 obtain⟨Re,Rc,hI8⟩:=Qfr hH T7 h0V h0C
 have hΔpos:0<S.Δ:=by
  have:=hb.c0
  have:(0:ℝ)<S.Δ:=by
   have h1:0<=(4*L*P+10*nR+2*N)/2/ZS:=by
    have:0<=4*(L:ℝ)*P+10*nR+2*N:=by
     have:(0:ℝ)<=nR:=le_trans (Nat.cast_nonneg _) hnR;positivity
    have:=hb.QcH;positivity
   have h2:0<=10*((Qu+(gD+(2*BX+B)))/2):=by
    have:=hb.JM;have:(0:ℝ)<=(1+μ)*(2*BX+B):=by positivity
    have:=hb.J5;linarith
   have h3:0<=2*lam+8*hstar:=by linarith[hb.Wu]
   simp only[Qaa] at this;linarith
  exact_mod_cast this
 let c0:Fin S.Δ:=⟨0,hΔpos⟩
 obtain⟨Rf,hRf⟩: ∃Rf:V->V->Prop,∀u v,Rf u v↔S.Zr c tr u v\/ ∃f<c.nF,Re f u v:=
  ⟨λ u v=>S.Zr c tr u v\/ ∃f<c.nF,Re f u v,λ _ _=>Iff.rfl⟩
 obtain⟨Rfc,hRfc⟩: ∃Rfc:V->Fin S.Δ->Prop,
   ∀v k,Rfc v k↔S.QH c tr v k\/ ∃f<c.nF,Rc f v k:=
  ⟨λ v k=>S.QH c tr v k\/ ∃f<c.nF,Rc f v k,λ _ _=>Iff.rfl⟩
 have hsubR: ∀f<c.nF,S.Sub (Re f) (Rc f):=λ f hf=>(hI8.out f hf).1
 have hSub:S.Sub Rf Rfc:=by
  constructor
  · intro u v h
    rcases (hRf u v).1 h with h | ⟨f,hf,h⟩
    ·obtain⟨a,b⟩:=hSaux.1 u v h;exact⟨a,(hRf v u).2 (Or.inl b)⟩
    ·obtain⟨a,b⟩:=(hsubR f hf).1 u v h;exact⟨a,(hRf v u).2 (Or.inr ⟨f,hf,b⟩)⟩
  · intro v k h
    rcases (hRfc v k).1 h with h | ⟨f,hf,h⟩
    ·exact hSaux.2 v k h
    ·exact(hsubR f hf).2 v k h
 have hav: ∀f<c.nF,(∀u v,Re f u v-> ¬E u v/\ ¬S.Zr c tr u v)/\
   (∀v k,Rc f v k-> ¬C' v k/\ ¬S.QH c tr v k):=by
  intro f hf
  have h0:=hI8.Qfb f hf
  rw[hF0e,hF0c] at h0
  exact⟨λ u v h=>⟨λ he=>h0.1 u v h (Or.inl he),λ ha=>h0.1 u v h (Or.inr ha)⟩,
   λ v k h=>⟨λ he=>h0.2 v k h (Or.inl he),λ ha=>h0.2 v k h (Or.inr ha)⟩⟩
 have hdec: ∀(J1:V->V->Prop) (J2:V->Fin S.Δ->Prop),S.Sub J1 J2->S.Zb J1 J2->
   (∀u v,J1 u v->E u v)->(∀v k,J2 v k->C' v k)->
   S.Wd (λ u v=>Rf u v\/J1 u v) (λ v k=>Rfc v k\/J2 v k):=by
  intro J1 J2 hJS hJB hJ1 hJ2
  have:=A2.QgC hS hG hT c0 hsubR
   (λ f hf=>⟨(hI8.out f hf).2.2.2.2.1,(hI8.out f hf).2.2.2.2.2⟩) hav
   (λ f hf f' hf' hne=>hI8.QhM f hf f' hf' hne) hJS hJB hJ1 hJ2
  have e1:(λ u v=>Rf u v\/J1 u v)=
    λ u v=>(S.Zr c tr u v\/ ∃f<c.nF,Re f u v)\/J1 u v:=by
   funext u v;apply propext;rw[hRf]
  have e2:(λ v k=>Rfc v k\/J2 v k)=
    λ v k=>(S.QH c tr v k\/ ∃f<c.nF,Rc f v k)\/J2 v k:=by
   funext v k;apply propext;rw[hRfc]
  rw[e1,e2];exact this
 have hDecR:S.Wd Rf Rfc:=by
  have:=hdec (λ _ _=>False) (λ _ _=>False) ⟨λ u v h=>h.elim,λ v k h=>h.elim⟩
   ⟨λ v=>by simp,λ k=>by
    by_cases hb':S.Qj=true
    ·simp[hb']
    ·simp[hb']⟩ (λ _ _ h=>h.elim) (λ _ _ h=>h.elim)
  have e1:(λ u v=>Rf u v\/False)=Rf:=by funext u v;apply propext;simp
  have e2:(λ v k=>Rfc v k\/False)=Rfc:=by funext v k;apply propext;simp
  rw[e1,e2] at this;exact this
 refine⟨Rf,Rfc,hSub,Qef hSub hDecR, ?_, ?_, ?_, ?_,hdec⟩
 · intro u v h
   rcases (hRf u v).1 h with⟨r,a,har,hbs⟩ | ⟨f,hf,h⟩
   · have hmem:a∈QE c tr:=by
      simp only[QE,mem_biUnion,mem_univ,true_and,List.mem_toFinset];exact⟨r,har⟩
     obtain⟨ha1,ha2⟩:=A2.Jj hT hmem;exact A2.QfE hS ha1 ha2 hbs
   ·exact((hav f hf).1 u v h).1
 · intro v k h
   rcases (hRfc v k).1 h with⟨r,a,har,hbs⟩ | ⟨f,hf,h⟩
   · have hmem:a∈QE c tr:=by
      simp only[QE,mem_biUnion,mem_univ,true_and,List.mem_toFinset];exact⟨r,har⟩
     obtain⟨ha1,ha2⟩:=A2.Jj hT hmem;exact A2.QfN ha1 ha2 hbs
   ·exact((hav f hf).2 v k h).1
 · constructor
   · intro v
     have h1: #{w | Rf v w}<= #{w | S.Zr c tr v w}+
       ∑f∈range c.nF,#{w | Re f v w}:=by
      refine(card_le_card ?_).trans (QC (λ w=>S.Zr c tr v w) (λ f w=>Re f v w) c.nF)
      intro w hw
      simp only[mem_filter,mem_univ,true_and] at hw⊢
      exact(hRf _ _).1 hw
     have h2: #{w | Rfc v w}<= #{w | S.QH c tr v w}+
       ∑f∈range c.nF,#{w | Rc f v w}:=by
      refine(card_le_card ?_).trans (QC (λ w=>S.QH c tr v w) (λ f w=>Rc f v w) c.nF)
      intro w hw
      simp only[mem_filter,mem_univ,true_and] at hw⊢
      exact(hRfc _ _).1 hw
     have h1':(#{w | Rf v w}:ℝ)<= #{w | S.Zr c tr v w}+
       ∑f∈range c.nF,(#{w | Re f v w}:ℝ):=by exact_mod_cast h1
     have h2':(#{w | Rfc v w}:ℝ)<= #{w | S.QH c tr v w}+
       ∑f∈range c.nF,(#{w | Rc f v w}:ℝ):=by exact_mod_cast h2
     have hl:(ZE S Re Rc c.nF v:ℝ)=(∑f∈range c.nF,(#{w | Re f v w}:ℝ))+
       ∑f∈range c.nF,(#{w | Rc f v w}:ℝ):=by
      simp only[ZE,QM];push_cast;rw[sum_add_distrib]
     have haux:=JX hI0 v
     rw[<-htr] at haux
     unfold QM at haux;push_cast at haux
     have hcap:=hI8.cap v
     unfold Z9 at hcap
     have hd0:(0:ℝ)<=QM S E C' v:=Nat.cast_nonneg _
     have hcm:(0:ℝ)<=J4 S (λ f=>JC S (Q6 S c tr f)) c.nF c.nF v:=Nat.cast_nonneg _
     simp only[hF0w] at hcap
     show (#{w | Rf v w}+ #{c | Rfc v c}:ℝ)<=Qu
     linarith
   · intro k
     have h2: #{v | Rfc v k}<= #{v | S.QH c tr v k}+
       ∑f∈range c.nF,#{v | Rc f v k}:=by
      refine(card_le_card ?_).trans (QC (λ v=>S.QH c tr v k) (λ f v=>Rc f v k) c.nF)
      intro w hw
      simp only[mem_filter,mem_univ,true_and] at hw⊢
      exact(hRfc _ _).1 hw
     have h2':(#{v | Rfc v k}:ℝ)<= #{v | S.QH c tr v k}+
       ∑f∈range c.nF,(#{v | Rc f v k}:ℝ):=by exact_mod_cast h2
     have hl:(Zz S Rc c.nF k:ℝ)= ∑f∈range c.nF,(#{v | Rc f v k}:ℝ):=by
      simp only[Zz,Qw];push_cast;rfl
     have hmono:(#{v | S.QH c tr v k}:ℝ)<=Qw S F0c k:=by
      unfold Qw
      have: #{v | S.QH c tr v k}<= #{v | F0c v k}:=
       card_le_card λ v hv=>by
        simp only[mem_filter,mem_univ,true_and] at hv⊢;rw[hF0c];exact Or.inr hv
      exact_mod_cast this
     have hcap:=hI8.QfL k
     unfold ZY at hcap
     have hω0:(0:ℝ)<=((L:ℝ)-1)/2*WJ S (λ f=>JC S (Q6 S c tr f)) c.nF c.nF k:=by
      have:(0:ℝ)<=((L:ℝ)-1)/2:=by linarith
      positivity
     show (#{v | Rfc v k}:ℝ)<=QD
     linarith
 · have a:=QC (λ p:V×V=>S.Zr c tr p.1 p.2) (λ f p=>Re f p.1 p.2) c.nF
   beta_reduce at a
   have e1:tot Rf= #{p:V×V | S.Zr c tr p.1 p.2\/ ∃f<c.nF,Re f p.1 p.2}:=by
    unfold tot;congr 1;ext p;simp only[mem_filter,mem_univ,true_and];exact hRf p.1 p.2
   have h2:=A2.QeI hT
   have b: ∑f∈range c.nF,(#{p:V×V | Re f p.1 p.2}:ℝ)<=
     ∑f∈range c.nF,(L:ℝ)* #(Qr S (JC S (Q6 S c tr f))):=
    sum_le_sum λ f hf=>by
     have:=(hI8.out f (mem_range.1 hf)).2.2.1;unfold tot at this;exact_mod_cast this
   rw[<-mul_sum] at b
   have hb2:=mul_le_mul_of_nonneg_left hsumX (by positivity:(0:ℝ)<=L)
   have h1:((tot Rf:ℕ):ℝ)<=(tot (S.Zr c tr):ℝ)+ ∑f∈range c.nF,(#{p:V×V | Re f p.1 p.2}:ℝ):=by
    rw[e1];unfold tot at h2⊢;exact_mod_cast a
   have h3:((tot (S.Zr c tr):ℕ):ℝ)<=10*c.nR:=by exact_mod_cast h2
   have h4:(c.nR:ℝ)<=nR:=hnR
   have e:(L:ℝ)*(2*P)=2*L*P:=by ring
   have hLP:0<=(L:ℝ)*P:=by positivity
   linarith
end E4
end T8
end
end Qa.Qd
end
section
namespace Qa.Qd.T4FSet
open Finset Qa.Qd.T8 Qa.Qd.T4FCount Qa.Qd.T4FExp
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {S : Qb V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
section Lift
lemma Qgh: ∀p:DA (S.Qc E C'),p.1.1≠p.1.2:=by
 intro p h;have h1:=p.2
 have h2:S.Qc E C' p.1.2 p.1.1:=by
  have q:=p.2;rw[h] at q;rw[h];exact q
 exact QbP _ _ h1 h2
lemma W5 (x:FV V S.Δ):QV (D:=S.Qc E C') x= #{y | S.Qc E C' x y}:=by
 unfold QV;refine card_bij (λ p _=>p.1.2) (λ p hp=> ?_) (λ p hp q hq h=> ?_) (λ y hy=> ?_)
 ·simp only[mem_filter,mem_univ,true_and] at hp⊢;rw[<-hp];exact p.2
 · simp only[mem_filter,mem_univ,true_and] at hp hq
   exact Subtype.ext (Prod.ext (hp.trans hq.symm) h)
 · simp only[mem_filter,mem_univ,true_and] at hy
   exact⟨⟨(x,y),hy⟩,by simp,rfl⟩
lemma Qfk (x:FV V S.Δ):Wo (D:=S.Qc E C') x= #{y | S.Qc E C' y x}:=by
 unfold Wo;refine card_bij (λ p _=>p.1.1) (λ p hp=> ?_) (λ p hp q hq h=> ?_) (λ y hy=> ?_)
 ·simp only[mem_filter,mem_univ,true_and] at hp⊢;rw[<-hp];exact p.2
 · simp only[mem_filter,mem_univ,true_and] at hp hq
   exact Subtype.ext (Prod.ext h (hp.trans hq.symm))
 · simp only[mem_filter,mem_univ,true_and] at hy
   exact⟨⟨(y,x),hy⟩,by simp,rfl⟩
lemma Wv {α β:Type} [Fintype α] [Fintype β] (f:α->β) (hf:Function.Injective f) (Q:β->Prop)
  (hQ: ∀y,Q y-> ∃a,f a=y): #(univ.filter Q)= #{a | Q (f a)}:=by
 rw[<-card_image_of_injective _ hf]
 congr 1;ext y
 simp only[mem_filter,mem_univ,true_and,mem_image]
 constructor
 ·intro h;obtain⟨a,rfl⟩:=hQ y h;exact⟨a,h,rfl⟩
 ·rintro⟨a,h,rfl⟩;exact h
lemma inl_inj (b:Bool):Function.Injective λ w:V=>(Sum.inl (w,b):FV V S.Δ):=
 λ _ _ h=>by simpa using h
variable (hS : S.Sub E C') (hB : S.Zb E C')
include hS hB
theorem Qdd (x:FV V S.Δ):
  #{y | S.Qc E C' x y}= #{y | S.Qc E C' y x}:=by
 have hbA: ∀u w,S.Qs u->S.H.Adj u w->S.QK w:=by
  intro u w hA hadj;unfold Qb.QK;unfold Qb.Qs at hA;by_cases hb:S.Qj=true
  · right;have:=S.Z5 hb u w hadj
    rcases hA with hA | hA
    ·simp[hb] at hA
    ·cases hw:S.side w<;>simp_all
  ·left;simpa using hb
 have hbB: ∀u w,S.QK w->S.H.Adj u w->S.Qs u:=by
  intro u w hBw hadj;unfold Qb.Qs;unfold Qb.QK at hBw;by_cases hb:S.Qj=true
  · right;have:=S.Z5 hb u w hadj
    rcases hBw with hBw | hBw
    ·simp[hb] at hBw
    ·cases hu:S.side u<;>simp_all
  ·left;simpa using hb
 rcases x with⟨v,(_ | _)⟩ | c
 · rw[Wv (λ w=>(Sum.inl (w,true):FV V S.Δ)) (inl_inj true) _ (λ y hy=>by
     rcases y with⟨w,(_ | _)⟩ | k<;>simp[Qb.Qc,Qb.lift] at hy⊢),
    Wv (λ k=>(Sum.inr k:FV V S.Δ)) Sum.inr_injective _ (λ y hy=>by
     rcases y with⟨w,(_ | _)⟩ | k<;>simp[Qb.Qc,Qb.lift] at hy⊢)]
   by_cases hA:S.Qs v
   · have e1: #{w | S.Qc E C' (Sum.inl (v,false)) (Sum.inl (w,true))}=
       #{w | E v w}:=by
      congr 1;ext w
      simp only[mem_filter,mem_univ,true_and]
      simp only[Qb.Qc,Qb.lift,Qb.Qe]
      exact⟨λ h=>h.2,λ h=>⟨⟨(hS.1 v w h).1,hA,hbA v w hA (hS.1 v w h).1⟩,h⟩⟩
     have e2: #{k | S.Qc E C' (Sum.inr k) (Sum.inl (v,false))}=
       #{k | C' v k}:=by
      congr 1;ext k
      simp only[mem_filter,mem_univ,true_and]
      simp only[Qb.Qc,Qb.lift,Qb.Qe]
      exact⟨λ h=>h.2,λ h=>⟨⟨hS.2 v k h,hA⟩,h⟩⟩
     rw[e1,e2];exact hB.1 v
   · have e1: #{w | S.Qc E C' (Sum.inl (v,false)) (Sum.inl (w,true))}=0:=by
      rw[card_eq_zero,filter_eq_empty_iff];intro w _ h;simp only[Qb.Qc,Qb.lift,Qb.Qe] at h;exact hA h.1.2.1
     have e2: #{k | S.Qc E C' (Sum.inr k) (Sum.inl (v,false))}=0:=by
      rw[card_eq_zero,filter_eq_empty_iff];intro k _ h;simp only[Qb.Qc,Qb.lift,Qb.Qe] at h;exact hA h.1.2
     rw[e1,e2]
 · rw[Wv (λ k=>(Sum.inr k:FV V S.Δ)) Sum.inr_injective _ (λ y hy=>by
     rcases y with⟨w,(_ | _)⟩ | k<;>simp[Qb.Qc,Qb.lift] at hy⊢),
    Wv (λ u=>(Sum.inl (u,false):FV V S.Δ)) (inl_inj false) _ (λ y hy=>by
     rcases y with⟨w,(_ | _)⟩ | k<;>simp[Qb.Qc,Qb.lift] at hy⊢)]
   by_cases hBv:S.QK v
   · have e1: #{k | S.Qc E C' (Sum.inl (v,true)) (Sum.inr k)}=
       #{k | C' v k}:=by
      congr 1;ext k
      simp only[mem_filter,mem_univ,true_and]
      simp only[Qb.Qc,Qb.lift,Qb.Qe]
      exact⟨λ h=>h.2,λ h=>⟨⟨hS.2 v k h,hBv⟩,h⟩⟩
     have e2: #{u | S.Qc E C' (Sum.inl (u,false)) (Sum.inl (v,true))}=
       #{u | E v u}:=by
      congr 1;ext u
      simp only[mem_filter,mem_univ,true_and]
      simp only[Qb.Qc,Qb.lift,Qb.Qe]
      refine⟨λ h=>(hS.1 u v h.2).2,λ h=> ?_⟩
      have h':=(hS.1 v u h).2
      exact⟨⟨(hS.1 u v h').1,hbB u v hBv (hS.1 u v h').1,hBv⟩,h'⟩
     rw[e1,e2];exact(hB.1 v).symm
   · have e1: #{k | S.Qc E C' (Sum.inl (v,true)) (Sum.inr k)}=0:=by
      rw[card_eq_zero,filter_eq_empty_iff];intro k _ h;simp only[Qb.Qc,Qb.lift,Qb.Qe] at h;exact hBv h.1.2
     have e2: #{u | S.Qc E C' (Sum.inl (u,false)) (Sum.inl (v,true))}=0:=by
      rw[card_eq_zero,filter_eq_empty_iff];intro u _ h;simp only[Qb.Qc,Qb.lift,Qb.Qe] at h;exact hBv h.1.2.2
     rw[e1,e2]
 · rw[Wv (λ v=>(Sum.inl (v,false):FV V S.Δ)) (inl_inj false) _ (λ y hy=>by
     rcases y with⟨w,(_ | _)⟩ | k<;>simp[Qb.Qc,Qb.lift] at hy⊢),
    Wv (λ v=>(Sum.inl (v,true):FV V S.Δ)) (inl_inj true) _ (λ y hy=>by
     rcases y with⟨w,(_ | _)⟩ | k<;>simp[Qb.Qc,Qb.lift] at hy⊢)]
   have h2:=hB.2 c;by_cases hb:S.Qj=true
   · rw[if_pos hb] at h2
     have e1: #{v | S.Qc E C' (Sum.inr c) (Sum.inl (v,false))}=
       #{v | S.side v=true/\C' v c}:=by
      congr 1;ext v
      simp only[mem_filter,mem_univ,true_and]
      simp only[Qb.Qc,Qb.lift,Qb.Qe,Qb.Qs,hb]
      constructor
      ·rintro⟨⟨-,h1⟩,h2⟩;exact⟨by simpa using h1,h2⟩
      ·rintro⟨h1,h2⟩;exact⟨⟨hS.2 v c h2,by simp[h1]⟩,h2⟩
     have e2: #{v | S.Qc E C' (Sum.inl (v,true)) (Sum.inr c)}=
       #{v | S.side v=false/\C' v c}:=by
      congr 1;ext v
      simp only[mem_filter,mem_univ,true_and]
      simp only[Qb.Qc,Qb.lift,Qb.Qe,Qb.QK,hb]
      constructor
      ·rintro⟨⟨-,h1⟩,h2⟩;exact⟨by simpa using h1,h2⟩
      ·rintro⟨h1,h2⟩;exact⟨⟨hS.2 v c h2,by simp[h1]⟩,h2⟩
     rw[e1,e2,h2]
   · have e1: #{v | S.Qc E C' (Sum.inr c) (Sum.inl (v,false))}=
       #{v | C' v c}:=by
      congr 1;ext v
      simp only[mem_filter,mem_univ,true_and]
      simp only[Qb.Qc,Qb.lift,Qb.Qe]
      exact⟨λ h=>h.2,λ h=>⟨⟨hS.2 v c h,by unfold Qb.Qs;simp[hb]⟩,h⟩⟩
     have e2: #{v | S.Qc E C' (Sum.inl (v,true)) (Sum.inr c)}=
       #{v | C' v c}:=by
      congr 1;ext v
      simp only[mem_filter,mem_univ,true_and]
      simp only[Qb.Qc,Qb.lift,Qb.Qe]
      exact⟨λ h=>h.2,λ h=>⟨⟨hS.2 v c h,by unfold Qb.QK;simp[hb]⟩,h⟩⟩
     rw[e1,e2]
end Lift
section Tot
lemma Qdt:Fintype.card (DA (S.Qc E C'))<=
  ∑v,(#{w | E v w}+2* #{k | C' v k}):=by
 rw[<-JI]
 have hA: ∀v,QV (D:=S.Qc E C') (Sum.inl (v,false))<= #{w | E v w}:=by
  intro v;rw[W5];refine QB _ _ (λ w=>(Sum.inl (w,true):FV V S.Δ)) ?_;intro y hy;simp only[mem_filter,mem_univ,true_and] at hy;rcases y with⟨w,(_ | _)⟩ | k<;>simp[Qb.Qc,Qb.lift] at hy⊢ <;>tauto
 have hBv: ∀v,QV (D:=S.Qc E C') (Sum.inl (v,true))<= #{k | C' v k}:=by
  intro v;rw[W5];refine QB _ _ (λ k=>(Sum.inr k:FV V S.Δ)) ?_;intro y hy;simp only[mem_filter,mem_univ,true_and] at hy;rcases y with⟨w,(_ | _)⟩ | k<;>simp[Qb.Qc,Qb.lift] at hy⊢ <;>tauto
 have hC: ∀k,QV (D:=S.Qc E C') (Sum.inr k)<= #{v | C' v k}:=by
  intro k;rw[W5];refine QB _ _ (λ v=>(Sum.inl (v,false):FV V S.Δ)) ?_;intro y hy;simp only[mem_filter,mem_univ,true_and] at hy;rcases y with⟨w,(_ | _)⟩ | k<;>simp[Qb.Qc,Qb.lift] at hy⊢ <;>tauto
 have hsw: ∑k:Fin S.Δ,#{v | C' v k}= ∑v,#{k | C' v k}:=by
  simp only[card_filter];exact sum_comm
 have hsum: ∑x:FV V S.Δ,QV (D:=S.Qc E C') x<=
   ∑v,(#{w | E v w}+2* #{k | C' v k}):=by
  have hsplit: ∑x:FV V S.Δ,QV (D:=S.Qc E C') x=
    ∑v,(QV (D:=S.Qc E C') (Sum.inl (v,true))+QV (D:=S.Qc E C') (Sum.inl (v,false)))+
     ∑k,QV (D:=S.Qc E C') (Sum.inr k):=by
   rw[Fintype.sum_sum_type,Fintype.sum_prod_type];simp only[Fintype.sum_bool]
  rw[hsplit]
  calc _<= ∑v,(#{k | C' v k}+ #{w | E v w})+
        ∑v,#{k | C' v k}:=by
        refine Nat.add_le_add (sum_le_sum λ v _=>Nat.add_le_add (hBv v) (hA v)) ?_
        rw[<-hsw];exact sum_le_sum λ k _=>hC k
   _=_:=by rw[<-sum_add_distrib];exact sum_congr rfl λ v _=>by ring
 exact hsum
end Tot
section Deg
variable (hS : S.Sub E C') (hB : S.Zb E C') {g : ℝ} (hg : S.Dg E C' g) (ZN : 0 <= g)
include hS hB hg ZN
lemma Qik (x:FV V S.Δ):
  Wo (D:=S.Qc E C') x+QV (D:=S.Qc E C') x<= ⌊2*g⌋₊:=by
 apply Nat.le_floor
 rw[Qfk,W5]
 have:=Qgi hS hg ZN x
 push_cast;linarith
lemma Qiy (x:FV V S.Δ):QV (D:=S.Qc E C') x<= ⌊g⌋₊:=by
 apply Nat.le_floor;have h1:=Qgi hS hg ZN x;have h2:=Qdd hS hB x;rw[W5]
 have h3:(#{y | S.Qc E C' x y}:ℝ)= #{y | S.Qc E C' y x}:=by
  exact_mod_cast h2
 linarith
end Deg
section Export
variable (hS : S.Sub E C') (hB : S.Zb E C') {g : ℝ} (hg : S.Dg E C' g) (ZN : 0 <= g)
include hS hB hg ZN
end Export
section Delta
def eBF (K g h0 u:ℝ):ℝ:=max (78*(K/h0+g+u)) (max (18*(h0+u)) (h0+u+2*(K/h0+g+u)))
def eXF (g:ℝ):ℝ:=10*g
def eRF (K g h0 u:ℝ):ℝ:=4*K+54*(K+(h0+u)*(g+u))
def ePF (K g h0 u:ℝ):ℝ:=(388*K+1920*(K+(h0+u)*(g+u)))/3
def Qi2 (N:ℕ) (gD:ℕ->ℝ) (K:ℝ) (μ:ℕ) (eB eX eR eP:ℝ):Prop:=
 ∀(V:Type) [Fintype V] (S:Qb V) (E:V->V->Prop) (C':V->Fin S.Δ->Prop),
  2^N<=S.Δ->(Fintype.card V:ℝ)<3*S.Δ->S.Sub E C'->S.Zb E C'->S.Dg E C' (gD S.Δ)->
  ((∑v,(#{w | E v w}+2* #{k | C' v k}):ℕ):ℝ)<=K*(S.Δ:ℝ)^2->
  ∃X:E4.ZB S E C',X.μ=μ/\X.B<=eB*S.Δ/\X.BX<=eX*S.Δ/\
   X.nR<=eR*(S.Δ:ℝ)^2/\X.P<=eP*(S.Δ:ℝ)^2
omit [Fintype V] in
lemma Qiz [Fintype V] (E:V->V->Prop):
  #{p:V×V | E p.1 p.2}= ∑v,#{w | E v w}:=by
 rw[card_filter,Fintype.sum_prod_type];simp only[card_filter]
lemma Qif: #{q:V×Fin S.Δ | C' q.1 q.2}= ∑v,#{k | C' v k}:=by
 rw[card_filter,Fintype.sum_prod_type];simp only[card_filter]
lemma QdB (hB:S.Zb E C'):
  ((∑v,(#{w | E v w}+2* #{k | C' v k}):ℕ):ℝ)=
   3/2*((#{p:V×V | E p.1 p.2}+ #{q:V×Fin S.Δ | C' q.1 q.2}:ℕ):ℝ):=by
 rw[Qiz,Qif]
 have h: ∀v,#{w | E v w}= #{k | C' v k}:=hB.1
 simp only[h]
 push_cast
 rw[<-sum_add_distrib,mul_sum]
 exact sum_congr rfl λ v _=>by ring
def FExpA (N:ℕ) (gD:ℕ->ℝ) (a:ℝ) (μ:ℕ) (eB eX eR eP:ℝ):Prop:=
 ∀(V:Type) [Fintype V] (S:Qb V) (E:V->V->Prop) (C':V->Fin S.Δ->Prop),
  2^N<=S.Δ->(Fintype.card V:ℝ)<3*S.Δ->S.Sub E C'->S.Zb E C'->S.Dg E C' (gD S.Δ)->
  ((#{p:V×V | E p.1 p.2}+ #{q:V×Fin S.Δ | C' q.1 q.2}:ℕ):ℝ)<=
   a*(S.Δ:ℝ)^2->
  ∃X:E4.ZB S E C',X.μ=μ/\X.B<=eB*S.Δ/\X.BX<=eX*S.Δ/\
   X.nR<=eR*(S.Δ:ℝ)^2/\X.P<=eP*(S.Δ:ℝ)^2
end Delta
end
end Qa.Qd.T4FSet
end
section
namespace Qa.Qd.P9V
open Finset
open Qa.Qd.P9G
section Qi0
open scoped Classical
open Qa.Qd.T8
variable {V : Type} [Fintype V]
lemma QbZ (H:SimpleGraph V) (z:V×Bool) (Y:Finset (V×Bool)):
  #(Y.filter λ q=>Cut.CovAdj H z q)<=H.degree z.1:=by
 have h1:Y.filter (λ q=>Cut.CovAdj H z q)⊆
   univ.filter (λ q:V×Bool=>H.Adj z.1 q.1/\q.2≠z.2):=by
  intro q hq
  rw[mem_filter] at hq
  simp only[mem_filter,mem_univ,true_and]
  exact⟨hq.2.1,λ e=>hq.2.2 e.symm⟩
 have h2:=Qdw (Q:=λ q:V×Bool=>H.Adj z.1 q.1/\q.2≠z.2) (P:=H.Adj z.1) z.2
  (λ q h=>h)
 have e: #(univ.filter (H.Adj z.1))=H.degree z.1:=by
  rw[<-SimpleGraph.card_neighborFinset_eq_degree];congr 1;ext;simp
 rw[e] at h2
 exact(card_le_card h1).trans h2
lemma Qci (H D:SimpleGraph V) (Qj:Bool) (side:V->Bool)
  (hbip:Qj=true-> ∀u v,H.Adj u v->side u≠side v) (Δ τ m dH δD T δZ d cv:ℝ) (Z:Finset V)
  (hcut:Cut.ShoreCutΔ H Qj side Δ τ) (hΔ0:0<=Δ)
  (hmin: ∀v,dH<=H.degree v) (hmax: ∀v,(H.degree v:ℝ)<=Δ)
  (hside: ∀b,(#{v | Qj=true->side v=b}:ℝ)<=m) (hm:0< m)
  (hD: ∀v,(D.degree v:ℝ)<=δD) (hT:((tot D.Adj:ℕ):ℝ)<=T) (hZ:(#Z:ℝ)<=δZ)
  (hd:d<=dH-δD-δZ) (hcv:cv<=τ*Δ^2-T-δZ*Δ):
  Qfu (cA H D Qj side Z) (cW Qj side Z) Prod.snd m d (Δ/4) cv:=by
 obtain⟨h1,h2,h3,h4,h5,h6,h7⟩:=OMA.R_wp_overfull_conjecture_R3_H1_R1_H2_R1_H2_R1.P_expg H D Qj side hbip Δ τ m dH δD T δZ d cv Z
  (by
   intro X hX k1 k2;have:=hcut X hX k1 k2;unfold Cut.eC at this
   convert this using 3
   ext;simp only[Finset.mem_filter];simp[Cut.CovAdj,Cut.CovW]) hΔ0 hmin hmax hside hm hD hT hZ hd hcv
 have e:cA H D Qj side Z=λ p q=>if p∈cW Qj side Z/\q∈cW Qj side Z/\H.Adj p.1 q.1/\ ¬D.Adj p.1 q.1/\p.2≠q.2 then(1:ℝ) else 0:=by
  funext p q;unfold cA QbW;congr 1
 rw[e]
 exact⟨h1,h2,h3,h4,h5,h6,h7⟩
theorem Qbh (S:Qb V) (Δ τ m dH δD T δZ d cv θ Es kcs:ℝ) (n L Wmax:ℕ)
  (hcut:Cut.ShoreCutΔ S.H S.Qj S.side Δ τ) (hΔ0:0<=Δ)
  (hmin: ∀v,dH<=S.H.degree v) (hmax: ∀v,(S.H.degree v:ℝ)<=Δ)
  (hside: ∀b,(#{v | S.Qj=true->S.side v=b}:ℝ)<=m) (hm:0< m)
  (hd:d<=dH-δD-δZ) (hcv:cv<=τ*Δ^2-T-δZ*Δ)
  (hθ0:0<θ) (hEs0:0<Es) (hEs:Es+2*θ*m<=cv) (JS:θ+Δ/4<=d) (hd0:0<=d)
  (hk0:0<=kcs) (hkc:kcs^2<=4*d^2-8*θ*m) (hsh:Δ/4<=kcs)
  (Zk:2*m<kcs+n*(2*(d-θ)-Δ*(2*θ*m)/Es)+(d-θ))
  (hL:Odd L) (hLn:4*n+2<=L) (hW:(Wmax:ℝ)+L+1<θ):
  JG S L δD T δZ Wmax:=by
 intro D Z Wf hD hT hZ hWf u v huv hu hv hs
 have E:=Qci S.H D S.Qj S.side S.Z5 Δ τ m dH δD T δZ d cv Z hcut hΔ0 hmin hmax
  hside hm hD hT hZ hd hcv
 have hx:((u,true):V×Bool)∈cW S.Qj S.side Z:=by
  simp only[cW,mem_filter,mem_univ,true_and];exact⟨λ hb=>(hs hb).1.symm,hu⟩
 have hy:((v,false):V×Bool)∈cW S.Qj S.side Z:=by
  simp only[cW,mem_filter,mem_univ,true_and];exact⟨λ hb=>(hs hb).2.symm,hv⟩
 have hadj: ∀p q,cA S.H D S.Qj S.side Z p q≠0->QbW S.H D S.Qj S.side Z p q:=by
  intro p q h;by_contra hc;apply h;unfold cA;simp[hc]
 have hinj: ∀p q q',cA S.H D S.Qj S.side Z p q≠0->cA S.H D S.Qj S.side Z p q'≠0->
   q.1=q'.1->q=q':=by
  intro p q q' h1 h2 he
  have a1:=(hadj p q h1).2.2.2.2
  have a2:=(hadj p q' h2).2.2.2.2
  refine Prod.ext he ?_
  revert a1 a2;cases p.2<;>cases q.2<;>cases q'.2<;>simp
 have hΔ: ∀p:V×Bool,∑y,cA S.H D S.Qj S.side Z p y<=Δ:=by
  intro p;rw[Qiw]
  have h1:univ.filter (λ q=>QbW S.H D S.Qj S.side Z p q)⊆
    univ.filter (λ q=>Cut.CovAdj S.H p q):=by
   intro q hq
   rw[mem_filter] at hq
   simp only[mem_filter,mem_univ,true_and]
   exact⟨hq.2.2.2.1,hq.2.2.2.2.2⟩
  have h2:=(card_le_card h1).trans (QbZ S.H p univ);exact le_trans (by exact_mod_cast h2) (hmax p.1)
 have hWf':((Wf.card:ℕ):ℝ)+L+1<θ:=by
  have:((Wf.card:ℕ):ℝ)<=Wmax:=by exact_mod_cast hWf
  linarith
 obtain⟨q,hq0,hqL,hqa,hqi,hqF⟩:=E.Qej Prod.fst hinj hθ0 hΔ hΔ0 hEs0 hEs
  (by linarith) hd0 hk0 hkc hsh n Zk L hL hLn (u,true) (v,false) hx hy (by simp) huv Wf hWf'
 have hqadj: ∀i<L,QbW S.H D S.Qj S.side Z (q i) (q (i+1)):=
  λ i hi=>hadj _ _ (by rw[hqa i hi];norm_num)
 refine⟨λ i=>(q i).1,λ i hi=>(hqadj i hi).2.2.1,by simp[hq0],by simp[hqL],
  λ i j hi hj h=>hqi i j hi hj h,λ i hi=>(hqadj i hi).2.2.2.1,
  λ i h0 hi=>hqF i h0 hi, ?_⟩
 intro i h0 hi
 have:=(hqadj i hi).1
 simp only[cW,mem_filter,mem_univ,true_and] at this
 exact this.2
end Qi0
end Qa.Qd.P9V
namespace Qa.Qd.Zx
open Finset
open scoped Classical
open Qa.Qd.T8
noncomputable section
def Qh:ℝ:=1/2^40
def tG (L:ℕ) (g eR eP:ℝ):ℝ:=4*L*eP+10*eR+3*g
def zG (L:ℕ) (γ g eR eP cv cc:ℝ):ℝ:=tG L g eR eP/(cv-Qh)+4*γ+2*cc
def dG (L:ℕ) (δ γ g eR eP cv cc:ℝ):ℝ:=1-δ-cv-zG L γ g eR eP cv cc
structure Qcw (μ L n:ℕ) (δ τ γ s g eX eB eR eP cv cc hs ℓ ms:ℝ):Prop where
 W7:μ<=64
 hL:Odd L
 ZD:3<=L
 JK:L<=15
 hLn:4*n+2<=L
 QbM:0<=δ
 QbK:δ<1
 Qc1:δ<=ℓ
 Wu:0<hs
 QeL:hs<=ℓ
 QcU:0<=γ
 ZN:0<=g
 heX:0<=eX
 heB:0<=eB
 heR:0<=eR
 heP:0<=eP
 Qjs:0<=s
 hms:s<=ms*(2-δ)
 Jr:0< ms
 QaX:ms<=8
 kV:Qh<cv-g
 kC:Qh<cc-g
 JM:(1+μ)*(2*eX+eB)+g<=cv
 fixC:(1+μ*(((L:ℝ)-1)/2))*eX+g<=cc
 psi:(2*μ+1)*eB<1-δ-γ/hs
 Qam:tG L g eR eP/(cv-g-Qh)+γ/hs+Qh+2*eX+max cv cc<1-δ-γ
 Qa4:tG L g eR eP/(2*(cc-g-Qh))+Qh+2*eX+max cv cc<1-2*ℓ
 c0:Qh+2*ℓ+8*hs+5*(cv+g+2*eX+eB)+tG L g eR eP/(2*(cc-Qh))<1
 es:1/2^25<=τ-tG L g eR eP-zG L γ g eR eP cv cc-Qh
 JS:1/4+Qh<=dG L δ γ g eR eP cv cc
 Zk:2*ms+12*Qh<(3+2*n)*dG L δ γ g eR eP cv cc
lemma JT:0<Qh:=by unfold Qh;positivity
lemma Ju {D:ℝ} (hD:2^80<=D):2^40<=Qh*D:=by
 unfold Qh;rw[div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
 norm_num at hD⊢;linarith
lemma Wz {a b x y D:ℝ} (hD:0<D) (hy:0<y) (ha:a<=x*D^2) (hb:y*D<=b)
  (hx:0<=x):a/b<=x/y*D:=by
 have h1:a/b<=(x*D^2)/(y*D):=div_le_div₀ (by positivity) ha (by positivity) hb
 have h2:(x*D^2)/(y*D)=x/y*D:=by field_simp
 linarith
section Num
variable {μ L n : ℕ} {δ τ γ s g eX eB eR eP cv cc hs ℓ ms : ℝ}
variable (hC : Qcw μ L n δ τ γ s g eX eB eR eP cv cc hs ℓ ms)
variable {D gd : ℝ} (hD : 2 ^ 80 <= D) (hgd0 : 0 <= gd) (hgd : gd <= g * D)
include hC hD hgd0 hgd
lemma Qhp:(1+(μ:ℝ))*(2*(eX*D)+eB*D)<=cv*D-gd:=by
 have hD0:0<D:=lt_of_lt_of_le (by positivity) hD
 have:=mul_le_mul_of_nonneg_right hC.JM hD0.le;linarith
lemma Qih:(1+(μ:ℝ)*(((L:ℝ)-1)/2))*(eX*D)<=cc*D-gd:=by
 have hD0:0<D:=lt_of_lt_of_le (by positivity) hD
 have:=mul_le_mul_of_nonneg_right hC.fixC hD0.le;linarith
lemma QcK:D*(γ*D)/(hs*D)=γ/hs*D:=by
 have hD0:0<D:=lt_of_lt_of_le (by positivity) hD
 have:=hC.Wu;field_simp
lemma QiI:2*(μ:ℝ)*(eB*D)+eB*D<(1-δ)*D-D*(γ*D)/(hs*D):=by
 have hD0:0<D:=lt_of_lt_of_le (by positivity) hD
 rw[QcK hC hD hgd0 hgd];have:=mul_lt_mul_of_pos_right hC.psi hD0;linarith
lemma Qjt (ZD:3<=L):6*eP+10*eR<=tG L g eR eP/\
  3*(((L:ℝ)-1)/2)*eP+5*eR<=tG L g eR eP/2:=by
 have hL:(3:ℝ)<=L:=by exact_mod_cast ZD
 have:=hC.heP;have:=hC.heR;have:=hC.ZN
 unfold tG
 constructor<;>linarith[mul_le_mul_of_nonneg_right hL hC.heP]
lemma Qjy:(μ:ℝ)<=64:=by exact_mod_cast hC.W7
lemma Qgg:(3:ℝ)<=L/\(L:ℝ)<=15:=
 ⟨by exact_mod_cast hC.ZD,by exact_mod_cast hC.JK⟩
lemma QhE:E4.Qei μ (((L:ℝ)-1)/2) (hs*D) (cv*D-gd) (cc*D-gd)
  ((1-δ)*D-γ*D) (D-2*(ℓ*D)) (eX*D) (6*(eP*D^2)+10*(eR*D^2))
  (3*(((L:ℝ)-1)/2)*(eP*D^2)+5*(eR*D^2)) (D*(γ*D)/(hs*D)):=by
 have hD0:0<D:=lt_of_lt_of_le (by positivity) hD
 have hε:=Ju hD
 have W7:=Qjy hC hD hgd0 hgd
 have hμ0:(0:ℝ)<=μ:=Nat.cast_nonneg _
 obtain⟨ZD,JK⟩:=Qgg hC hD hgd0 hgd
 obtain⟨hSV,hSC⟩:=Qjt hC hD hgd0 hgd hC.ZD
 have hω0:0<=((L:ℝ)-1)/2:=by linarith
 have hμω:(μ:ℝ)*(((L:ℝ)-1)/2)<=64*7:=by
  have:((L:ℝ)-1)/2<=7:=by linarith
  exact mul_le_mul W7 this hω0 (by norm_num)
 have kV:=hC.kV;have kC:=hC.kC
 have J5:g*D-gd>=0:=by linarith
 have hdenV:(cv-g-Qh)*D<=cv*D-gd-2*(1+μ):=by linarith
 have hdenC:(cc-g-Qh)*D<=cc*D-gd-2*(1+μ*(((L:ℝ)-1)/2)):=by linarith
 have hmax:max (cv*D-gd) (cc*D-gd)<=max cv cc*D:=by
  apply max_le
  ·linarith[mul_le_mul_of_nonneg_right (le_max_left cv cc) hD0.le]
  ·linarith[mul_le_mul_of_nonneg_right (le_max_right cv cc) hD0.le]
 have ht0:0<=tG L g eR eP:=le_trans (by have:=hC.heP;have:=hC.heR;positivity) hSV
 rw[QcK hC hD hgd0 hgd]
 refine⟨by linarith,by linarith[mul_le_mul_of_nonneg_right kV.le hD0.le],by linarith[mul_le_mul_of_nonneg_right kC.le hD0.le,hμω], ?_, ?_⟩
 · have h1:(6*(eP*D^2)+10*(eR*D^2))/(cv*D-gd-2*(1+μ))<=
     tG L g eR eP/(cv-g-Qh)*D:=
    Wz hD0 (by linarith) (by linarith[mul_le_mul_of_nonneg_right hSV (sq_nonneg D)]) hdenV ht0
   have h2:=mul_lt_mul_of_pos_right hC.Qam hD0
   linarith
 · have h1:(3*(((L:ℝ)-1)/2)*(eP*D^2)+5*(eR*D^2))/
     (cc*D-gd-2*(1+μ*(((L:ℝ)-1)/2)))<=tG L g eR eP/2/(cc-g-Qh)*D:=
    Wz hD0 (by linarith) (by linarith[mul_le_mul_of_nonneg_right hSC (sq_nonneg D)]) hdenC (by linarith)
   have e:tG L g eR eP/2/(cc-g-Qh)=tG L g eR eP/(2*(cc-g-Qh)):=by
    rw[div_div]
   rw[e] at h1
   have h2:=mul_lt_mul_of_pos_right hC.Qa4 hD0
   linarith
lemma Qjj {Tb:ℝ} (hT:Tb<=tG L g eR eP*D^2) (hT0:0<=Tb):
  (10:ℝ)+(2*(ℓ*D)+8*(hs*D))+10*((cv*D+(gd+(2*(eX*D)+eB*D)))/2)+
   (Tb/2)/(cc*D-((L:ℝ)+1)*(10/2))<D:=by
 have hD0:0<D:=lt_of_lt_of_le (by positivity) hD
 have hε:=Ju hD
 obtain⟨ZD,JK⟩:=Qgg hC hD hgd0 hgd
 have kC:=hC.kC;have:=hC.ZN
 have ht0:0<=tG L g eR eP:=by
  unfold tG;have:=hC.heP;have:=hC.heR;positivity
 have h1:(Tb/2)/(cc*D-((L:ℝ)+1)*(10/2))<=(tG L g eR eP/2)/(cc-Qh)*D:=by
  have:=Wz (a:=Tb/2) (x:=tG L g eR eP/2) hD0 (by linarith) (by linarith)
   (show (cc-Qh)*D<=cc*D-((L:ℝ)+1)*(10/2) by linarith) (by positivity)
  exact this
 have e:(tG L g eR eP/2)/(cc-Qh)=tG L g eR eP/(2*(cc-Qh)):=by
  rw[div_div,mul_comm]
 rw[e] at h1
 have h2:=mul_lt_mul_of_pos_right hC.c0 hD0
 linarith
lemma Qit {V:Type} [Fintype V] (S:Qb V) {Tb:ℝ} (hT:Tb<=tG L g eR eP*D^2)
  (hT0:0<=Tb)
  (hcut:Cut.ShoreCutΔ S.H S.Qj S.side D τ) (hmin: ∀v,(1-δ)*D<=S.H.degree v)
  (hmax: ∀v,(S.H.degree v:ℝ)<=D)
  (hside: ∀b,(#{v | S.Qj=true->S.side v=b}:ℝ)<=ms*D):
  JG S L (cv*D) Tb (Tb/(cv*D-4)+2*(2*(γ*D)+cc*D)) (10*(L+2)):=by
 have hD0:0<D:=lt_of_lt_of_le (by positivity) hD
 have hε:=Ju hD
 have hε0:=JT
 obtain⟨ZD,JK⟩:=Qgg hC hD hgd0 hgd
 have kV:=hC.kV;have ZN:=hC.ZN
 have ht0:0<=tG L g eR eP:=by
  unfold tG;have:=hC.heP;have:=hC.heR;positivity
 set t:=tG L g eR eP with ht
 set z:=zG L γ g eR eP cv cc with hz
 set dc:=dG L δ γ g eR eP cv cc with hdc
 have hzdef:z=t/(cv-Qh)+4*γ+2*cc:=rfl
 have hdcdef:dc=1-δ-cv-z:=rfl
 set δZ:=Tb/(cv*D-4)+2*(2*(γ*D)+cc*D) with hδZ
 have hZ1:Tb/(cv*D-4)<=t/(cv-Qh)*D:=
  Wz hD0 (by linarith) hT (by linarith) ht0
 have hδZ_le:δZ<=z*D:=by rw[hδZ,hzdef];linarith
 set θ:ℝ:=11*L+22 with hθ
 have hθ0:0<θ:=by positivity
 have hθε:θ<=Qh*D:=by linarith
 have Jr:=hC.Jr;have QaX:=hC.QaX
 have h2θm:2*θ*ms<=Qh*D:=by linarith[mul_le_mul (by linarith:θ<=187) QaX Jr.le (by norm_num)]
 have h8θm:8*θ*ms<=Qh*D:=by linarith[mul_le_mul (by linarith:θ<=187) QaX Jr.le (by norm_num)]
 have hes:=hC.es
 rw[<-ht,<-hz] at hes
 have hes0:0<τ-t-z-Qh:=lt_of_lt_of_le (by positivity) hes
 have JS:=hC.JS
 rw[<-hdc] at JS
 have Zk:=hC.Zk
 rw[<-hdc] at Zk
 have hn3:(n:ℝ)<=3:=by
  have:=hC.hLn;have:=hC.JK;have:n<=3:=by omega
  exact_mod_cast this
 have hn0:(0:ℝ)<=n:=Nat.cast_nonneg _
 have hQ:D*(2*θ*(ms*D))/((τ-t-z-Qh)*D^2)<=Qh*D:=by
  have e:D*(2*θ*(ms*D))/((τ-t-z-Qh)*D^2)=
    2*θ*ms/(τ-t-z-Qh):=by field_simp
  rw[e,div_le_iff₀ hes0]
  have h1:2*θ*ms<=2*187*8:=by
   have:θ<=187:=by linarith
   linarith[mul_le_mul this QaX Jr.le (by norm_num)]
  have h2:(2:ℝ)^40*(1/2^25)<=Qh*D*(τ-t-z-Qh):=by
   apply mul_le_mul hε hes (by positivity) (by positivity)
  norm_num at h2;linarith
 refine P9V.Qbh S D τ (ms*D) ((1-δ)*D) (cv*D) Tb δZ (dc*D)
  ((τ-t-z)*D^2) θ ((τ-t-z-Qh)*D^2) ((2*dc-Qh)*D) n L (10*(L+2))
  hcut hD0.le hmin hmax hside (by positivity) ?_ ?_ hθ0 (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  hC.hL hC.hLn ?_
 · have h:=mul_le_mul_of_nonneg_right hδZ_le hD0.le
   rw[hdcdef];linarith
 · have h:=mul_le_mul_of_nonneg_right hδZ_le hD0.le
   have h':=mul_le_mul_of_nonneg_right hT (le_refl (0:ℝ))
   linarith
 · have h:=mul_le_mul_of_nonneg_right h2θm hD0.le
   linarith
 · have h:=mul_le_mul_of_nonneg_right JS hD0.le
   linarith
 ·exact mul_nonneg (by linarith) hD0.le
 ·exact mul_nonneg (by linarith) hD0.le
 ·
  have h1:Qh<=Qh*(4*dc-Qh):=by linarith[mul_le_mul_of_nonneg_left (by linarith:(1:ℝ)<=4*dc-Qh) hε0.le]
  have h5:=mul_le_mul_of_nonneg_right h1 (sq_nonneg D);have h2:=mul_le_mul_of_nonneg_right h8θm hD0.le;have e1:((2*dc-Qh)*D)^2=4*(dc*D)^2-Qh*(4*dc-Qh)*D^2:=by ring
  rw[e1];have e2:Qh*D*D=Qh*D^2:=by ring
  linarith
 · have h:=mul_le_mul_of_nonneg_right (show 1/4<=2*dc-Qh by linarith) hD0.le
   linarith
 ·
  have hblock:(2*dc-3*Qh)*D<=
    2*(dc*D-θ)-D*(2*θ*(ms*D))/((τ-t-z-Qh)*D^2):=by
   linarith only[hQ,hθε]
  have hnb:(n:ℝ)*((2*dc-3*Qh)*D)<=
    n*(2*(dc*D-θ)-D*(2*θ*(ms*D))/((τ-t-z-Qh)*D^2)):=
   mul_le_mul_of_nonneg_left hblock hn0
  have h3:(2*ms+12*Qh)*D<((3+2*n)*dc)*D:=mul_lt_mul_of_pos_right Zk hD0;have h4:(n:ℝ)*Qh<=3*Qh:=mul_le_mul_of_nonneg_right hn3 hε0.le;have h4':=mul_le_mul_of_nonneg_right h4 hD0.le;linarith only[hnb,h3,h4',hθε,hε]
 ·push_cast;linarith
end Num
section Side
variable {V : Type} [Fintype V]
lemma J3 (S:Qb V) (b:Bool):
  ∑v∈univ.filter (λ v=>S.side v=b),((S.P v).card:ℝ)=
   ∑c,(#{v | S.side v=b/\c∈S.P v}:ℝ):=by
 have e1: ∀v,((S.P v).card:ℝ)= ∑c:Fin S.Δ,if c∈S.P v then(1:ℝ) else 0:=by
  intro v;rw[sum_boole];congr 2;ext c;simp
 simp only[e1]
 rw[sum_comm]
 refine sum_congr rfl λ c _=> ?_
 rw[<-sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_filter]
lemma QbQ (S:Qb V) {δ s ms:ℝ} (QbM:0<=δ) (QbK:δ<1) (Wu:0<=s)
  (hms:s<=ms*(2-δ))
  (hbal:S.Zb S.H.Adj (λ v c=>c∈S.P v))
  (hP: ∀v,(S.Δ:ℝ)<=(S.P v).card+δ*S.Δ)
  (Zk:((Cut.CovW S.Qj S.side).card:ℝ)<=s*S.Δ):
  ∀b,(#{v | S.Qj=true->S.side v=b}:ℝ)<=ms*S.Δ:=by
 have hD0:(0:ℝ)<=S.Δ:=Nat.cast_nonneg _
 have Jr:0<=ms:=by
  by_contra h;push Not at h;have:ms*(2-δ)<0:=mul_neg_of_neg_of_pos h (by linarith)
  linarith
 have hs2:s<=2*ms:=by nlinarith
 intro b
 cases hb:S.Qj
 ·
  have e0:univ.filter (λ v=>false=true->S.side v=b)=univ:=by
   ext v;simp
  rw[e0,card_univ]
  have hc:(Cut.CovW S.Qj S.side).card=Fintype.card V*2:=by
   unfold Cut.CovW;rw[hb];simp
  rw[hc] at Zk;push_cast at Zk;have:=mul_le_mul_of_nonneg_right hs2 hD0;nlinarith
 ·
  simp only[forall_const]
  have hc:(Cut.CovW S.Qj S.side).card=Fintype.card V:=by
   unfold Cut.CovW;rw[hb];simp only[forall_const];refine card_bij (λ p _=>p.1) (λ _ _=>mem_univ _) ?_ ?_
   · intro p hp q hq he
     simp only[mem_filter,mem_univ,true_and] at hp hq
     exact Prod.ext he (by rw[hp,hq,he])
   · intro v _
     exact⟨(v,S.side v),by simp,rfl⟩
  rw[hc] at Zk
  have hcol: ∀c,#{v | S.side v=true/\c∈S.P v}=
    #{v | S.side v=false/\c∈S.P v}:=by
   intro c;have:=hbal.2 c;rw[hb] at this;simpa using this
  have hmass: ∑v∈univ.filter (λ v=>S.side v=true),((S.P v).card:ℝ)=
    ∑v∈univ.filter (λ v=>S.side v=false),((S.P v).card:ℝ):=by
   rw[J3,J3]
   exact sum_congr rfl λ c _=>by rw[hcol c]
  have hup: ∀b',∑v∈univ.filter (λ v=>S.side v=b'),((S.P v).card:ℝ)<=
    #{v | S.side v=b'}*(S.Δ:ℝ):=by
   intro b'
   have: ∀v,((S.P v).card:ℝ)<=S.Δ:=λ v=>by
    have:=card_le_univ (S.P v);rw[Fintype.card_fin] at this;exact_mod_cast this
   calc _<= ∑_v∈univ.filter (λ v=>S.side v=b'),(S.Δ:ℝ):=sum_le_sum λ v _=>this v
    _=_:=by rw[sum_const,nsmul_eq_mul]
  have hlo: ∀b',#{v | S.side v=b'}*((1-δ)*S.Δ)<=
    ∑v∈univ.filter (λ v=>S.side v=b'),((S.P v).card:ℝ):=by
   intro b'
   calc _= ∑_v∈univ.filter (λ v=>S.side v=b'),((1-δ)*(S.Δ:ℝ)):=by
         rw[sum_const,nsmul_eq_mul]
    _<=_:=sum_le_sum λ v _=>by have:=hP v;linarith
  have htot:(#{v | S.side v=true}:ℝ)+
    #{v | S.side v=false}=Fintype.card V:=by
   have:=card_filter_add_card_filter_not (s:=(univ:Finset V)) (λ v=>S.side v=true)
   have e:(univ:Finset V).filter (λ v=> ¬S.side v=true)=
     univ.filter (λ v=>S.side v=false):=by ext v;simp
   rw[e,card_univ] at this
   exact_mod_cast this
  have key: ∀b',(#{v | S.side v=b'}:ℝ)*((2-δ)*S.Δ)<=
    Fintype.card V*S.Δ:=by
   intro b'
   have h1:=hup true;have h2:=hup false;have h3:=hlo true;have h4:=hlo false
   cases b'<;>nlinarith
  have hV:(Fintype.card V:ℝ)*S.Δ<=ms*(2-δ)*S.Δ*S.Δ:=by
   have:=mul_le_mul_of_nonneg_right (Zk.trans (mul_le_mul_of_nonneg_right hms hD0)) hD0;linarith
  rcases hD0.lt_or_eq with hpos | hzero
  · have h:=(key b).trans hV
    have h':(#{v | S.side v=b}:ℝ)*((2-δ)*S.Δ)<=
      (ms*S.Δ)*((2-δ)*S.Δ):=by linarith
    exact le_of_mul_le_mul_right h' (mul_pos (by linarith) hpos)
  · rw[<-hzero] at Zk⊢
    have:(#{v | S.side v=b}:ℝ)<=Fintype.card V:=by
     exact_mod_cast card_le_univ _
    nlinarith
end Side
def QiA {V:Type} [Fintype V] {S:Qb V} {E:V->V->Prop} {C':V->Fin S.Δ->Prop}
  (X:E4.ZB S E C') (B BX nR P:ℝ) (hB:X.B<=B) (ZA:X.BX<=BX) (hnR:X.nR<=nR)
  (hP:X.P<=P):E4.ZB S E C' where
 c:=X.c
 μ:=X.μ
 m:=X.m
 β:=X.β
 C:=X.C
 hG:=X.hG
 Qbx:=X.Qbx
 B:=B
 BX:=BX
 nR:=nR
 P:=P
 ZA:=λ x=>(X.ZA x).trans ZA
 QeA:=X.QeA.trans ZA
 hB:=λ w=>(X.hB w).trans hB
 hnW:=X.hnW.trans hB
 hnR:=X.hnR.trans hnR
 hP:=X.hP.trans (by linarith)
lemma QeY {μ L n:ℕ} {δ τ γ s g eX eB eR eP cv cc hs ℓ ms:ℝ}
  (hC:Qcw μ L n δ τ γ s g eX eB eR eP cv cc hs ℓ ms):0<=tG L g eR eP:=by
 unfold tG;have:=hC.heP;have:=hC.heR;have:=hC.ZN;positivity
set_option maxHeartbeats 1000000 in
theorem QbU {N μ L n:ℕ} {δ τ γ s g eX eB eR eP cv cc hs ℓ ms a:ℝ}
  {gD nA:ℕ->ℝ}
  (hN:80<=N) (hC:Qcw μ L n δ τ γ s g eX eB eR eP cv cc hs ℓ ms)
  (hg: ∀Δ:ℕ,2^N<=Δ->0<=gD Δ/\gD Δ<=g*Δ)
  (hnA: ∀Δ:ℕ,2^N<=Δ->nA Δ<=a*(Δ:ℝ)^2)
  (hF:T4FSet.FExpA N gD a μ eB eX eR eP):
  Cut.AbsEBn N δ τ γ s gD nA (λ Δ=>cv*Δ) (λ Δ=>cc*Δ)
   (λ Δ=>tG L g eR eP*(Δ:ℝ)^2):=by
 intro V _ deq H inst Δ P Qj side hΔN hV hbip hcut hcovs hbalH hP hPc De Dc hDe hDc hDg hDbal
  hArc
 have hinst:inst=λ a c=>Classical.propDecidable (H.Adj a c):=Subsingleton.elim _ _
 subst hinst
 have hdeq:deq=λ a c=>Classical.propDecidable (a=c):=Subsingleton.elim _ _
 subst hdeq
 have hD:(2:ℝ)^80<=(Δ:ℝ):=by
  have:2^80<=Δ:=le_trans (Nat.pow_le_pow_right (by norm_num) hN) hΔN
  exact_mod_cast this
 have hD0:(0:ℝ)<Δ:=lt_of_lt_of_le (by positivity) hD
 have ht0:=QeY hC
 have hcc0:0<cc:=by have:=hC.kC;have:=hC.ZN;have:=JT;linarith
 obtain⟨hgd0,hgd⟩:=hg Δ hΔN
 by_cases hVe:IsEmpty V
 · refine⟨λ _ _=>False,λ _ _=>False,by simp,by simp,⟨λ v=>isEmptyElim v, ?_⟩,
    λ v=>isEmptyElim v,λ c=> ?_, ?_, ?_⟩
   ·intro c;cases Qj<;>simp
   ·simp only[Set.setOf_false,Set.ncard_empty,Nat.cast_zero];positivity
   ·simp only[Set.setOf_false,Set.ncard_empty,Nat.cast_zero];positivity
   · intro Je Jc hJe hJc _
     exact⟨λ u=>isEmptyElim u,λ u=>isEmptyElim u,λ u=>isEmptyElim u,
      λ v=>isEmptyElim v⟩
 obtain⟨v0⟩:Nonempty V:=not_isEmpty_iff.mp hVe
 let S:Qb V:=⟨H,Δ,P,Qj,side,hbip⟩
 have hbalI: ∀E C,Q8.QF.Zb Qj side E C↔S.Zb E C:=by
  intro E C;simp only[Q8.QF.Zb,Qb.Zb,T2.ZK];rfl
 have hSub:S.Sub De Dc:=⟨λ u v h=>⟨(hDe u v h).2,(hDe u v h).1⟩,hDc⟩
 have hDgS:S.Dg De Dc (gD Δ):=by
  simp only[Q8.QF.Dg,T2.ZK] at hDg;exact hDg
 have hArc':((#{p:V×V | De p.1 p.2}+
   #{q:V×Fin S.Δ | Dc q.1 q.2}:ℕ):ℝ)<=a*(S.Δ:ℝ)^2:=by
  have h1:=hnA Δ hΔN
  unfold Cut.arcs at hArc
  push_cast
  exact hArc.trans h1
 obtain⟨X,hXμ,hXB,hXBX,hXnR,hXP⟩:=
  hF V S De Dc hΔN hV hSub ((hbalI _ _).1 hDbal) hDgS hArc'
 set D:ℝ:=(Δ:ℝ) with hDdef
 set gd:=gD Δ with hgddef
 set X':=QiA X (eB*D) (eX*D) (eR*D^2) (eP*D^2) hXB hXBX hXnR hXP with hX'
 have hX'μ:X'.μ=μ:=hXμ
 set Tb:=E4.Qaa X' L (3/2*D*gd) with hTbdef
 have hTb:Tb=4*L*(eP*D^2)+10*(eR*D^2)+2*(3/2*D*gd):=rfl
 have ZD:(3:ℝ)<=L:=by exact_mod_cast hC.ZD
 have hTb0:0<=Tb:=by
  rw[hTb];have:=hC.heP;have:=hC.heR;positivity
 have hTbt:Tb<=tG L g eR eP*D^2:=by
  rw[hTb];unfold tG;have:=mul_le_mul_of_nonneg_left hgd hD0.le;linarith
 have hdegP: ∀v,H.degree v=(P v).card:=λ v=>(hP v).1.symm
 have ZR: ∀v,(1-δ)*D<=S.H.degree v:=by
  intro v;show (1-δ)*D<=H.degree v;rw[hdegP];have:=(hP v).2;linarith
 have hmax: ∀v,(S.H.degree v:ℝ)<=D:=by
  intro v;show (H.degree v:ℝ)<=Δ;rw[hdegP];have:=card_le_univ (P v);rw[Fintype.card_fin] at this;exact_mod_cast this
 have hside:=QbQ S hC.QbM hC.QbK hC.Qjs hC.hms ((hbalI _ _).1 hbalH)
  (λ v=>(hP v).2) hcovs
 have hpath:=Qit hC hD hgd0 hgd S hTbt hTb0 hcut ZR hmax hside
 have hcA:(1-δ)*D<=(#{u | S.Qs u}:ℝ):=by
  have QbK:=hC.QbK
  obtain⟨u,hu⟩: ∃u,Qj=false\/side u=false:=by
   by_cases h1:Qj=false
   ·exact⟨v0,Or.inl h1⟩
   by_cases h2:side v0=false
   ·exact⟨v0,Or.inr h2⟩
   have hpos:0<H.degree v0:=by
    have:=ZR v0;have:(0:ℝ)<H.degree v0:=lt_of_lt_of_le (by nlinarith) this
    exact_mod_cast this
   obtain⟨w,hw⟩:=(H.degree_pos_iff_exists_adj v0).mp hpos;have hb:Qj=true:=by simpa using h1
   have:=hbip hb v0 w hw;refine⟨w,Or.inr ?_⟩;revert this h2;cases side v0<;>cases side w<;>simp
  have hsub:univ.filter (H.Adj u)⊆univ.filter λ u=>S.Qs u:=by
   intro w hw;simp only[mem_filter,mem_univ,true_and] at hw⊢;show Qj=false\/side w=true;rcases hu with h | h
   ·exact Or.inl h
   · cases hb:Qj
     ·exact Or.inl rfl
     · have:=hbip hb u w hw
       rw[h] at this
       exact Or.inr (by simpa using this)
  have e: #(univ.filter (H.Adj u))=H.degree u:=by
   rw[<-SimpleGraph.card_neighborFinset_eq_degree];congr 1;ext;simp
  have h1:=card_le_card hsub;rw[e] at h1;have h2:=ZR u;have h3:(H.degree u:ℝ)<= #{u | S.Qs u}:=by exact_mod_cast h1
  exact h2.trans h3
 have WN: ∀k,(#{v | S.Qs v/\k∉S.P v}:ℝ)<=γ*D/\
   (#{v | S.QK v/\k∉S.P v}:ℝ)<=γ*D:=by
  intro k
  have h:=hPc k
  simp only[T2.ZK] at h
  have e1:univ.filter (λ v=>S.Qs v/\k∉S.P v)=
    univ.filter (λ v=>(Qj=true->side v=true)/\k∉P v):=by
   ext v;simp only[mem_filter,mem_univ,true_and]
   cases hb:Qj<;>simp[Qb.Qs,S,hb]
  have e2:univ.filter (λ v=>S.QK v/\k∉S.P v)=
    univ.filter (λ v=>(Qj=true->side v=false)/\k∉P v):=by
   ext v;simp only[mem_filter,mem_univ,true_and]
   cases hb:Qj<;>simp[Qb.QK,S,hb]
  rw[e1,e2]
  exact h
 have WI: ∀v,E4.Qt S v<=ℓ*D:=by
  intro v;unfold E4.Qt;have e:=card_filter_add_card_filter_not (s:=(univ:Finset (Fin Δ))) (λ k=>k∈P v);have e2:(univ:Finset (Fin Δ)).filter (λ k=>k∈P v)=P v:=by ext;simp
  rw[e2,card_univ,Fintype.card_fin] at e
  have e3:(#{k | k∉S.P v}:ℝ)=Δ-(P v).card:=by
   have:(#{k | k∉P v}:ℝ)+(P v).card=Δ:=by exact_mod_cast(by omega:_)
   show (#{k | k∉P v}:ℝ)=Δ-(P v).card;linarith
  rw[e3];have:=(hP v).2;have:=mul_le_mul_of_nonneg_right hC.Qc1 hD0.le;linarith
 have hε:=Ju hD
 have hε0:=JT
 have hb:E4.Qca S X' L gd gd (3/2*D*gd) (cv*D) (cc*D) (cv*D-4)
   (cc*D-((L:ℝ)+1)*(10/2)) (hs*D) (ℓ*D) (γ*D) ((1-δ)*D):=
  { hL:=hC.hL
    ZD:=hC.ZD
    ZR:=ZR
    hcA:=hcA
    WN:=WN
    WI:=WI
    Wu:=mul_pos hC.Wu hD0
    QfD:=by have:=hC.QcU;positivity
    J5:=hgd0
    hsl:=mul_le_mul_of_nonneg_right hC.QeL hD0.le
    JM:=by rw[hX'μ];exact Qhp hC hD hgd0 hgd
    fixC:=by rw[hX'μ];exact Qih hC hD hgd0 hgd
    psi:=by rw[hX'μ];exact QiI hC hD hgd0 hgd
    Qiv:=by rw[hX'μ];exact QhE hC hD hgd0 hgd
    QeF:=by have:=hC.kV;have:=hC.ZN;linarith[mul_le_mul_of_nonneg_right (by linarith:Qh<=cv) hD0.le,Ju hD]
    QcH:=by
     have:=hC.kC;have:=hC.ZN;have:=hC.JK;have:(L:ℝ)<=15:=by exact_mod_cast hC.JK
     linarith[mul_le_mul_of_nonneg_right (by linarith:Qh<=cc) hD0.le,Ju hD]
    Qa9:=by linarith
    Qbr:=by linarith
    c0:=Qjj hC hD hgd0 hgd hTbt hTb0
    path:=hpath}
 have hDv: ∀v,(T8.QM S De Dc v:ℝ)<=gd:=by
  intro v;unfold T8.QM;push_cast;exact hDgS.1 v
 have hDc': ∀k,(T8.Qw S Dc k:ℝ)<=gd:=λ k=>hDgS.2 k
 have hsumE:tot De= ∑v,#{w | De v w}:=by
  unfold tot;rw[Finset.card_filter,Fintype.sum_prod_type];refine sum_congr rfl λ v _=> ?_;rw[Finset.card_filter]
 have hsumC: #{p:V×Fin S.Δ | Dc p.1 p.2}=
   ∑v,#{c:Fin S.Δ | Dc v c}:=by
  rw[Finset.card_filter,Fintype.sum_prod_type]
  refine sum_congr rfl λ v _=> ?_
  rw[Finset.card_filter]
 have hsumC': #{p:V×Fin S.Δ | Dc p.1 p.2}=
   ∑c:Fin S.Δ,#{v | Dc v c}:=by
  rw[Finset.card_filter,Fintype.sum_prod_type_right]
  refine sum_congr rfl λ c _=> ?_
  rw[Finset.card_filter]
 have hDt:((tot De:ℕ):ℝ)+ #{p:V×Fin S.Δ | Dc p.1 p.2}<=
   2*(3/2*D*gd):=by
  rw[hsumE,hsumC]
  push_cast
  rw[<-sum_add_distrib]
  calc∑v,((#{w | De v w}:ℝ)+ #{c:Fin S.Δ | Dc v c})
     <= ∑_v:V,gd:=sum_le_sum λ v _=>hDgS.1 v
   _=Fintype.card V*gd:=by simp
   _<=3*D*gd:=mul_le_mul_of_nonneg_right hV.le hgd0
   _=2*(3/2*D*gd):=by ring
 have hDcN:(#{p:V×Fin S.Δ | Dc p.1 p.2}:ℝ)<=3/2*D*gd:=by
  rw[hsumC'];push_cast
  calc ∑c:Fin S.Δ,(#{v | Dc v c}:ℝ)<= ∑_c:Fin S.Δ,gd:=
        sum_le_sum λ c _=>hDgS.2 c
   _=D*gd:=by simp[D];exact Or.inl rfl
   _<=3/2*D*gd:=by linarith[mul_nonneg hD0.le hgd0]
 obtain⟨Re,Rc,hRs,hRb,hRe,hRc,hRd,hRt,hRJ⟩:=
  E4.Qjc S X' L hb hSub hDv hDc' hDt hDcN
 refine⟨Re,Rc,λ u v h=>⟨(hRs.1 u v h).2,(hRs.1 u v h).1,hRe u v h⟩,
  λ v c h=>⟨hRs.2 v c h,hRc v c h⟩,(hbalI _ _).2 hRb, ?_, ?_, ?_, ?_⟩
 · intro v
   simp only[T2.ZK]
   exact hRd.1 v
 · intro c
   simp only[T2.ZK]
   exact hRd.2 c
 · have e:({p:V×V | Re p.1 p.2}.ncard:ℝ)=(tot Re:ℝ):=by
    unfold tot;rw[T2.ZK]
   rw[e];exact hRt.trans hTbt
 · intro Je Jc hJ1 hJ2 hJb
   exact hRJ Je Jc ⟨λ u v h=>⟨(hDe u v (hJ1 u v h).2).2,(hJ1 u v h).1⟩,
    λ v c h=>hDc v c (hJ2 v c h)⟩ ((hbalI _ _).1 hJb) (λ u v h=>(hJ1 u v h).2) hJ2
structure QeJ (μ L n:ℕ) (δm τm γm sm gm Xm Bm tm cv cc hs ℓ ms:ℝ):Prop where
 W7:μ<=64
 hL:Odd L
 ZD:3<=L
 JK:L<=15
 hLn:4*n+2<=L
 QbK:δm<1
 Qc1:δm<=ℓ
 Wu:0<hs
 QeL:hs<=ℓ
 hms:sm<=ms*(2-δm)
 Jr:0< ms
 QaX:ms<=8
 kV:Qh<cv-gm
 kC:Qh<cc-gm
 JM:(1+μ)*(2*Xm+Bm)+gm<=cv
 fixC:(1+μ*(((L:ℝ)-1)/2))*Xm+gm<=cc
 psi:(2*μ+1)*Bm<1-δm-γm/hs
 Qam:tm/(cv-gm-Qh)+γm/hs+Qh+2*Xm+max cv cc<1-δm-γm
 Qa4:tm/(2*(cc-gm-Qh))+Qh+2*Xm+max cv cc<1-2*ℓ
 c0:Qh+2*ℓ+8*hs+5*(cv+gm+2*Xm+Bm)+tm/(2*(cc-Qh))<1
 es:1/2^25<=τm-tm-(tm/(cv-Qh)+4*γm+2*cc)-Qh
 JS:1/4+Qh<=1-δm-cv-(tm/(cv-Qh)+4*γm+2*cc)
 Zk:2*ms+12*Qh<(3+2*n)*(1-δm-cv-(tm/(cv-Qh)+4*γm+2*cc))
theorem Qdb {μ L n:ℕ} {δ τ γ s g eX eB eR eP δm τm γm sm gm Xm Bm tm cv cc hs ℓ ms:ℝ}
  (hB:QeJ μ L n δm τm γm sm gm Xm Bm tm cv cc hs ℓ ms)
  (QbM:0<=δ) (hδ:δ<=δm) (hτ:τm<=τ) (QcU:0<=γ) (hγ:γ<=γm) (hss0:0<=s)
  (hss:s<=sm) (ZN:0<=g) (hg:g<=gm) (hX0:0<=eX) (hX:eX<=Xm) (hB0:0<=eB)
  (hBm:eB<=Bm) (hR0:0<=eR) (hP0:0<=eP) (ht:tG L g eR eP<=tm):
  Qcw μ L n δ τ γ s g eX eB eR eP cv cc hs ℓ ms:=by
 have hε:=JT
 have ht0:0<=tG L g eR eP:=by unfold tG;positivity
 have htm:0<=tm:=ht0.trans ht
 have hμ0:(0:ℝ)<=μ:=Nat.cast_nonneg _
 have ZD:(3:ℝ)<=L:=by exact_mod_cast hB.ZD
 have kV:=hB.kV;have kC:=hB.kC;have hs1:=hB.Wu
 have hγs:γ/hs<=γm/hs:=div_le_div_of_nonneg_right (by linarith) hs1.le
 have hzV:tG L g eR eP/(cv-Qh)<=tm/(cv-Qh):=
  div_le_div_of_nonneg_right ht (by linarith)
 have hz:zG L γ g eR eP cv cc<=tm/(cv-Qh)+4*γm+2*cc:=by
  unfold zG;linarith
 have hd:1-δm-cv-(tm/(cv-Qh)+4*γm+2*cc)<=dG L δ γ g eR eP cv cc:=by
  unfold dG;linarith
 have hn0:(0:ℝ)<=3+2*n:=by positivity
 refine⟨hB.W7,hB.hL,hB.ZD,hB.JK,hB.hLn,QbM,by linarith[hB.QbK],by linarith[hB.Qc1],
  hs1,hB.QeL,QcU,ZN,hX0,hB0,hR0,hP0,hss0, ?_,hB.Jr,hB.QaX,by linarith,
  by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_,by linarith[hB.JS], ?_⟩
 ·have:=hB.hms;have:=hB.Jr;linarith[mul_le_mul_of_nonneg_left hδ (le_of_lt hB.Jr)]
 ·have:=hB.JM;linarith[mul_le_mul_of_nonneg_left hX hμ0,mul_le_mul_of_nonneg_left hBm hμ0]
 · have:=hB.fixC
   have:(0:ℝ)<=1+μ*(((L:ℝ)-1)/2):=by
    have:(0:ℝ)<=((L:ℝ)-1)/2:=by linarith
    positivity
   linarith[mul_le_mul_of_nonneg_left hX this]
 ·have:=hB.psi;linarith[mul_le_mul_of_nonneg_left hBm hμ0]
 · have h1:tG L g eR eP/(cv-g-Qh)<=tm/(cv-gm-Qh):=
    div_le_div₀ htm ht (by linarith) (by linarith)
   have:=hB.Qam;linarith
 · have h1:tG L g eR eP/(2*(cc-g-Qh))<=tm/(2*(cc-gm-Qh)):=
    div_le_div₀ htm ht (by linarith) (by linarith)
   have:=hB.Qa4;linarith
 · have h1:tG L g eR eP/(2*(cc-Qh))<=tm/(2*(cc-Qh)):=
    div_le_div_of_nonneg_right ht (by linarith)
   have:=hB.c0;linarith
 ·have:=hB.es;linarith
 · have:=hB.Zk
   have:=mul_le_mul_of_nonneg_left hd hn0
   linarith
theorem Qdx {N:ℕ} {δ τ γ s:ℝ} {gD nA rV rC rT rV' rC' rT':ℕ->ℝ}
  (h:Cut.AbsEBn N δ τ γ s gD nA rV rC rT) (hV: ∀Δ,rV Δ<=rV' Δ) (hC: ∀Δ,rC Δ<=rC' Δ)
  (hT: ∀Δ,rT Δ<=rT' Δ):Cut.AbsEBn N δ τ γ s gD nA rV' rC' rT':=by
 intro V _ _ H _ Δ P Qj side h1 h2 h3 h4 h5 h6 h7 h8 De Dc h9 h10 h11 h12 h13
 obtain⟨Re,Rc,a1,a2,a3,a4,a5,a6,a7⟩:=
  h V H Δ P Qj side h1 h2 h3 h4 h5 h6 h7 h8 De Dc h9 h10 h11 h12 h13
 exact⟨Re,Rc,a1,a2,a3,λ v=>(a4 v).trans (hV Δ),λ c=>(a5 c).trans (hC Δ),
  a6.trans (hT Δ),a7⟩
end
end Qa.Qd.Zx
end
section
namespace Qa.Qd.Zx
noncomputable section
set_option maxHeartbeats 1000000 in
theorem Qcb {N μ L n:ℕ} (hN:80<=N)
  {δ τ γ s g eX eB eR eP a δm τm γm sm gm Xm Bm tm cv cc hs ℓ ms:ℝ} {gD nA:ℕ->ℝ}
  (hBox:QeJ μ L n δm τm γm sm gm Xm Bm tm cv cc hs ℓ ms)
  (QbM:0<=δ) (hδ:δ<=δm) (hτ:τm<=τ) (QcU:0<=γ) (hγ:γ<=γm) (Wu:0<=s)
  (hs:s<=sm) (ZN:0<=g) (hg:g<=gm) (hX0:0<=eX) (hX:eX<=Xm) (hB0:0<=eB)
  (hB:eB<=Bm) (hR0:0<=eR) (hP0:0<=eP) (ht:tG L g eR eP<=tm)
  (J5: ∀Δ:ℕ,2^N<=Δ->0<=gD Δ/\gD Δ<=g*Δ)
  (hnA: ∀Δ:ℕ,2^N<=Δ->nA Δ<=a*(Δ:ℝ)^2) (hF:T4FSet.FExpA N gD a μ eB eX eR eP):
  Cut.AbsEBn N δ τ γ s gD nA (λ Δ=>cv*Δ) (λ Δ=>cc*Δ)
   (λ Δ=>tm*(Δ:ℝ)^2):=by
 have hC:=Qdb hBox QbM hδ hτ QcU hγ Wu hs ZN hg hX0 hX hB0 hB hR0 hP0 ht
 exact Qdx (QbU hN hC J5 hnA hF) (λ _=>le_rfl) (λ _=>le_rfl)
  (λ Δ=>mul_le_mul_of_nonneg_right ht (sq_nonneg _))
end
end Qa.Qd.Zx
end
section
namespace Qa.Qd.T4FGlue16
open Finset Qa.Qd.HallGadget Qa.Qd.T4FGlue
open scoped Classical
noncomputable section
section Qfv
variable {S : Type}
structure Jg (LA LB:Finset S) (term:S->Prop) (E:Finset (S×S)):Prop where
 sub:E⊆LA×ˢ LB
 QhZ: ∀s,(if term s then 1 else 0)+ #(E.filter λ d=>d.1=s)<=16
 QhN: ∀s,(if term s then 1 else 0)+ #(E.filter λ d=>d.2=s)<=16
 pm: ∀Del:Finset S,(∀s∈Del,term s)-> #(LA∩Del)= #(LB∩Del)->
  ∃G,QcN E (LA\Del) (LB\Del) G
lemma QaK (LA LB:Finset S) (term:S->Prop) (h: #LA= #LB) (h15: #LA<=15):
  Jg LA LB term (LA×ˢ LB) where
 sub:=subset_rfl
 QhZ s:=by
  have: #((LA×ˢ LB).filter λ d=>d.1=s)<= #LB:=
   card_le_card_of_injOn Prod.snd (λ d hd=>(mem_product.mp (mem_filter.mp hd).1).2)
    (λ d hd d' hd' he=>by
     have h1:=(mem_filter.mp hd).2;have h2:=(mem_filter.mp hd').2;exact Prod.ext (h1.trans h2.symm) he)
  split_ifs<;>omega
 QhN s:=by
  have: #((LA×ˢ LB).filter λ d=>d.2=s)<= #LA:=
   card_le_card_of_injOn Prod.fst (λ d hd=>(mem_product.mp (mem_filter.mp hd).1).1)
    (λ d hd d' hd' he=>by
     have h1:=(mem_filter.mp hd).2;have h2:=(mem_filter.mp hd').2;exact Prod.ext he (h1.trans h2.symm))
  split_ifs<;>omega
 pm Del _ hD:=by
  refine Qe5 _ _ _ (W9 LA LB Del h hD) λ S' hS'=> ?_;rcases S'.eq_empty_or_nonempty with he | ⟨a,ha⟩
  ·simp[he]
  · have:nbr (LA×ˢ LB) S'∩(LB\Del)=LB\Del:=
     inter_eq_right.mpr λ b hb=>Qby.mpr ⟨a,ha,mem_product.mpr
      ⟨(mem_sdiff.mp (hS' ha)).1,(mem_sdiff.mp hb).1⟩⟩
    rw[this,<-W9 LA LB Del h hD]
    exact card_le_card hS'
section Emb
variable {L : Finset S} {term : S -> Prop} {M : ℕ}
 {h1: #(L.filter term)=M} {h2: #(L.filter λ s=> ¬term s)=M}
end Emb
lemma J6 (LA LB:Finset S) (term:S->Prop) (M:ℕ) (hM:12<=M)
  (hA1: #(LA.filter term)=M) (hA2: #(LA.filter λ s=> ¬term s)=M)
  (hB1: #(LB.filter term)=M) (hB2: #(LB.filter λ s=> ¬term s)=M):
  ∃E,Jg LA LB term E/\ #E<=24*M:=by
 obtain⟨E,h1,h2⟩:=OMA.R_wp_overfull_conjecture_R3_H1_R1_H2_R1_H2_R1.P_link16 LA LB term M hM hA1 hA2 hB1 hB2
 exact⟨E,⟨h1.1,h1.2.1,h1.2.2.1,λ Del hD hc=>let ⟨G,hG⟩:=h1.2.2.2 Del hD hc;⟨G,⟨hG.1,hG.2.1,hG.2.2⟩⟩⟩,h2⟩
end Qfv
section Qa5
variable {S V : Type} [Fintype S] [Fintype V] {ss st : S -> V} {o : V -> ℕ}
variable (term : S -> Prop) (E : V -> V -> Finset (S × S))
theorem QhF (ho:Function.Injective o) (hne: ∀s,ss s≠st s)
  (hE: ∀a b,o a<o b->Jg (lk ss st a b) (lk ss st b a) term (E a b)):
  (∀d∈WK o E,st d.1=ss d.2/\st d.2=ss d.1)/\
  (∀s,(term s-> #((WK o E).filter λ d=>d.1=s\/d.2=s)<=15)/\
   #((WK o E).filter λ d=>d.1=s\/d.2=s)<=16)/\
  (∀Del:Finset S,(∀s∈Del,term s)->
   (∀a b,a≠b-> #(lk ss st a b∩Del)= #(lk ss st b a∩Del))->
   ∃Mt⊆WK o E,∀s,#(Mt.filter λ d=>d.1=s\/d.2=s)=if s∈Del then 0 else 1):=by
 have hsub: ∀a b,o a<o b->E a b⊆lk ss st a b×ˢ lk ss st b a:=λ a b h=>(hE a b h).sub
 have hne': ∀s,o (ss s)≠o (st s):=λ s h=>hne s (ho h)
 refine⟨?_,λ s=> ?_,λ Del hD hc=> ?_⟩
 · intro d hd
   simp only[WK,mem_biUnion,mem_filter,mem_univ,true_and] at hd
   obtain⟨ab,hab,hd⟩:=hd
   have:=mem_product.mp (hsub _ _ hab hd)
   simp only[lk,mem_filter,mem_univ,true_and] at this
   exact⟨this.1.2.trans this.2.1.symm,this.2.2.trans this.1.1.symm⟩
 · rcases lt_or_gt_of_ne (hne' s) with h | h
   · rw[(ZT E hsub s).1 h]
     have:=(hE _ _ h).QhZ s
     split_ifs at this with ht
     ·exact⟨λ _=>by omega,by omega⟩
     ·exact⟨λ h'=>absurd h' ht,by omega⟩
   · rw[(ZT E hsub s).2 h]
     have:=(hE _ _ h).QhN s
     split_ifs at this with ht
     ·exact⟨λ _=>by omega,by omega⟩
     ·exact⟨λ h'=>absurd h' ht,by omega⟩
 · have hG: ∀a b,o a<o b-> ∃G,QcN (E a b) (lk ss st a b\Del) (lk ss st b a\Del) G:=
    λ a b h=>(hE a b h).pm Del hD (hc a b (λ e=>by subst e;omega))
   let G:V->V->Finset (S×S):=λ a b=>if h:o a<o b then(hG a b h).choose else ∅
   have hGs: ∀a b (h:o a<o b),QcN (E a b) (lk ss st a b\Del) (lk ss st b a\Del) (G a b):=
    λ a b h=>by simp only[G,dif_pos h];exact(hG a b h).choose_spec
   have hGsub: ∀a b,o a<o b->G a b⊆lk ss st a b×ˢ lk ss st b a:=
    λ a b h=>(hGs a b h).sub.trans (hsub a b h)
   refine⟨WK o G, ?_,λ s=> ?_⟩
   · intro d hd
     simp only[WK,mem_biUnion,mem_filter,mem_univ,true_and] at hd⊢
     obtain⟨ab,hab,hd⟩:=hd
     exact⟨ab,hab,(hGs _ _ hab).sub hd⟩
   · have hm:s∈lk ss st (ss s) (st s):=by simp[lk]
     rcases lt_or_gt_of_ne (hne' s) with h | h
     · rw[(ZT G hGsub s).1 h,(hGs _ _ h).left s]
       simp[hm]
     · rw[(ZT G hGsub s).2 h,(hGs _ _ h).right s]
       simp[hm]
end Qa5
end
end Qa.Qd.T4FGlue16
end
section
namespace Qa.Qd.T4FOrac16
open Finset Qa.Qd.T8 Qa.Qd.T4F
 Qa.Qd.T4FGlue Qa.Qd.T4FGlue16 Qa.Qd.T4FOrac
 Qa.Qd.HallGadget
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {D : X -> X -> Prop}
section Links
variable {P : FP X D}
lemma Qcy (hc:QT P)
  (hbal: ∀x,#{p:DA D | p.1.1=x}= #{p:DA D | p.1.2=x})
  (a b:P.V) (hab:a≠b) (hh: ¬Q0 a b):
  P.Qf a b+P.Qi a b=P.Qf b a+P.Qi b a/\P.Qf a b+P.Qi a b<=15:=by
 have symm_case: ∀t t' x x':ℕ,t'=t->x=(if 12<=t then t else 0)->x'=(if 12<=t' then t' else 0)->
   ¬(12<=t/\x=t/\t'=t/\x'=t)->t+x=t'+x'/\t+x<=15:=by
  intro t t' x x' h1 h2 h3 h4
  subst h1 h2 h3
  split_ifs at h4⊢with h<;>simp_all<;>omega
 rcases a with x | z | i | j<;>rcases b with y | z' | i' | j'
 ·simp[Qeb,Qas]
 ·exact symm_case _ _ _ _ (W2 hbal x z').symm (by simp[FP.Qi]) (by simp[FP.Qi]) hh
 · have h1:=Wp (P:=P) x i'
   have h2:=Jk hc x i'
   simp only[FP.Qi,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq,if_false,↓reduceIte];omega
 ·simp[Qa1,QaV,FP.Qi]
 ·exact symm_case _ _ _ _ (W2 hbal y z) (by simp[FP.Qi]) (by simp[FP.Qi]) hh
 · have hne:z≠z':=λ h=>hab (by rw[h])
   exact symm_case _ _ _ _ (Qaz z z').symm (by simp[FP.Qi,hne]) (by simp[FP.Qi,Ne.symm hne]) hh
 · have h1:=W1 hc z i'
   have h2:=WV hc z i'
   simp only[FP.Qi,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq,if_false,↓reduceIte];omega
 · have h1:=WU z j'
   have h2:=WZ z j'
   simp only[FP.Qi,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq,if_false,↓reduceIte];omega
 · have h1:=Wp (P:=P) y i
   have h2:=Jk hc y i
   simp only[FP.Qi,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq,if_false,↓reduceIte];omega
 · have h1:=W1 hc z' i
   have h2:=WV hc z' i
   simp only[FP.Qi,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq,if_false,↓reduceIte];omega
 ·simp[Z8,FP.Qi]
 ·simp[Z8,FP.Qi]
 ·simp[Qa1,QaV,FP.Qi]
 · have h1:=WU z' j
   have h2:=WZ z' j
   simp only[FP.Qi,Sum.inr.injEq,Sum.inl.injEq,reduceCtorEq,if_false,↓reduceIte];omega
 ·simp[Z8,FP.Qi]
 ·simp[Z8,FP.Qi]
end Links
section Oracle
variable {P : FP X D}
def Za (a b:P.V):Finset (P.U×P.U):=
 if h:Q0 a b then
  (J6 (L a b) (L b a) term (P.Qf a b) h.1 (Wr a b) (by rw[WF,h.2.1])
   (by rw[Wr,h.2.2.1]) (by rw[WF,h.2.2.2])).choose
 else L a b×ˢ L b a
lemma JY (a b:P.V) (h:Q0 a b):Jg (L a b) (L b a) term (Za a b)/\
  #(Za a b)<=24*P.Qf a b:=by
 unfold Za
 rw[dif_pos h]
 exact(J6 (L a b) (L b a) term (P.Qf a b) h.1 (Wr a b) (by rw[WF,h.2.1])
   (by rw[Wr,h.2.2.1]) (by rw[WF,h.2.2.2])).choose_spec
lemma Js (a b:P.V) (h: ¬Q0 a b):Za a b=L a b×ˢ L b a:=by
 unfold Za;rw[dif_neg h]
lemma QcX (hc:QT P)
  (hbal: ∀x,#{p:DA D | p.1.1=x}= #{p:DA D | p.1.2=x})
  (a b:P.V) (hab:a≠b):Jg (L a b) (L b a) term (Za a b):=by
 by_cases h:Q0 a b
 ·exact(JY a b h).1
 · rw[Js a b h]
   obtain⟨h1,h2⟩:=Qcy hc hbal a b hab h
   exact QaK _ _ _ (by rw[Z6,Z6,h1]) (by rw[Z6];exact h2)
abbrev Q5 (P:FP X D):Finset (P.U×P.U):=WK ord (Za (P:=P))
theorem Qbp (hirr: ∀p:DA D,p.1.1≠p.1.2) (hc:QT P)
  (hbal: ∀x,#{p:DA D | p.1.1=x}= #{p:DA D | p.1.2=x}):
  ∃(hDig: ∀d∈Q5 P,P.ut d.1=P.us d.2/\P.ut d.2=P.us d.1),
  (∀s:(P.Zj hirr (Q5 P) hDig).S,
   (if ∃u,(P.Zj hirr (Q5 P) hDig).name u=s then 1 else 0)+
    #((P.Zj hirr (Q5 P) hDig).Dg.filter λ d=>d.1=s\/d.2=s)<=16)/\
  (∀(J:Finset (DA D)) (fr gr:Fin P.r->Finset (Fin 6×Fin P.H)),QaG P J fr gr->
   ∃Mt⊆(P.Zj hirr (Q5 P) hDig).Dg,∀s:(P.Zj hirr (Q5 P) hDig).S,
    #(Mt.filter λ d=>d.1=s\/d.2=s)=
     if ∃u,(P.Zj hirr (Q5 P) hDig).name u=s/\P.Zi.Z2 (P.QA J fr gr) u then 0 else 1):=by
 have hne: ∀a b:P.V,ord a<ord b->a≠b:=λ a b h e=>by subst e;omega
 obtain⟨hdg,ZR,hpm⟩:=QhF (ss:=P.us) (st:=P.ut) term Za ord_inj (Qbk P)
  λ a b h=>QcX hc hbal a b (hne a b h)
 refine⟨hdg,λ s=> ?_,λ J fr gr hR=> ?_⟩
 · have:=ZR s
   split_ifs with h
   · have h1:=this.1 h
     have e: #((P.Zj hirr (Q5 P) hdg).Dg.filter λ d=>d.1=s\/d.2=s)<=15:=by
      refine le_trans (le_of_eq ?_) h1;congr 1;ext d;simp only[mem_filter]
     omega
   · have h1:=this.2
     have e: #((P.Zj hirr (Q5 P) hdg).Dg.filter λ d=>d.1=s\/d.2=s)<=16:=by
      refine le_trans (le_of_eq ?_) h1;congr 1;ext d;simp only[mem_filter]
     omega
 have hB:=QfV hR
 set Del:Finset P.U:=(univ.filter λ n:P.Tn=>P.Zi.Z2 (P.QA J fr gr) n).map
  ⟨Sum.inl,Sum.inl_injective⟩ with hDel
 have hmem: ∀s,s∈Del↔ ∃u,Sum.inl u=s/\P.Zi.Z2 (P.QA J fr gr) u:=by
  intro s;simp only[hDel,mem_map,mem_filter,mem_univ,true_and,Function.Embedding.coeFn_mk];exact⟨λ ⟨u,h1,h2⟩=>⟨u,h2,h1⟩,λ ⟨u,h1,h2⟩=>⟨u,h2,h1⟩⟩
 have hcnt: ∀a b:P.V,#(lk P.us P.ut a b∩Del)=
   #{u:P.Tn | P.Zi.Z2 (P.QA J fr gr) u/\P.Wq u=a/\P.Wi u=b}:=by
  intro a b
  have:lk P.us P.ut a b∩Del=(univ.filter λ u:P.Tn=>
    P.Zi.Z2 (P.QA J fr gr) u/\P.Wq u=a/\P.Wi u=b).map ⟨Sum.inl,Sum.inl_injective⟩:=by
   ext s
   simp only[mem_inter,hmem,lk,mem_filter,mem_univ,true_and,mem_map,
    Function.Embedding.coeFn_mk]
   constructor
   ·rintro⟨⟨h1,h2⟩,u,rfl,hu⟩;exact⟨u,⟨hu,h1,h2⟩,rfl⟩
   ·rintro⟨u,⟨hu,h1,h2⟩,rfl⟩;exact⟨⟨h1,h2⟩,u,rfl,hu⟩
  rw[this,card_map]
 obtain⟨Mt,hMt,hM⟩:=hpm Del (λ s hs=>by obtain⟨u,rfl,-⟩:=(hmem s).mp hs;exact⟨u,rfl⟩)
  (λ a b hab=>by rw[hcnt,hcnt];convert hB a b hab using 3)
 refine⟨Mt,hMt,λ s=> ?_⟩
 convert hM s using 2
 ·ext d;simp only[mem_filter]
 ·exact(hmem s).symm
end Oracle
end
end Qa.Qd.T4FOrac16
end
section
namespace Qa.Qd.T4FExp16
open Finset Qa.Qd.T8 Qa.Qd.T4F
 Qa.Qd.T4FGlue Qa.Qd.T4FOrac Qa.Qd.T4FCount
 Qa.Qd.T4FGlue16 Qa.Qd.T4FOrac16 Qa.Qd.T4FExp
open scoped Classical
noncomputable section
section Build
variable {X : Type} [Fintype X] {D : X -> X -> Prop} (P : FP X D)
variable {P}
variable (hirr : ∀ p : DA D, p.1.1 ≠ p.1.2) (hDig : ∀ d ∈ Q5 P, P.ut d.1 = P.us d.2 /\ P.ut d.2 = P.us d.1)
abbrev QU:=(P.Zj hirr (Q5 P) hDig).build
abbrev Q1:Qg X D:=QY.QJ (QU hirr hDig)
lemma QcJ (y:P.V): #(univ.filter λ a:DA D⊕(QU hirr hDig).A=>(QU hirr hDig).src a=y)=
  #{p:DA D | (Sum.inl p.1.1:P.V)=y}+ #{s:P.U | P.us s=y}:=by
 rw[card_filter,Fintype.sum_sum_type,card_filter,card_filter];rfl
lemma QcZ (y:P.V): #(univ.filter λ a:DA D⊕(QU hirr hDig).A=>(QU hirr hDig).tgt a=y)=
  #{p:DA D | (Sum.inl p.1.2:P.V)=y}+ #{s:P.U | P.ut s=y}:=by
 rw[card_filter,Fintype.sum_sum_type,card_filter,card_filter];rfl
lemma Qb8 (y:P.V):Qab (Q1 hirr hDig) (QY.psi X (Fin P.H⊕ZO P.r) y)=
  #{p:DA D | (Sum.inl p.1.1:P.V)=y}+
   #{p:DA D | (Sum.inl p.1.2:P.V)=y}+ZZ y:=by
 unfold Qab
 rw[Qen,Qeg]
 have h1:=QcJ hirr hDig y
 have h2:=QcZ hirr hDig y
 unfold ZZ
 rw[h1,h2];ring
theorem Qez (x:X):Qab (Q1 hirr hDig) (Sum.inl x)<=5*(Wo (D:=D) x+QV (D:=D) x):=by
 have h:=Qb8 hirr hDig (Sum.inl x);have e:QY.psi X (Fin P.H⊕ZO P.r) (Sum.inl x)=Sum.inl x:=rfl;rw[e] at h;rw[h]
 have e1: #{p:DA D | (Sum.inl p.1.1:P.V)=Sum.inl x}=QV (D:=D) x:=by
  unfold QV;congr 1;ext p;simp
 have e2: #{p:DA D | (Sum.inl p.1.2:P.V)=Sum.inl x}=Wo (D:=D) x:=by
  unfold Wo;congr 1;ext p;simp
 have:=Qdg (P:=P) x;omega
theorem Qd6 (hc:QT P)
  (hb: ∀z,#{p:DA D | P.g p.1.1=z}<=P.r/\ #{p:DA D | P.g p.1.2=z}<=P.r)
  (w:Fin (Q1 hirr hDig).nW):Qab (Q1 hirr hDig) (Sum.inr w)<=Bf P.H P.r:=by
 set w':=(QY.eW:(Fin P.H⊕ZO P.r) ≃_).symm w
 have e:QY.psi X (Fin P.H⊕ZO P.r) (Sum.inr w')=Sum.inr w:=by
  simp[QY.psi,w']
 have h:=Qb8 hirr hDig (Sum.inr w')
 rw[e] at h
 rw[h]
 have e1: #{p:DA D | (Sum.inl p.1.1:P.V)=Sum.inr w'}=0:=by
  simp
 have e2: #{p:DA D | (Sum.inl p.1.2:P.V)=Sum.inr w'}=0:=by
  simp
 rw[e1,e2,zero_add,zero_add]
 unfold Bf
 rcases w' with z | i | j
 ·have:=QcE hc z (hb z);omega
 ·have:=QcL hc i;omega
 ·have:=QbF (P:=P) j;omega
lemma QgA:(Q1 hirr hDig).nW=P.H+2*P.r:=by
 simp[QY.QJ,two_mul]
theorem QgL (hc:QT P)
  (hb: ∀z,#{p:DA D | P.g p.1.1=z}<=P.r/\ #{p:DA D | P.g p.1.2=z}<=P.r):
  2*(Q1 hirr hDig).nR<=8*Fintype.card (DA D)+108*P.H*P.r:=by
 have h1:(Q1 hirr hDig).nR=Fintype.card P.U:=rfl
 have h2: ∀f:P.U->P.V,∑v,#{s:P.U | f s=v}=Fintype.card P.U:=λ f=>by
  rw[<-card_univ,card_eq_sum_card_fiberwise (f:=f) (s:=univ) (t:=univ) (λ _ _=>mem_univ _)]
 have h3:2*Fintype.card P.U= ∑v,ZZ (P:=P) v:=by
  unfold ZZ;rw[sum_add_distrib,h2 P.us,h2 P.ut];ring
 rw[h1,h3,QaC]
 have hX: ∑x,ZZ (P:=P) (Sum.inl x)<=8*Fintype.card (DA D):=by
  refine(sum_le_sum λ x _=>Qdg (P:=P) x).trans (le_of_eq ?_);rw[<-mul_sum,sum_add_distrib,QbJ,JI];ring
 have hB: ∑z,ZZ (P:=P) (Sum.inr (Sum.inl z))<=78*P.H*P.r:=
  (sum_le_sum λ z _=>QcE hc z (hb z)).trans (by simp[mul_comm,mul_left_comm])
 have hL: ∑i,ZZ (P:=P) (Sum.inr (Sum.inr (Sum.inl i)))<=18*P.H*P.r:=
  (sum_le_sum λ i _=>QcL hc i).trans (by simp[mul_comm,mul_left_comm])
 have hD: ∑j,ZZ (P:=P) (Sum.inr (Sum.inr (Sum.inr j)))<=12*P.H*P.r:=
  (sum_le_sum λ j _=>QbF (P:=P) j).trans (by simp[mul_comm,mul_left_comm])
 nlinarith
end Build
section Weight
variable {X : Type} [Fintype X] {D : X -> X -> Prop} {P : FP X D}
variable (hirr : ∀ p : DA D, p.1.1 ≠ p.1.2) (hDig : ∀ d ∈ Q5 P, P.ut d.1 = P.us d.2 /\ P.ut d.2 = P.us d.1)
def Q3 (a b:P.V):ℕ:=if a=b then 0 else if Q0 a b then 25*P.Qf a b else sz a b*(1+sz a b)
def ZF (s:P.U):ℕ:= #((Q5 P).filter λ d=>d.1=s\/d.2=s)
lemma Qcn (hc:QT P)
  (hbal: ∀x,#{p:DA D | p.1.1=x}= #{p:DA D | p.1.2=x})
  (a b:P.V):
  ∑s∈lk P.us P.ut a b,((if term s then 1 else 0)+ZF s)<=Q3 a b:=by
 by_cases hab:a=b
 · subst hab
   have:lk P.us P.ut a a=∅:=by
    ext s;simp only[lk,mem_filter,mem_univ,true_and,Finset.notMem_empty,iff_false];rintro⟨h1,h2⟩;exact Qbk P s (h1.trans h2.symm)
   simp[this]
 rw[sum_add_distrib]
 have hne': ∀a b:P.V,ord a<ord b->a≠b:=λ a b h e=>by subst e;omega
 have hsub: ∀a b:P.V,ord a<ord b->Za a b⊆lk P.us P.ut a b×ˢ lk P.us P.ut b a:=
  λ a b h=>(QcX hc hbal a b (hne' a b h)).sub
 have ht: ∑s∈lk P.us P.ut a b,(if term s then 1 else 0)=P.Qf a b:=by
  rw[sum_boole];simpa using Wr (P:=P) a b
 have hd: ∑s∈lk P.us P.ut a b,ZF s<=max #(Za a b) #(Za b a):=by
  have hord:ord a≠ord b:=λ h=>hab (ord_inj h);rcases lt_or_gt_of_ne hord with h | h
  · have e: ∀s∈lk P.us P.ut a b,ZF s= #((Za a b).filter λ d=>d.1=s):=by
     intro s hs;simp only[lk,mem_filter,mem_univ,true_and] at hs;have:=(ZT Za hsub s).1 (by rw[hs.1,hs.2];exact h)
     rw[hs.1,hs.2] at this;unfold ZF;congr 1;ext d;have h':=Finset.ext_iff.mp this d;simp only[mem_filter] at h'⊢;exact h'
    rw[sum_congr rfl e];refine le_trans (le_of_eq ?_) (le_max_left _ _)
    rw[card_eq_sum_card_fiberwise (f:=Prod.fst) (s:=Za a b) (t:=lk P.us P.ut a b)
     (λ d hd=>(mem_product.mp (hsub a b h hd)).1)]
  · have e: ∀s∈lk P.us P.ut a b,ZF s= #((Za b a).filter λ d=>d.2=s):=by
     intro s hs;simp only[lk,mem_filter,mem_univ,true_and] at hs;have:=(ZT Za hsub s).2 (by rw[hs.1,hs.2];exact h)
     rw[hs.1,hs.2] at this;unfold ZF;congr 1;ext d;have h':=Finset.ext_iff.mp this d;simp only[mem_filter] at h'⊢;exact h'
    rw[sum_congr rfl e];refine le_trans (le_of_eq ?_) (le_max_right _ _)
    rw[card_eq_sum_card_fiberwise (f:=Prod.snd) (s:=Za b a) (t:=lk P.us P.ut a b)
     (λ d hd=>(mem_product.mp (hsub b a h hd)).2)]
 rw[ht]
 unfold Q3
 rw[if_neg hab]
 by_cases hh:Q0 a b
 · rw[if_pos hh]
   have h1:=(JY a b hh).2
   have hh':Q0 b a:=by
    obtain⟨q1,q2,q3,q4⟩:=hh;exact⟨by omega,by omega,by omega,by omega⟩
   have h2:=(JY b a hh').2
   have:max #(Za a b) #(Za b a)<=24*P.Qf a b:=by
    rw[hh.2.2.1] at h2;exact max_le h1 h2
   omega
 · rw[if_neg hh]
   have hh': ¬Q0 b a:=by
    rintro⟨q1,q2,q3,q4⟩;exact hh ⟨by omega,by omega,by omega,by omega⟩
   obtain⟨hs1,-⟩:=Qa8 hc hbal a b hab hh
   have e1: #(Za a b)=sz a b*sz a b:=by
    rw[Js a b hh,card_product,Z6,Z6];unfold sz;rw[hs1]
   have e2: #(Za b a)=sz a b*sz a b:=by
    rw[Js b a hh',card_product,Z6,Z6];unfold sz;rw[hs1]
   rw[e1,e2,max_self] at hd
   have:P.Qf a b<=sz a b:=Nat.le_add_right _ _
   nlinarith
lemma Qfo (hc:QT P)
  (hbal: ∀x,#{p:DA D | p.1.1=x}= #{p:DA D | p.1.2=x})
  (a b:P.V):Q3 a b=Q3 b a:=by
 unfold Q3
 by_cases hab:a=b
 ·subst hab;rfl
 rw[if_neg hab,if_neg (Ne.symm hab)]
 by_cases hh:Q0 a b
 · have hh':Q0 b a:=by
    obtain⟨q1,q2,q3,q4⟩:=hh;exact⟨by omega,by omega,by omega,by omega⟩
   rw[if_pos hh,if_pos hh',hh.2.2.1]
 · have hh': ¬Q0 b a:=by
    rintro⟨q1,q2,q3,q4⟩;exact hh ⟨by omega,by omega,by omega,by omega⟩
   rw[if_neg hh,if_neg hh'];obtain⟨hs1,-⟩:=Qa8 hc hbal a b hab hh;unfold sz;rw[hs1]
lemma ZQ (a b:P.V) (h:P.Qf a b<12):Q3 a b<=sz a b*(1+sz a b):=by
 unfold Q3;split_ifs with h1 h2
 ·exact Nat.zero_le _
 ·exact absurd h2.1 (by omega)
 ·exact le_rfl
lemma QbI (a b:P.V) (h: ¬Q0 a b->P.Qf a b<12/\P.Qi a b=0):
  Q3 a b<=25*P.Qf a b:=by
 unfold Q3;split_ifs with h1 h2
 ·exact Nat.zero_le _
 ·exact le_rfl
 · obtain⟨q1,q2⟩:=h h2
   unfold sz;rw[q2,add_zero];nlinarith
lemma Qgv (hbal: ∀x,#{p:DA D | p.1.1=x}= #{p:DA D | p.1.2=x})
  (x:X) (z:Fin P.H):Q3 (P:=P) (.inl x) (.inr (.inl z))<=25*P.Qf (.inl x) (.inr (.inl z)):=by
 refine QbI _ _ λ hh=> ?_
 have hs:=W2 (P:=P) hbal x z
 by_cases h12:12<=P.Qf (.inl x) (.inr (.inl z))
 ·exact absurd ⟨h12,by simp[FP.Qi,h12],hs.symm,by simp[FP.Qi,<-hs,h12]⟩ hh
 ·exact⟨by omega,by simp[FP.Qi,h12]⟩
lemma QgU (hbal: ∀x,#{p:DA D | p.1.1=x}= #{p:DA D | p.1.2=x})
  (x:X) (z:Fin P.H):Q3 (P:=P) (.inr (.inl z)) (.inl x)<=25*P.Qf (.inr (.inl z)) (.inl x):=by
 refine QbI _ _ λ hh=> ?_
 have hs:=W2 (P:=P) hbal x z
 by_cases h12:12<=P.Qf (.inr (.inl z)) (.inl x)
 ·exact absurd ⟨h12,by simp[FP.Qi,h12],hs,by simp[FP.Qi,hs,h12]⟩ hh
 ·exact⟨by omega,by simp[FP.Qi,h12]⟩
lemma Qhc (z z':Fin P.H):Q3 (P:=P) (.inr (.inl z)) (.inr (.inl z'))<=25*P.Qf (.inr (.inl z)) (.inr (.inl z')):=by
 by_cases hz:z=z'
 ·subst hz;unfold Q3;simp
 refine QbI _ _ λ hh=> ?_;have hs:=Qaz (P:=P) z z';have hz':(Sum.inr (Sum.inl z):P.V)≠Sum.inr (Sum.inl z'):=λ h=>hz (by simpa using h)
 by_cases h12:12<=P.Qf (.inr (.inl z)) (.inr (.inl z'))
 ·exact absurd ⟨h12,by simp[FP.Qi,h12,hz],hs.symm,by simp[FP.Qi,<-hs,h12,Ne.symm hz]⟩ hh
 ·exact⟨by omega,by simp[FP.Qi,h12,hz]⟩
variable (P) in
def QbO:P.V->P.V->ℕ
 | .inl x, .inr (.inl z)=>225*P.Qf (.inl x) (.inr (.inl z))
 | .inr (.inl z), .inl x=>225*P.Qf (.inr (.inl z)) (.inl x)
 | .inl x, .inr (.inr (.inl i))=>27*P.Qf (.inl x) (.inr (.inr (.inl i)))
 | .inr (.inr (.inl i)), .inl x=>27*P.Qf (.inl x) (.inr (.inr (.inl i)))
 | .inr (.inl z), .inr (.inl z')=>150*P.Qf (.inr (.inl z)) (.inr (.inl z'))
 | .inr (.inl _), .inr (.inr (.inl _))=>336
 | .inr (.inr (.inl _)), .inr (.inl _)=>336
 | .inr (.inl _), .inr (.inr (.inr _))=>252
 | .inr (.inr (.inr _)), .inr (.inl _)=>252
 | _,_=>0
lemma Z1 (a b:P.V) (ht:P.Qf a b=0) (hx:P.Qi a b=0):Q3 a b=0:=by
 have:=ZQ a b (by omega)
 simp only[sz,ht,hx] at this;omega
lemma QeR (hc:QT P)
  (hbal: ∀x,#{p:DA D | p.1.1=x}= #{p:DA D | p.1.2=x})
  (κ:X->ℕ) (hκ: ∀x,κ x<3) (a b:P.V):
  (Zn κ a b+Zn κ b a)*Q3 a b<=QbO P a b:=by
 have h9:=QgD (P:=P) κ hκ a b
 rcases a with x | z | i | j<;>rcases b with y | z' | i' | j'<;>simp only[QbO]
 ·rw[Z1 _ _ (Qeb x y) (Qhg x y)];simp
 ·have:=Qgv (P:=P) hbal x z';nlinarith
 · have h1:=ZQ (P:=P) (.inl x) (.inr (.inr (.inl i'))) (by have:=Jk hc x i';omega)
   have h2:=Jk hc x i'
   rw[Qhh] at h1
   have h3:Q3 (P:=P) (.inl x) (.inr (.inr (.inl i')))<=3*P.Qf (.inl x) (.inr (.inr (.inl i'))):=by
    nlinarith
   nlinarith
 ·rw[Z1 _ _ (Qa1 x j') (QbC x _)];simp
 ·have:=QgU (P:=P) hbal y z;nlinarith
 ·have:=Qhc (P:=P) z z';rw[Qbt] at h9⊢;nlinarith
 · have h1:=ZQ (P:=P) (.inr (.inl z)) (.inr (.inr (.inl i'))) (by have:=W1 hc z i';omega)
   have h2:=(JQ (P:=P) z (.inl i')).1
   have:=W1 hc z i';have:=WV hc z i'
   have h3:sz (P:=P) (.inr (.inl z)) (.inr (.inr (.inl i')))<=7:=by omega
   have h4:Q3 (P:=P) (.inr (.inl z)) (.inr (.inr (.inl i')))<=56:=by nlinarith
   rw[Qbt];omega
 · have h1:=ZQ (P:=P) (.inr (.inl z)) (.inr (.inr (.inr j'))) (by have:=WU (P:=P) z j';omega)
   have h2:=(JQ (P:=P) z (.inr j')).1
   have:=WU (P:=P) z j';have:=WZ (P:=P) z j'
   have h3:sz (P:=P) (.inr (.inl z)) (.inr (.inr (.inr j')))<=6:=by omega
   have h4:Q3 (P:=P) (.inr (.inl z)) (.inr (.inr (.inr j')))<=42:=by nlinarith
   rw[Qbt];omega
 · have h1:=ZQ (P:=P) (.inr (.inr (.inl i))) (.inl y) (by rw[<-Wp];have:=Jk hc y i;omega)
   have h2:=Jk hc y i
   rw[Qim] at h1
   have h3:Q3 (P:=P) (.inr (.inr (.inl i))) (.inl y)<=3*P.Qf (.inl y) (.inr (.inr (.inl i))):=by
    nlinarith
   nlinarith
 · have h1:=ZQ (P:=P) (.inr (.inr (.inl i))) (.inr (.inl z')) (by have:=WV hc z' i;omega)
   have h2:=(JQ (P:=P) z' (.inl i)).2
   have:=W1 hc z' i;have:=WV hc z' i
   have h3:sz (P:=P) (.inr (.inr (.inl i))) (.inr (.inl z'))<=7:=by omega
   have h4:Q3 (P:=P) (.inr (.inr (.inl i))) (.inr (.inl z'))<=56:=by nlinarith
   rw[Qbt];omega
 ·rw[Z1 _ _ (Z8 _ _) (Qao _ _)];simp
 ·rw[Z1 _ _ (Z8 _ _) (Qao _ _)];simp
 ·rw[Z1 _ _ (QaV y j) (QbY y _)];simp
 · have h1:=ZQ (P:=P) (.inr (.inr (.inr j))) (.inr (.inl z')) (by have:=WZ (P:=P) z' j;omega)
   have h2:=(JQ (P:=P) z' (.inr j)).2
   have:=WU (P:=P) z' j;have:=WZ (P:=P) z' j
   have h3:sz (P:=P) (.inr (.inr (.inr j))) (.inr (.inl z'))<=6:=by omega
   have h4:Q3 (P:=P) (.inr (.inr (.inr j))) (.inr (.inl z'))<=42:=by nlinarith
   rw[Qbt];omega
 ·rw[Z1 _ _ (Z8 _ _) (Qao _ _)];simp
 ·rw[Z1 _ _ (Z8 _ _) (Qao _ _)];simp
lemma Qfw: ∑a,∑b,QbO P a b=225* ∑x,∑z,P.Qf (.inl x) (.inr (.inl z))+
  (225* ∑z,∑x,P.Qf (.inr (.inl z)) (.inl x)+(27* ∑x,∑i,P.Qf (.inl x) (.inr (.inr (.inl i)))+
  (27* ∑i,∑x,P.Qf (.inl x) (.inr (.inr (.inl i)))+
  (150* ∑z,∑z',P.Qf (.inr (.inl z)) (.inr (.inl z'))+1176*(P.H*P.r))))):=by
 simp only[QaC,QbO,sum_const_zero,add_zero,zero_add,<-mul_sum,sum_const,card_univ,Fintype.card_fin,
  smul_eq_mul]
 simp only[sum_add_distrib,<-mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
 ring
lemma QdE: ∑a,∑b,QbO P a b<=558*Fintype.card (DA D)+2976*(P.H*P.r):=by
 rw[Qfw]
 have e1: ∑x,∑z,P.Qf (.inl x) (.inr (.inl z))=Fintype.card (DA D):=by
  simp only[QdW,QbJ]
 have e2: ∑z,∑x,P.Qf (.inr (.inl z)) (.inl x)=Fintype.card (DA D):=by
  rw[sum_comm];simp only[Qd0,JI]
 have e3: ∑x,∑i,P.Qf (.inl x) (.inr (.inr (.inl i)))=2*Fintype.card (DA D):=by
  simp only[QdH,sum_add_distrib,QbJ,JI];ring
 have e4: ∑i,∑x,P.Qf (.inl x) (.inr (.inr (.inl i)))=2*Fintype.card (DA D):=by
  rw[sum_comm,e3]
 have e5: ∑z,∑z',P.Qf (.inr (.inl z)) (.inr (.inl z'))<=12*(P.H*P.r):=by
  simp only[QdZ]
  have: ∀z:Fin P.H,P.r* #(P.Qz.filter λ a=>a.2=z)+P.r* #(P.Qz.filter λ a=>P.π a.1 a.2=z)
     <=12*P.r:=λ z=>by
   have:=Qbs (P:=P) z;have:=Qct (P:=P) z;nlinarith
  refine(sum_le_sum λ z _=>this z).trans (le_of_eq ?_);simp only[sum_const,card_univ,Fintype.card_fin,smul_eq_mul];ring
 rw[e1,e2,e3,e4];nlinarith
lemma QbS (κ:X->ℕ):
  ∑r,QaZ κ (Q1 hirr hDig) r*
    #{f | (Sum.inr r:DA D⊕Fin (Q1 hirr hDig).nR)∈(Q1 hirr hDig).mem f}=
   ∑s:P.U,Zn κ (P.us s) (P.ut s)*
    #{f | (Sum.inr s:DA D⊕(QU hirr hDig).A)∈(QU hirr hDig).mem f}:=by
 symm
 refine Fintype.sum_equiv (QY.eA (QU hirr hDig)) _ _ λ s=> ?_
 rw[QeQ]
 congr 1
 unfold QaZ Zn
 have e1:(Q1 hirr hDig).rt (QY.eA (QU hirr hDig) s)=QY.psi X (Fin P.H⊕ZO P.r) (P.ut s):=by
  simp[QY.QJ]
 have e2:(Q1 hirr hDig).rs (QY.eA (QU hirr hDig) s)=QY.psi X (Fin P.H⊕ZO P.r) (P.us s):=by
  simp[QY.QJ]
 rw[e1,e2,Qdi,Qdi]
lemma QeM (s:P.U):
  #{f | (Sum.inr s:DA D⊕(QU hirr hDig).A)∈(QU hirr hDig).mem f}<=
   (if term s then 1 else 0)+ZF s:=by
 have h:=T4FLink.Build.JU.Qb4 (G:=P.Zj hirr (Q5 P) hDig) (Qbn P hirr) s
 have e:(if ∃u,(P.Zj hirr (Q5 P) hDig).name u=s then 1 else 0)=(if term s then 1 else 0):=by
  by_cases ht:term s
  ·rw[if_pos ht];exact if_pos ht
  ·rw[if_neg ht];exact if_neg ht
 rw[e] at h
 have e3: #{f | (Sum.inr s:DA D⊕(QU hirr hDig).A)∈(QU hirr hDig).mem f}=
   #(univ.filter λ f:(P.Zj hirr (Q5 P) hDig).build.Fm=>
    (Sum.inr s:DA D⊕(P.Zj hirr (Q5 P) hDig).S)∈(P.Zj hirr (Q5 P) hDig).build.mem f):=by
  congr 1
 have e4: #((P.Zj hirr (Q5 P) hDig).Dg.filter λ d=>d.1=s\/d.2=s)=ZF s:=by
  unfold ZF;congr 1
 rw[e3,<-e4]
 convert h using 3
 ext d;simp only[mem_filter]
theorem Qdn (hc:QT P)
  (hbal: ∀x,#{p:DA D | p.1.1=x}= #{p:DA D | p.1.2=x})
  (κ:X->ℕ) (hκ: ∀x,κ x<3):
  2* ∑r,QaZ κ (Q1 hirr hDig) r*
    #{f | (Sum.inr r:DA D⊕Fin (Q1 hirr hDig).nR)∈(Q1 hirr hDig).mem f}<=
   558*Fintype.card (DA D)+2976*(P.H*P.r):=by
 rw[QbS]
 have h1: ∑s:P.U,Zn κ (P.us s) (P.ut s)*
    #{f | (Sum.inr s:DA D⊕(QU hirr hDig).A)∈(QU hirr hDig).mem f}<=
   ∑s:P.U,Zn κ (P.us s) (P.ut s)*((if term s then 1 else 0)+ZF s):=
  sum_le_sum λ s _=>Nat.mul_le_mul_left _ (QeM hirr hDig s)
 have h2: ∑s:P.U,Zn κ (P.us s) (P.ut s)*((if term s then 1 else 0)+ZF s)=
   ∑p:P.V×P.V,Zn κ p.1 p.2* ∑s∈lk P.us P.ut p.1 p.2,((if term s then 1 else 0)+ZF s):=by
  rw[<-Finset.sum_fiberwise univ (λ s:P.U=>(P.us s,P.ut s))]
  refine sum_congr rfl λ p _=> ?_
  rw[mul_sum]
  have:(univ.filter λ s:P.U=>(P.us s,P.ut s)=p)=lk P.us P.ut p.1 p.2:=by
   ext s;simp only[lk,mem_filter,mem_univ,true_and];constructor
   ·rintro rfl;exact⟨rfl,rfl⟩
   ·rintro⟨h1,h2⟩;exact Prod.ext h1 h2
  rw[this]
  refine sum_congr rfl λ s hs=> ?_
  simp only[lk,mem_filter,mem_univ,true_and] at hs
  rw[hs.1,hs.2]
 have h3: ∑p:P.V×P.V,Zn κ p.1 p.2* ∑s∈lk P.us P.ut p.1 p.2,((if term s then 1 else 0)+ZF s)<=
   ∑p:P.V×P.V,Zn κ p.1 p.2*Q3 p.1 p.2:=
  sum_le_sum λ p _=>Nat.mul_le_mul_left _ (Qcn hc hbal p.1 p.2)
 have h4:2* ∑p:P.V×P.V,Zn κ p.1 p.2*Q3 p.1 p.2=
   ∑p:P.V×P.V,(Zn κ p.1 p.2+Zn κ p.2 p.1)*Q3 p.1 p.2:=by
  have hsw: ∑p:P.V×P.V,Zn κ p.1 p.2*Q3 p.1 p.2= ∑p:P.V×P.V,Zn κ p.2 p.1*Q3 p.1 p.2:=
   Fintype.sum_equiv (Equiv.prodComm P.V P.V) _ _ λ p=>by
    simp only[Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap];rw[Qfo hc hbal]
  rw[two_mul]
  nth_rewrite 2 [hsw]
  rw[<-sum_add_distrib]
  refine sum_congr rfl λ p _=>by ring
 have h5: ∑p:P.V×P.V,(Zn κ p.1 p.2+Zn κ p.2 p.1)*Q3 p.1 p.2<= ∑a,∑b,QbO P a b:=by
  rw[Fintype.sum_prod_type];exact sum_le_sum λ a _=>sum_le_sum λ b _=>QeR hc hbal κ hκ a b
 have h6:=QdE (P:=P)
 calc 2*_<=2* ∑p:P.V×P.V,Zn κ p.1 p.2*Q3 p.1 p.2:=by
       rw[<-h2] at h3;exact Nat.mul_le_mul_left _ (h1.trans h3)
  _<=_:=by rw[h4];exact h5.trans h6
end Weight
section Export
variable {X : Type} [Fintype X] {D : X -> X -> Prop}
lemma Qcr {P:FP X D} (hirr: ∀p:DA D,p.1.1≠p.1.2)
  (hDig: ∀d∈Q5 P,P.ut d.1=P.us d.2/\P.ut d.2=P.us d.1) (x:X):
  #(univ.filter λ a:DA D⊕(QU hirr hDig).A=>(QU hirr hDig).src a=Sum.inl x)+
   #(univ.filter λ a:DA D⊕(QU hirr hDig).A=>(QU hirr hDig).tgt a=Sum.inl x)<=
   5*(Wo (D:=D) x+QV (D:=D) x):=by
 rw[QcJ,QcZ]
 have e1: #{p:DA D | (Sum.inl p.1.1:P.V)=Sum.inl x}=QV (D:=D) x:=by
  unfold QV;congr 1;ext p;simp
 have e2: #{p:DA D | (Sum.inl p.1.2:P.V)=Sum.inl x}=Wo (D:=D) x:=by
  unfold Wo;congr 1;ext p;simp
 have:=Qdg (P:=P) x
 unfold ZZ at this
 omega
lemma Qcq {P:FP X D} (hirr: ∀p:DA D,p.1.1≠p.1.2)
  (hDig: ∀d∈Q5 P,P.ut d.1=P.us d.2/\P.ut d.2=P.us d.1) (hc:QT P)
  (hb: ∀z,#{p:DA D | P.g p.1.1=z}<=P.r/\ #{p:DA D | P.g p.1.2=z}<=P.r)
  (w:Fin P.H⊕ZO P.r):
  #(univ.filter λ a:DA D⊕(QU hirr hDig).A=>(QU hirr hDig).src a=Sum.inr w)+
   #(univ.filter λ a:DA D⊕(QU hirr hDig).A=>(QU hirr hDig).tgt a=Sum.inr w)<=Bf P.H P.r:=by
 rw[QcJ,QcZ]
 have e1: #{p:DA D | (Sum.inl p.1.1:P.V)=Sum.inr w}=0:=by simp
 have e2: #{p:DA D | (Sum.inl p.1.2:P.V)=Sum.inr w}=0:=by simp
 rw[e1,e2]
 have h:ZZ (P:=P) (Sum.inr w)<=Bf P.H P.r:=by
  unfold Bf;rcases w with z | i | j
  ·have:=QcE hc z (hb z);omega
  ·have:=QcL hc i;omega
  ·have:=QbF (P:=P) j;omega
 unfold ZZ at h
 omega
theorem QcA (hirr: ∀p:DA D,p.1.1≠p.1.2)
  (hbal': ∀x,QV (D:=D) x=Wo (D:=D) x)
  (H r wmax dmax:ℕ) (hH:1<=H) (hd: ∀x,Wo (D:=D) x+QV (D:=D) x<=dmax)
  (hw: ∀x,QV (D:=D) x<=wmax)
  (hr:Fintype.card (DA D)/H+wmax<=r) (κ:X->ℕ) (hκ: ∀x,κ x<3):
  ∃c:Qg X D,c.Qn 16 1 0 (max (5*dmax) (Bf H r):ℕ)/\
   (∀x,Qab c (Sum.inl x)<=5*dmax)/\(∀w,Qab c (Sum.inr w)<=Bf H r)/\
   c.nW=H+2*r/\2*c.nR<=8*Fintype.card (DA D)+108*(H*r)/\
   2* ∑q,QaZ κ c q* #{f | (Sum.inr q:DA D⊕Fin c.nR)∈c.mem f}<=
    558*Fintype.card (DA D)+2976*(H*r):=by
 have hbal: ∀x,#{p:DA D | p.1.1=x}= #{p:DA D | p.1.2=x}:=hbal'
 obtain⟨P,rfl,rfl,hc,hE,hexp,hb⟩:=T4FDeg.exists_setup H r wmax hH hw hbal hr
 obtain⟨hDig,hmult,hPM⟩:=Qbp (P:=P) hirr hc hbal
 refine⟨Q1 hirr hDig, ?_,λ x=>(Qez hirr hDig x).trans (by have:=hd x;omega),
  λ w=>Qd6 hirr hDig hc hb w,QgA hirr hDig, ?_,Qdn hirr hDig hc hbal κ hκ⟩
 · refine QdA P hirr hc hE hexp (Q5 P) hDig 16 (by norm_num) hmult hPM 1 0 _ ?_ ?_
   · intro y
     simp only[Nat.cast_one,Real.one_rpow,mul_one]
     rcases y with x | w
     · have h1:=Qcr hirr hDig x
       have h2:=hd x
       have:((5*(Wo (D:=D) x+QV (D:=D) x):ℕ):ℝ)<=((max (5*dmax) (Bf P.H P.r):ℕ):ℝ):=by
        exact_mod_cast(by omega:5*(Wo (D:=D) x+QV (D:=D) x)<=max (5*dmax) (Bf P.H P.r))
       refine le_trans ?_ this
       exact_mod_cast h1
     · have h1:=Qcq hirr hDig hc hb w
       have:((Bf P.H P.r:ℕ):ℝ)<=((max (5*dmax) (Bf P.H P.r):ℕ):ℝ):=by
        exact_mod_cast le_max_right _ _
       refine le_trans ?_ this
       exact_mod_cast h1
   · simp only[Nat.cast_one,Real.one_rpow,mul_one]
     have:Fintype.card (Fin P.H⊕ZO P.r)<=max (5*dmax) (Bf P.H P.r):=by
      simp only[Fintype.card_sum,Fintype.card_fin,Bf];omega
     exact_mod_cast this
 ·exact(QgL hirr hDig hc hb).trans (by rw[mul_assoc])
end Export
end
end Qa.Qd.T4FExp16
end
section
namespace Qa.Qd.T4FSet16
open Finset Qa.Qd.T8 Qa.Qd.T4FCount Qa.Qd.T4FExp
 Qa.Qd.T4FExp16 Qa.Qd.T4FSet
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {S : Qb V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
section Export
variable (hS : S.Sub E C') (hB : S.Zb E C') {g : ℝ} (hg : S.Dg E C' g) (ZN : 0 <= g)
include hS hB hg ZN
theorem Qcf (H r:ℕ) (hH:1<=H) (Nh:ℝ)
  (hN:(Fintype.card (DA (S.Qc E C')):ℝ)<=Nh)
  (hr:Fintype.card (DA (S.Qc E C'))/H+ ⌊g⌋₊<=r):
  ∃X:E4.ZB S E C',X.μ=16/\X.B=(Bf H r:ℝ)/\X.BX=5*(⌊2*g⌋₊:ℝ)/\
   X.nR=4*Nh+54*(H*r:ℝ)/\X.P=(280*Nh+1488*(H*r:ℝ))/3:=by
 have hbal: ∀x,QV (D:=S.Qc E C') x=Wo (D:=S.Qc E C') x:=λ x=>
  (W5 x).trans ((Qdd hS hB x).trans (Qfk x).symm)
 obtain⟨c,hG,hold,hnew,hnW,hnR,hW⟩:=QcA Qgh hbal H r ⌊g⌋₊ ⌊2*g⌋₊ hH
  (Qik hS hB hg ZN) (Qiy hS hB hg ZN) hr cls (λ x=>Zm x)
 refine⟨E4.ZB.mk c 16 1 0 _ hG (by norm_num) (Bf H r) (5*(⌊2*g⌋₊:ℝ))
   (4*Nh+54*(H*r:ℝ)) ((280*Nh+1488*(H*r:ℝ))/3) ?_ (by positivity) ?_ ?_ ?_ ?_,
  rfl,rfl,rfl,rfl,rfl⟩
 · intro x
   have h:=hold x
   unfold Qab at h
   have h': #(univ.filter λ a:DA (S.Qc E C')⊕Fin c.nR=>c.src a=Sum.inl x)+
     #(univ.filter λ a:DA (S.Qc E C')⊕Fin c.nR=>c.tgt a=Sum.inl x)<=5* ⌊2*g⌋₊:=by
    convert h using 3<;>(ext;simp only[mem_filter])
   exact_mod_cast h'
 · intro w
   have h:=hnew w
   unfold Qab at h
   have h': #(univ.filter λ a:DA (S.Qc E C')⊕Fin c.nR=>c.src a=Sum.inr w)+
     #(univ.filter λ a:DA (S.Qc E C')⊕Fin c.nR=>c.tgt a=Sum.inr w)<=Bf H r:=by
    convert h using 3<;>(ext;simp only[mem_filter])
   exact_mod_cast h'
 · rw[hnW]
   have:H+2*r<=Bf H r:=by unfold Bf;omega
   exact_mod_cast this
 · have h1:(2*c.nR:ℝ)<=8*Fintype.card (DA (S.Qc E C'))+108*(H*r:ℝ):=by
    exact_mod_cast hnR
   linarith
 · have e: ∑q,(E4.Qc9 c q:ℝ)*E4.wt S c q=
     ((∑q,QaZ cls c q* #{f | (Sum.inr q:DA (S.Qc E C')⊕Fin c.nR)∈c.mem f}:ℕ):ℝ):=by
    push_cast;rfl
   rw[e]
   have h1:(2*((∑q,QaZ cls c q* #{f | (Sum.inr q:DA (S.Qc E C')⊕Fin c.nR)∈c.mem f}:ℕ):ℝ))
      <=558*Fintype.card (DA (S.Qc E C'))+2976*(H*r:ℝ):=by
    have hW':2* ∑q,QaZ cls c q* #{f | (Sum.inr q:DA (S.Qc E C')⊕Fin c.nR)∈c.mem f}
       <=558*Fintype.card (DA (S.Qc E C'))+2976*(H*r):=by
     convert hW using 6
    exact_mod_cast hW'
   linarith
end Export
section Delta
def ePF16 (K g h0 u:ℝ):ℝ:=(280*K+1488*(K+(h0+u)*(g+u)))/3
theorem Qg1 (N:ℕ) (gD:ℕ->ℝ) (g K h0:ℝ) (hh0:0<h0) (hK:0<=K)
  (hg: ∀Δ:ℕ,2^N<=Δ->0<=gD Δ/\gD Δ<=g*Δ):
  Qi2 N gD K 16 (eBF K g h0 (1/2^N)) (eXF g) (eRF K g h0 (1/2^N)) (ePF16 K g h0 (1/2^N)):=by
 intro V _ S E C' hΔ hV hS hB hDg hKt
 set u:ℝ:=1/2^N with hu
 set D:ℝ:=(S.Δ:ℝ) with hDdef
 have hD:(2:ℝ)^N<=D:=by rw[hDdef];exact_mod_cast hΔ
 have h2N:(0:ℝ)<2^N:=by positivity
 have hD0:0<D:=lt_of_lt_of_le h2N hD
 have hu0:0<=u:=by positivity
 have huD:1<=u*D:=by
  rw[hu,div_mul_eq_mul_div,one_mul,le_div_iff₀ h2N,one_mul];exact hD
 obtain⟨ZN,J5⟩:=hg S.Δ hΔ
 set gv:=gD S.Δ with hgv
 have hgD':gv<=g*D:=J5
 set H:ℕ:= ⌈h0*D⌉₊ with hHdef
 have hH1:1<=H:=Nat.one_le_iff_ne_zero.mpr (by
  rw[hHdef];exact(Nat.ceil_pos.mpr (by positivity)).ne')
 have hHge:h0*D<=H:=Nat.le_ceil _
 have hHle:(H:ℝ)<=(h0+u)*D:=by
  have:=Nat.ceil_lt_add_one (show 0<=h0*D by positivity);rw[<-hHdef] at this;nlinarith
 have hHpos:(0:ℝ)<H:=by exact_mod_cast hH1
 set Nh:ℝ:=K*D^2 with hNh
 have hN:(Fintype.card (DA (S.Qc E C')):ℝ)<=Nh:=by
  have:=Qdt (S:=S) (E:=E) (C':=C')
  have h':(Fintype.card (DA (S.Qc E C')):ℝ)<=
    ((∑v,(#{w | E v w}+2* #{k | C' v k}):ℕ):ℝ):=by
   exact_mod_cast this
  exact h'.trans hKt
 set r:ℕ:= ⌈Nh/H⌉₊+ ⌊gv⌋₊ with hrdef
 have hNh0:0<=Nh:=by positivity
 have hr:Fintype.card (DA (S.Qc E C'))/H+ ⌊gv⌋₊<=r:=by
  rw[hrdef];refine Nat.add_le_add_right ?_ _
  have h1:((Fintype.card (DA (S.Qc E C'))/H:ℕ):ℝ)<=Nh/H:=
   Nat.cast_div_le.trans (div_le_div_of_nonneg_right hN hHpos.le)
  have h2:((Fintype.card (DA (S.Qc E C'))/H:ℕ):ℝ)<=((⌈Nh/H⌉₊:ℕ):ℝ):=
   h1.trans (Nat.le_ceil _)
  exact_mod_cast h2
 obtain⟨X,W7,hBx,ZA,hnR,hP⟩:=Qcf hS hB hDg ZN H r hH1 Nh hN hr
 set R:ℝ:=K/h0+g+u with hR
 have hNH:Nh/H<=K/h0*D:=by
  calc Nh/H<=Nh/(h0*D):=div_le_div_of_nonneg_left hNh0 (by positivity) hHge
   _=K/h0*D:=by rw[hNh];field_simp
 have hrle:(r:ℝ)<=Nh/H+1+gv:=by
  rw[hrdef];push_cast;have:=Nat.ceil_lt_add_one (show 0<=Nh/H by positivity)
  have:=Nat.floor_le ZN;linarith
 have hrR:(r:ℝ)<=R*D:=by
  rw[hR];nlinarith
 have hHr:(H:ℝ)*r<=Nh+(h0+u)*(g+u)*D^2:=by
  have h1:(H:ℝ)*r<=H*(Nh/H+1+gv):=mul_le_mul_of_nonneg_left hrle hHpos.le;have h2:(H:ℝ)*(Nh/H+1+gv)=Nh+H*(1+gv):=by field_simp;ring
  have h3:(H:ℝ)*(1+gv)<=(h0+u)*D*((g+u)*D):=
   mul_le_mul hHle (by nlinarith) (by positivity) (by positivity)
  nlinarith
 refine⟨X,W7, ?_, ?_, ?_, ?_⟩
 · rw[hBx]
   unfold Bf eBF
   push_cast
   have hm1:78*R<=max (78*R) (max (18*(h0+u)) (h0+u+2*R)):=le_max_left _ _
   have hm2:18*(h0+u)<=max (78*R) (max (18*(h0+u)) (h0+u+2*R)):=
    (le_max_left _ _).trans (le_max_right _ _)
   have hm3:h0+u+2*R<=max (78*R) (max (18*(h0+u)) (h0+u+2*R)):=
    (le_max_right _ _).trans (le_max_right _ _)
   set Mx:=max (78*R) (max (18*(h0+u)) (h0+u+2*R))
   refine max_le ?_ (max_le ?_ ?_)
   · calc(78:ℝ)*r<=78*(R*D):=by linarith
      _=(78*R)*D:=by ring
      _<=Mx*D:=mul_le_mul_of_nonneg_right hm1 hD0.le
   · calc(18:ℝ)*H<=18*((h0+u)*D):=by linarith
      _=(18*(h0+u))*D:=by ring
      _<=Mx*D:=mul_le_mul_of_nonneg_right hm2 hD0.le
   · calc(H:ℝ)+2*r<=(h0+u)*D+2*(R*D):=by linarith
      _=(h0+u+2*R)*D:=by ring
      _<=Mx*D:=mul_le_mul_of_nonneg_right hm3 hD0.le
 · rw[ZA];unfold eXF
   have:=Nat.floor_le (show 0<=2*gv by positivity)
   linarith
 · rw[hnR]
   have e:eRF K g h0 u*D^2=4*Nh+54*(Nh+(h0+u)*(g+u)*D^2):=by
    rw[hNh];unfold eRF;ring
   rw[e];linarith
 · rw[hP]
   have e:ePF16 K g h0 u*D^2=(280*Nh+1488*(Nh+(h0+u)*(g+u)*D^2))/3:=by
    rw[hNh];unfold ePF16;ring
   rw[e];linarith
theorem fExpA16 (N:ℕ) (gD:ℕ->ℝ) (g a h0:ℝ) (hh0:0<h0) (ha:0<=a)
  (hg: ∀Δ:ℕ,2^N<=Δ->0<=gD Δ/\gD Δ<=g*Δ):
  FExpA N gD a 16 (eBF (3/2*a) g h0 (1/2^N)) (eXF g) (eRF (3/2*a) g h0 (1/2^N))
   (ePF16 (3/2*a) g h0 (1/2^N)):=by
 intro V _ S E C' hΔ hV hS hB hDg hA
 refine Qg1 N gD g (3/2*a) h0 hh0 (by positivity) hg V S E C' hΔ hV hS hB hDg ?_
 rw[QdB hB]
 nlinarith
end Delta
end
end Qa.Qd.T4FSet16
end
namespace JF
open Qa.Qd Qa.Qd.Cut
open Qa.Qd.Zx (QeJ Qh tG Qcb)
lemma Qce {α:Type} [Fintype α] (p:α->Prop) [DecidablePred p]:
  {x | p x}.ncard=(Finset.univ.filter p).card:=by
 rw[<-Set.ncard_coe_finset];congr 1;ext x;simp
set_option maxHeartbeats 1000000 in
theorem JR {L n:ℕ} {δ τ γ s a h0 Bm tm cv cc hs ℓ ms:ℝ}
  (hBox:QeJ 16 L n δ τ γ s (1/2^32) (10*(1/2^32)) Bm tm cv cc hs ℓ ms)
  (hδ:0<=δ) (hγ:0<=γ) (hs:0<=s) (ha:0<=a) (hh0:0<h0)
  (hBm:T4FSet.eBF (3/2*a) (1/2^32) h0 (1/2^97)<=Bm)
  (ht:tG L (1/2^32) (T4FSet.eRF (3/2*a) (1/2^32) h0 (1/2^97))
   (T4FSet16.ePF16 (3/2*a) (1/2^32) h0 (1/2^97))<=tm)
  (V:Type) [Fintype V] [DecidableEq V] (H:SimpleGraph V) [DecidableRel H.Adj] (D:ℕ)
  (P:V->Finset (Fin D)) (b:Bool) (t:V->Bool):
  let C:=Finset.univ.filter λ p:V×Bool=>b->p.2=t p.1
  let x:ℝ:=D
  let B:=λ (E:V->V->Prop) (K:V->Fin D->Prop)=>(∀v,{w | E v w}.ncard={c | K v c}.ncard)/\
   ∀c,if b then{v | t v/\K v c}.ncard={v | t v=false/\K v c}.ncard else Even {v | K v c}.ncard
  2^97<=D->Fintype.card V<3*x->(b-> ∀u v,H.Adj u v->t u≠t v)->
  (∀X⊆C,x/4<=X.card->x/4<=(C\X).card->
   τ*x^2<=((X×ˢ (C\X)).filter λ r=>H.Adj r.1.1 r.2.1/\r.1.2≠r.2.2).card)->
  C.card<=s*x->(∀v,(P v).card=H.degree v/\x<=(P v).card+δ*x)->
  (∀c,if b then{v | t v/\c∈P v}.ncard={v | t v=false/\c∈P v}.ncard/\
    ∀s,({v | t v=s/\c∉P v}.ncard:ℝ)<=γ*x
   else Even {v | c∈P v}.ncard/\({v | c∉P v}.ncard:ℝ)<=γ*x)->
  ∀(E:V->V->Prop) (K:V->Fin D->Prop),(∀u v,E u v->E v u/\H.Adj u v)->
   (∀v c,K v c->c∈P v)->
   (∀v,({w | E v w}.ncard+{c | K v c}.ncard:ℝ)<=x/2^32)->
   (∀c,({v | K v c}.ncard:ℝ)<=x/2^32)->B E K->
   ({p:V×V | E p.1 p.2}.ncard+{p:V×Fin D | K p.1 p.2}.ncard:ℝ)<=a*x^2->
   ∃(R:V->V->Prop) (L:V->Fin D->Prop),(∀u v,R u v->R v u/\H.Adj u v/\ ¬E u v)/\
    (∀v c,L v c->c∈P v/\ ¬K v c)/\B R L/\
    (∀v,({w | R v w}.ncard+{c | L v c}.ncard:ℝ)<=cv*x)/\
    (∀c,({v | L v c}.ncard:ℝ)<=cc*x)/\({p:V×V | R p.1 p.2}.ncard:ℝ)<=tm*x^2/\
    ∀(J:V->V->Prop) (M:V->Fin D->Prop),(∀u v,J u v->J v u/\E u v)->
     (∀v c,M v c->K v c)->B J M->
     ∃f:V->V->Fin D,(∀u v,R u v\/J u v->f u v=f v u)/\
      (∀u v w,R u v\/J u v->R u w\/J u w->f u v=f u w->v=w)/\
      ∀v c,L v c\/M v c↔ ∃w,(R v w\/J v w)/\f v w=c:=by
 intro C x B hD hV hb hcut hC hP hcol E K hE hK hdg hcd hEK hArc
 classical
 have J5: ∀Δ:ℕ,2^97<=Δ->0<=(Δ:ℝ)/2^32/\(Δ:ℝ)/2^32<=1/2^32*Δ:=
  λ Δ _=>⟨by positivity,by rw[div_eq_mul_inv,mul_comm];simp⟩
 have hF:=T4FSet16.fExpA16 97 (λ Δ=>(Δ:ℝ)/2^32) (1/2^32) a h0 hh0 ha J5
 have hR0:0<=T4FSet.eRF (3/2*a) (1/2^32) h0 (1/2^97):=by unfold T4FSet.eRF;positivity
 have hP0:0<=T4FSet16.ePF16 (3/2*a) (1/2^32) h0 (1/2^97):=by
  unfold T4FSet16.ePF16;positivity
 have hB0:0<=T4FSet.eBF (3/2*a) (1/2^32) h0 (1/2^97):=by
  unfold T4FSet.eBF;exact le_trans (by positivity) (le_max_left _ _)
 have hA:=Qcb (N:=97) (by norm_num) hBox hδ le_rfl le_rfl hγ le_rfl hs le_rfl (by positivity) le_rfl
  (by unfold T4FSet.eXF;positivity) (by unfold T4FSet.eXF;exact le_rfl) hB0 hBm hR0 hP0 ht J5
  (nA:=λ Δ=>a*(Δ:ℝ)^2) (λ Δ _=>le_rfl) hF
 have hCW:CovW b t=C:=by ext p;simp[CovW,C]
 obtain⟨R,L',h1,h2,h3,h4,h5,h6,h7⟩:=hA V H D P b t hD hV hb
  (λ X hX k1 k2=>by
   have:=hcut X (by rw[<-hCW];exact hX) k1 (by convert k2 using 3;ext p;simp[CovW,C])
   unfold eC CovAdj
   convert this using 3
   ext p;simp[CovW,C])
  (by rw[hCW];exact hC)
  (⟨λ v=>by
    show {w | H.Adj v w}.ncard={c | c∈P v}.ncard;have e1:{c | c∈P v}.ncard=(P v).card:=Set.ncard_coe_finset (P v)
    have e2:{w | H.Adj v w}.ncard=H.degree v:=by
      rw[<-SimpleGraph.card_neighborSet_eq_degree,Set.ncard_eq_toFinset_card',Set.toFinset_card];rfl
    rw[e1,e2,(hP v).1],λ c=>by
    have:=hcol c
    cases b
    ·exact this.1
    ·exact this.1⟩)
  hP
  (λ c=>by
   have:=hcol c
   cases b
   ·exact⟨by simpa using this.2,by simpa using this.2⟩
   ·exact⟨by simpa using this.2 true,by simpa using this.2 false⟩)
  E K hE hK (by unfold Q8.QF.Dg;exact⟨hdg,hcd⟩) hEK
  (by
   unfold arcs;rw[<-Qce (λ p:V×V=>E p.1 p.2),<-Qce (λ p:V×Fin D=>K p.1 p.2)];exact hArc)
 exact⟨R,L',h1,h2,h3,h4,h5,h6,h7⟩
end JF
set_option maxHeartbeats 4000000 in
theorem OMA.solution:OMA.R_wp_overfull_conjecture_R3_H1_R1_H2_R1_H2_R1.H1:=by
 intro i;fin_cases i
 · refine JF.JR (L:=11) (n:=2) (h0:=34/10^6) (Bm:=62/10^5)
    (hs:=3/10^4) (ℓ:=3/10^4) (ms:=301/100) ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by unfold Qa.Qd.T4FSet.eBF;norm_num)
    (by unfold Qa.Qd.Zx.tG Qa.Qd.T4FSet.eRF
         Qa.Qd.T4FSet16.ePF16;norm_num)
   refine⟨by norm_num,by decide,by norm_num,by norm_num,by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩<;>
   (try simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Fin.isValue])<;>
   norm_num[Qa.Qd.Zx.Qh]
 · refine JF.JR (L:=11) (n:=2) (h0:=39/10^6) (Bm:=71/10^5)
    (hs:=4/1000) (ℓ:=0.1156) (ms:=213/100) ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by unfold Qa.Qd.T4FSet.eBF;norm_num)
    (by unfold Qa.Qd.Zx.tG Qa.Qd.T4FSet.eRF
         Qa.Qd.T4FSet16.ePF16;norm_num)
   refine⟨by norm_num,by decide,by norm_num,by norm_num,by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩<;>
   (try simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Fin.isValue])<;>
   norm_num[Qa.Qd.Zx.Qh]
 · refine JF.JR (L:=11) (n:=2) (h0:=39/10^6) (Bm:=71/10^5)
    (hs:=4/1000) (ℓ:=0.1162) (ms:=213/100) ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by unfold Qa.Qd.T4FSet.eBF;norm_num)
    (by unfold Qa.Qd.Zx.tG Qa.Qd.T4FSet.eRF
         Qa.Qd.T4FSet16.ePF16;norm_num)
   refine⟨by norm_num,by decide,by norm_num,by norm_num,by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩<;>
   (try simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Fin.isValue])<;>
   norm_num[Qa.Qd.Zx.Qh]
 · refine JF.JR (L:=7) (n:=1) (h0:=42/10^6) (Bm:=76/10^5)
    (hs:=45/1000) (ℓ:=0.1506) (ms:=118/100) ?_ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by unfold Qa.Qd.T4FSet.eBF;norm_num)
    (by unfold Qa.Qd.Zx.tG Qa.Qd.T4FSet.eRF
         Qa.Qd.T4FSet16.ePF16;norm_num)
   refine⟨by norm_num,by decide,by norm_num,by norm_num,by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩<;>
   (try simp only[Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Fin.isValue])<;>
   norm_num[Qa.Qd.Zx.Qh]
