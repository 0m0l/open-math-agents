import OMAStatements.S_erdos_1212
import Mathlib
section
namespace OMA.dj
open OMA.S_erdos_1212
def H1:Prop:= ∃v:ℕ×ℕ,(Nat.gcd v.1 v.2=1/\1< min v.1 v.2/\(¬v.1.Prime\/ ¬v.2.Prime))/\Set.Infinite {w:ℕ×ℕ | Relation.ReflTransGen
   (fun a b:ℕ×ℕ=>
    (Nat.gcd a.1 a.2=1/\1< min a.1 a.2/\(¬a.1.Prime\/ ¬a.2.Prime))/\(Nat.gcd b.1 b.2=1/\1< min b.1 b.2/\(¬b.1.Prime\/ ¬b.2.Prime))/\LatticeAdj a b) v w}
def H2:Prop:= ∀(G:ℕ×ℕ->Prop) (v:ℕ×ℕ),G v->Set.Infinite {w:ℕ×ℕ | Relation.ReflTransGen
   (fun a b:ℕ×ℕ=>G a/\G b/\LatticeAdj a b) v w}->
  ∃P:ℕ->ℕ×ℕ,Function.Injective P/\(∀n,G (P n))/\ ∀n,LatticeAdj (P n) (P (n+1))
theorem main:H1->H2->type_of% @OMA.S_erdos_1212.main:=by
 rintro ⟨v,hv,e3⟩ h2
 obtain ⟨P,hP,hG,hA⟩:=h2
  (fun a=>Nat.gcd a.1 a.2=1/\1< min a.1 a.2/\(¬a.1.Prime\/ ¬a.2.Prime)) v hv e3
 exact ⟨P,hP,fun n=>(hG n).1,hA,fun n=>(hG n).2⟩
end OMA.dj
end
section
section
namespace OMA.bs
def H1:Prop:= ∀ᶠ j:ℕ in Filter.atTop, ∀α:ℝ,(∀x y:ℕ,(2:ℝ)^j/2≤(x:ℝ)->(x:ℝ)≤4*(2:ℝ)^j->(2:ℝ)^j/2≤(y:ℝ)->(y:ℝ)≤4*(2:ℝ)^j->
   |(x:ℝ)/(y:ℝ)-α| ≤
    Real.exp (-Real.log ((2:ℝ)^j)/(20000*Real.log (Real.log ((2:ℝ)^j))))->
   ∀F:MvPolynomial (Fin 2) ℤ,F≠0->F.totalDegree≤⌈4*(1000*Real.log (Real.log ((2:ℝ)^j)))⌉₊ ->(F.support.sup fun e=>(MvPolynomial.coeff e F).natAbs)≤
     ⌈Real.exp (Real.log (Real.log ((2:ℝ)^j))^6)⌉₊ ->MvPolynomial.eval ![(x:ℤ),(y:ℤ)] F≠0)->
  ∀l r b t:ℕ,l≤r->(∀x y:ℕ,l≤x->x≤r->b≤y->y≤t->(2:ℝ)^j/2≤(x:ℝ)/\(x:ℝ)≤4*(2:ℝ)^j/\(2:ℝ)^j/2≤(y:ℝ)/\(y:ℝ)≤4*(2:ℝ)^j/\
    |(x:ℝ)/(y:ℝ)-α| ≤
     Real.exp (-Real.log ((2:ℝ)^j)/(20000*Real.log (Real.log ((2:ℝ)^j)))))->b<t->((2:ℝ)^j)^(9/10:ℝ)≤((t-b+1:ℕ):ℝ)->
   ∃(u v:ℕ×ℕ) (w:(SimpleGraph.fromRel fun p q:ℕ×ℕ=>
     (p.1=q.1/\(p.2+1=q.2\/q.2+1=p.2))\/(p.2=q.2/\(p.1+1=q.1\/q.1+1=p.1))).Walk u v),
    u.1=l/\v.1=r/\ ∀p∈w.support,(l≤p.1/\p.1≤r/\b≤p.2/\p.2≤t)/\(Nat.gcd p.1 p.2=1/\1< min p.1 p.2/\(¬p.1.Prime\/ ¬p.2.Prime))
def H2:Prop:= ∀ᶠ j:ℕ in Filter.atTop, ∀α:ℝ,(∀x y:ℕ,(2:ℝ)^j/2≤(x:ℝ)->(x:ℝ)≤4*(2:ℝ)^j->(2:ℝ)^j/2≤(y:ℝ)->(y:ℝ)≤4*(2:ℝ)^j->
   |(x:ℝ)/(y:ℝ)-α| ≤
    Real.exp (-Real.log ((2:ℝ)^j)/(20000*Real.log (Real.log ((2:ℝ)^j))))->
   ∀F:MvPolynomial (Fin 2) ℤ,F≠0->F.totalDegree≤⌈4*(1000*Real.log (Real.log ((2:ℝ)^j)))⌉₊ ->(F.support.sup fun e=>(MvPolynomial.coeff e F).natAbs)≤
     ⌈Real.exp (Real.log (Real.log ((2:ℝ)^j))^6)⌉₊ ->MvPolynomial.eval ![(x:ℤ),(y:ℤ)] F≠0)->
  ∀l r b t:ℕ,b≤t->(∀x y:ℕ,l≤x->x≤r->b≤y->y≤t->(2:ℝ)^j/2≤(x:ℝ)/\(x:ℝ)≤4*(2:ℝ)^j/\(2:ℝ)^j/2≤(y:ℝ)/\(y:ℝ)≤4*(2:ℝ)^j/\
    |(x:ℝ)/(y:ℝ)-α| ≤
     Real.exp (-Real.log ((2:ℝ)^j)/(20000*Real.log (Real.log ((2:ℝ)^j)))))->l<r->((2:ℝ)^j)^(9/10:ℝ)≤((r-l+1:ℕ):ℝ)->
   ∃(u v:ℕ×ℕ) (w:(SimpleGraph.fromRel fun p q:ℕ×ℕ=>
     (p.1=q.1/\(p.2+1=q.2\/q.2+1=p.2))\/(p.2=q.2/\(p.1+1=q.1\/q.1+1=p.1))).Walk u v),
    u.2=b/\v.2=t/\ ∀p∈w.support,(l≤p.1/\p.1≤r/\b≤p.2/\p.2≤t)/\(Nat.gcd p.1 p.2=1/\1< min p.1 p.2/\(¬p.1.Prime\/ ¬p.2.Prime))
def H3:Prop:= ∀α∈Set.Ioo (4/3:ℝ) (5/3),(∀ᶠ j:ℕ in Filter.atTop, ∀l r b t:ℕ,l≤r->b≤t->(∀x y:ℕ,l≤x->x≤r->b≤y->y≤t->(2:ℝ)^j/2≤(x:ℝ)/\(x:ℝ)≤4*(2:ℝ)^j/\(2:ℝ)^j/2≤(y:ℝ)/\(y:ℝ)≤4*(2:ℝ)^j/\
    |(x:ℝ)/(y:ℝ)-α| ≤
     Real.exp (-Real.log ((2:ℝ)^j)/(20000*Real.log (Real.log ((2:ℝ)^j)))))->
   (b<t->((2:ℝ)^j)^(9/10:ℝ)≤((t-b+1:ℕ):ℝ)-> ∃(u v:ℕ×ℕ) (w:(SimpleGraph.fromRel fun p q:ℕ×ℕ=>
      (p.1=q.1/\(p.2+1=q.2\/q.2+1=p.2))\/(p.2=q.2/\(p.1+1=q.1\/q.1+1=p.1))).Walk u v),
     u.1=l/\v.1=r/\ ∀p∈w.support,(l≤p.1/\p.1≤r/\b≤p.2/\p.2≤t)/\(Nat.gcd p.1 p.2=1/\1< min p.1 p.2/\(¬p.1.Prime\/ ¬p.2.Prime)))/\
   (l<r->((2:ℝ)^j)^(9/10:ℝ)≤((r-l+1:ℕ):ℝ)-> ∃(u v:ℕ×ℕ) (w:(SimpleGraph.fromRel fun p q:ℕ×ℕ=>
      (p.1=q.1/\(p.2+1=q.2\/q.2+1=p.2))\/(p.2=q.2/\(p.1+1=q.1\/q.1+1=p.1))).Walk u v),
     u.2=b/\v.2=t/\ ∀p∈w.support,(l≤p.1/\p.1≤r/\b≤p.2/\p.2≤t)/\(Nat.gcd p.1 p.2=1/\1< min p.1 p.2/\(¬p.1.Prime\/ ¬p.2.Prime))))->
  ∃v:ℕ×ℕ,(Nat.gcd v.1 v.2=1/\1< min v.1 v.2/\(¬v.1.Prime\/ ¬v.2.Prime))/\Set.Infinite {w:ℕ×ℕ | Relation.ReflTransGen
    (fun a b:ℕ×ℕ=>
     (Nat.gcd a.1 a.2=1/\1< min a.1 a.2/\(¬a.1.Prime\/ ¬a.2.Prime))/\(Nat.gcd b.1 b.2=1/\1< min b.1 b.2/\(¬b.1.Prime\/ ¬b.2.Prime))/\
     ((a.1=b.1/\(a.2+1=b.2\/b.2+1=a.2))\/(a.2=b.2/\(a.1+1=b.1\/b.1+1=a.1)))) v w}
def H4:Prop:= ∀ᵐ α:ℝ ∂(MeasureTheory.volume.restrict (Set.Ioo (4/3:ℝ) (5/3))), ∀ᶠ j:ℕ in Filter.atTop, ∀x y:ℕ,(2:ℝ)^j/2≤(x:ℝ)->(x:ℝ)≤4*(2:ℝ)^j->(2:ℝ)^j/2≤(y:ℝ)->(y:ℝ)≤4*(2:ℝ)^j->
   |(x:ℝ)/(y:ℝ)-α| ≤
    Real.exp (-Real.log ((2:ℝ)^j)/(20000*Real.log (Real.log ((2:ℝ)^j))))->
   ∀F:MvPolynomial (Fin 2) ℤ,F≠0->F.totalDegree≤⌈4*(1000*Real.log (Real.log ((2:ℝ)^j)))⌉₊ ->(F.support.sup fun e=>(MvPolynomial.coeff e F).natAbs)≤
     ⌈Real.exp (Real.log (Real.log ((2:ℝ)^j))^6)⌉₊ ->MvPolynomial.eval ![(x:ℤ),(y:ℤ)] F≠0
end OMA.bs
namespace OMA.bs
theorem main:H1->H2->H3->H4->OMA.dj.H1:=by
 intro h1 h2 h3 h4
 have h5:MeasureTheory.volume.restrict (Set.Ioo (4/3:ℝ) (5/3))≠0:=by
  intro h
  have h0:=MeasureTheory.Measure.restrict_eq_zero.mp h
  rw [Real.volume_Ioo] at h0
  norm_num at h0
 haveI:(MeasureTheory.ae
   (MeasureTheory.volume.restrict (Set.Ioo (4/3:ℝ) (5/3)))).NeBot:=MeasureTheory.ae_neBot.mpr h5
 obtain ⟨α,g2,f1⟩:=((MeasureTheory.ae_restrict_mem measurableSet_Ioo).and h4).exists
 refine h3 α g2 ?_
 filter_upwards [h1,h2,f1] with j ea eb e4
 intro l r b t g1 f2 hC
 exact ⟨fun e3 hs=>ea α e4 l r b t g1 hC e3 hs,
  fun e3 hs=>eb α e4 l r b t f2 hC e3 hs⟩
end OMA.bs
end
section
section Target
namespace o
structure LatticePoint where
 x:Nat
 y:Nat
deriving DecidableEq,Repr
def Composite (n:Nat):Prop:= ∃a b:Nat,1<a/\1<b/\n=a*b
def bu (p:LatticePoint):Prop:=Nat.gcd p.x p.y=1
def a1 (p:LatticePoint):Prop:=1<p.x/\1<p.y/\bu p/\(Composite p.x\/Composite p.y)
def a8 (p q:LatticePoint):Prop:=(q.x=p.x+1/\q.y=p.y)\/(p.x=q.x+1/\q.y=p.y)\/(q.y=p.y+1/\q.x=p.x)\/(p.y=q.y+1/\q.x=p.x)
def co (P:Nat->LatticePoint):Prop:= ∀B:Nat, ∃t:Nat,B≤(P t).x\/B≤(P t).y
def di (P:Nat->LatticePoint):Prop:=(∀t:Nat,a1 (P t))/\(∀t:Nat,a8 (P t) (P (t+1)))/\co P
def Erdos1212FullClose:Prop:= ∃P:Nat->LatticePoint,di P
end o
end Target
section AlgebraicCorridorSupport
namespace o
noncomputable section
theorem eE {v y:Nat}
  (hv:1<v) (hy:1<y) (hcomp:Composite v)
  (e3:Nat.Coprime v y):
  a1 {x:=v,y:=y}:=by
 exact ⟨hv,hy,e3,Or.inl hcomp⟩
theorem es
  {Q:Finset Nat} {v y:Nat}
  (e3: ∀q∈Q, ¬q∣v)
  (e4: ∀p,p.Prime->p∣y->p∈Q):
  Nat.Coprime v y:=by
 rw [<-not_not (a:=v.Coprime y),Nat.Prime.not_coprime_iff_dvd]
 push Not
 intro p hp ea eb
 exact e3 p (e4 p hp eb) ea
theorem ec
  {Q:Finset Nat} {v lower B y:Nat}
  (hv:1<v) (hcomp:Composite v)
  (e3: ∀q∈Q, ¬q∣v)
  (ea:1<lower)
  (eb:lower≤y/\y<lower+B)
  (e4: ∀p,p.Prime->p∣y->p∈Q):
  a1 {x:=v,y:=y}:=by
 apply eE hv (by omega) hcomp
 exact es e3 e4
theorem iB
  {Q:Finset Nat} {v lower B length:Nat}
  (hv:1<v) (hcomp:Composite v)
  (ea: ∀q∈Q, ¬q∣v)
  (eb:1<lower)
  (f1: ∀y,lower≤y->y<lower+B-> ∀p,p.Prime->p∣y->p∈Q)
  (e4:length<B):
  ∀i,i≤length->a1 {x:=v,y:=lower+i}:=by
 intro i hi
 have e3:i<B:=lt_of_le_of_lt hi e4
 apply ec hv hcomp ea eb
 ·have e3:i<B:=lt_of_le_of_lt hi e4
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left e3 _⟩
 ·exact f1 (lower+i) (Nat.le_add_right _ _) (Nat.add_lt_add_left e3 _)
end
end o
end AlgebraicCorridorSupport
section PathExtraction
namespace o
theorem LatticePoint.ext {p q:LatticePoint}
  (hx:p.x=q.x) (hy:p.y=q.y):p=q:=by
 cases p
 cases q
 simp_all
theorem LatticePoint.ext_iff {p q:LatticePoint}:p=q↔p.x=q.x/\p.y=q.y:=⟨fun h=>h▸⟨rfl,rfl⟩,fun h=>LatticePoint.ext h.1 h.2⟩
theorem e0
  {Prefix:Nat->Type*}
  [Finite (Prefix 0)] [forall n,Nonempty (Prefix n)]
  (project:{i j:Nat}->i<=j->Prefix j->Prefix i)
  (hv:forall {i} (e3:Prefix i),project (Nat.le_refl i) e3=e3)
  (hu:forall {i j k} (hij:i<=j) (ea:j<=k)
   (e3:Prefix k),project hij (project ea e3)=project (hij.trans ea) e3)
  (ho:forall i (e3:Prefix i),Set.Finite {g1:Prefix (i+1) |
    project (Nat.le_add_right i 1) g1=e3})
  (point:forall n,Prefix n->Nat->LatticePoint)
  (ht:forall {i j} (hij:i<=j) (e3:Prefix j)
   (t:Nat),t<=i->point i (project hij e3) t=point j e3 t)
  (safe:forall n (e3:Prefix n) (t:Nat),t<=n->a1 (point n e3 t))
  (hE:forall n (e3:Prefix n) (t:Nat),t<n->a8 (point n e3 t) (point n e3 (t+1)))
  (simple:forall n (e3:Prefix n) (s t:Nat),s<=n->t<=n->s≠t->point n e3 s≠point n e3 t):
  Erdos1212FullClose:=by
 let projection:{i j:Nat}->i<=j->Prefix j->Prefix i:=
  fun hij e3=>project hij e3
 have hl:forall {i} (e3:Prefix i),
   projection (by rfl) e3=e3:=by
  intro i e3
  simpa [projection] using hv e3
 have hh:forall {i j k} (hij:i<=j) (ea:j<=k)
   (e3:Prefix k),
   projection hij (projection ea e3)=projection (hij.trans ea) e3:=by
  intro i j k hij ea e3
  simpa [projection] using hu hij ea e3
 have h7:forall i (e3:Prefix i),
   Set.Finite {g1:Prefix (i+1) |
    projection (Nat.le_add_right i 1) g1=e3}:=by
  intro i e3
  simpa [projection] using ho i e3
 have hB:exists e4:(i:Nat)->Prefix i,
   forall {i j} (hij:i<=j),projection hij (e4 j)=e4 i:=by
  apply exists_seq_forall_proj_of_forall_finite projection
  ·intro i e3
   exact hl e3
  ·intro i j k hij ea e3
   exact hh hij ea e3
  ·intro i e3
   exact h7 i e3
 obtain ⟨e4,hF⟩:=hB
 let path:Nat->LatticePoint:=fun t=>point t (e4 t) t
 have eb (i j:Nat) (hij:i<=j):
   path i=point j (e4 j) i:=by
  have h3:=ht hij (e4 j) i (Nat.le_refl i)
  have hA:project hij (e4 j)=e4 i:=by
   simpa [projection] using hF hij
  rw [hA] at h3
  simpa [path] using h3
 have hC:forall t,a1 (path t):=by
  intro t
  exact safe t (e4 t) t (Nat.le_refl t)
 have hr:forall t,a8 (path t) (path (t+1)):=by
  intro t
  have hJ:=hE (t+1) (e4 (t+1)) t (by omega)
  rw [eb t (t+1) (by omega)]
  simpa [path] using hJ
 have hn:Function.Injective path:=by
  intro i j hij
  by_contra g2
  rcases Nat.lt_or_gt_of_ne g2 with h5 | h4
  ·have f1:=simple j (e4 j) i j
    (Nat.le_of_lt h5) (Nat.le_refl j) g2
   exact f1<|by
    rw [<-eb i j (Nat.le_of_lt h5)]
    simpa [path] using hij
  ·have hK:j≠i:=fun h=>g2 h.symm
   have f1:=simple i (e4 i) j i
    (Nat.le_of_lt h4) (Nat.le_refl i) hK
   exact f1<|by
    rw [<-eb j i (Nat.le_of_lt h4)]
    simpa [path] using hij.symm
 have hz:co path:=by
  intro bound
  by_contra f2
  push Not at f2
  let h0:Fin (bound*bound+1)->Fin bound×Fin bound:=
   fun t=>
    (⟨(path t.val).x,(f2 t.val).1⟩,⟨(path t.val).y,(f2 t.val).2⟩)
  have h6:Function.Injective h0:=by
   intro left right heq
   apply Fin.ext
   apply hn
   exact LatticePoint.ext
    (congr_arg (fun value=>value.1.val) heq)
    (congr_arg (fun value=>value.2.val) heq)
  have hH:=Fintype.card_le_of_injective h0 h6
  simp only [Fintype.card_fin,Fintype.card_prod] at hH
  omega
 exact ⟨path,hC,hr,hz⟩
end o
end PathExtraction
section E1212Star
namespace o
def aq (left right:LatticePoint):Prop:=left≠right/\left.x≤right.x+1/\right.x≤left.x+1/\left.y≤right.y+1/\right.y≤left.y+1
theorem cn {left right:LatticePoint}:aq left right->aq right left:=by
 rintro ⟨e3,e4,ea,eb,f1⟩
 exact ⟨e3.symm,ea,e4,f1,eb⟩
theorem f5 (point:LatticePoint): ¬aq point point:=by
 intro h
 exact h.1 rfl
abbrev ab:SimpleGraph LatticePoint where
 Adj:=aq
 symm:=⟨fun _ _ h↦cn h⟩
 loopless:=⟨f5⟩
@[simp] theorem l0 {p q:LatticePoint}:ab.Adj p q↔aq p q:=Iff.rfl
theorem d8 {left right:LatticePoint}
  (e3:aq left right):right.x≤left.x+1:=e3.2.2.1
theorem bC {left right:LatticePoint}
  (e3:aq left right):right.y≤left.y+1:=e3.2.2.2.2
theorem et
  {start finish:LatticePoint}
  (walk:ab.Walk start finish)
  {width:Nat}
  (h5:start.x<width)
  (g1:width≤finish.x):
  ∃index≤walk.length,(walk.getVert index).x=width:=by
 have e3: ∃index,index≤walk.length/\width≤(walk.getVert index).x:=
  ⟨walk.length,Nat.le_refl _,by simpa using g1⟩
 let first:=Nat.find e3
 have e4:=Nat.find_spec e3
 have eb:0<first:=by
  by_contra hnot
  have hzero:first=0:=by omega
  have hle:width≤ start.x:=by
   simpa [first,hzero] using e4.2
  omega
 have h3: ¬width≤(walk.getVert (first-1)).x:=by
  intro f2
  exact (Nat.find_min e3 (by simpa [first] using eb))
   ⟨by omega,f2⟩
 have f1:
   aq (walk.getVert (first-1)) (walk.getVert first):=by
  have g2:first-1<walk.length:=by omega
  have ea:=walk.adj_getVert_succ g2
  have h0:first-1+1=first:=by omega
  rw [h0] at ea
  exact ea
 refine ⟨first,e4.1, ?_⟩
 have h4:width≤(walk.getVert first).x:=by
  simpa [first] using e4.2
 have ea:=d8 f1
 omega
theorem eu
  {start finish:LatticePoint}
  (walk:ab.Walk start finish)
  {width:Nat}
  (h5:width<start.x)
  (g1:finish.x≤width):
  ∃index≤walk.length,(walk.getVert index).x=width:=by
 have e3: ∃index,index≤walk.length/\(walk.getVert index).x≤width:=
  ⟨walk.length,Nat.le_refl _,by simpa using g1⟩
 let first:=Nat.find e3
 have e4:=Nat.find_spec e3
 have eb:0<first:=by
  by_contra hnot
  have hzero:first=0:=by omega
  have hle:start.x≤width:=by
   simpa [first,hzero] using e4.2
  omega
 have h3: ¬(walk.getVert (first-1)).x≤width:=by
  intro f2
  exact (Nat.find_min e3 (by simpa [first] using eb))
   ⟨by omega,f2⟩
 have f1:
   aq (walk.getVert (first-1)) (walk.getVert first):=by
  have g2:first-1<walk.length:=by omega
  have ea:=walk.adj_getVert_succ g2
  have h0:first-1+1=first:=by omega
  rw [h0] at ea
  exact ea
 refine ⟨first,e4.1, ?_⟩
 have h4:(walk.getVert first).x≤width:=by
  simpa [first] using e4.2
 have ea:=d8 (cn f1)
 omega
theorem cW
  {start finish:LatticePoint}
  (walk:ab.Walk start finish)
  {height:Nat}
  (h5:start.y<height)
  (g1:height≤finish.y):
  ∃index≤walk.length,(walk.getVert index).y=height:=by
 have e3: ∃index,index≤walk.length/\height≤(walk.getVert index).y:=
  ⟨walk.length,Nat.le_refl _,by simpa using g1⟩
 let first:=Nat.find e3
 have e4:=Nat.find_spec e3
 have eb:0<first:=by
  by_contra hnot
  have hzero:first=0:=by omega
  have hle:height≤ start.y:=by
   simpa [first,hzero] using e4.2
  omega
 have h3: ¬height≤(walk.getVert (first-1)).y:=by
  intro f2
  exact (Nat.find_min e3 (by simpa [first] using eb))
   ⟨by omega,f2⟩
 have f1:
   aq (walk.getVert (first-1)) (walk.getVert first):=by
  have g2:first-1<walk.length:=by omega
  have ea:=walk.adj_getVert_succ g2
  have h0:first-1+1=first:=by omega
  rw [h0] at ea
  exact ea
 refine ⟨first,e4.1, ?_⟩
 have h4:height≤(walk.getVert first).y:=by
  simpa [first] using e4.2
 have ea:=bC f1
 omega
theorem jC
  {start finish:LatticePoint}
  (walk:ab.Walk start finish)
  {height:Nat}
  (h5:height<start.y)
  (g1:finish.y≤height):
  ∃index≤walk.length,(walk.getVert index).y=height:=by
 have e3: ∃index,index≤walk.length/\(walk.getVert index).y≤height:=
  ⟨walk.length,Nat.le_refl _,by simpa using g1⟩
 let first:=Nat.find e3
 have e4:=Nat.find_spec e3
 have eb:0<first:=by
  by_contra hnot
  have hzero:first=0:=by omega
  have hle:start.y≤height:=by
   simpa [first,hzero] using e4.2
  omega
 have h3: ¬(walk.getVert (first-1)).y≤height:=by
  intro f2
  exact (Nat.find_min e3 (by simpa [first] using eb))
   ⟨by omega,f2⟩
 have f1:
   aq (walk.getVert (first-1)) (walk.getVert first):=by
  have g2:first-1<walk.length:=by omega
  have ea:=walk.adj_getVert_succ g2
  have h0:first-1+1=first:=by omega
  rw [h0] at ea
  exact ea
 refine ⟨first,e4.1, ?_⟩
 have h4:(walk.getVert first).y≤height:=by
  simpa [first] using e4.2
 have ea:=bC (cn f1)
 omega
end o
end E1212Star
section AlgebraicCorridorLocalizedCrossing
namespace o
noncomputable section
def am (p:LatticePoint):Prop:= ¬a1 p
def a9 (lower B:Nat) (p:LatticePoint):Prop:=lower≤p.y/\p.y<lower+B
theorem dZ
  {lower B e3:Nat}
  (f2: ∀y,a9 lower B {x:=e3,y:=y}->a1 {x:=e3,y:=y})
  {start finish:LatticePoint} (walk:ab.Walk start finish)
  (g2:e3<start.x) (g1:finish.x≤e3)
  (h0: ∀p,p∈walk.support-> a9 lower B p)
  (h4: ∀p,p∈walk.support-> am p):False:=by
 obtain ⟨index,h5,e4⟩:=eu walk g2 g1
 have f1:=walk.getVert_mem_support index
 have ea:=h0 _ f1
 have h3:=f2 (walk.getVert index).y (by
  exact ⟨e4▸ea.1,e4▸ea.2⟩)
 have eb:=h4 _ f1
 have heq:walk.getVert index={x:=e3,y:=(walk.getVert index).y}:=LatticePoint.ext e4 rfl
 rw [heq] at eb
 exact eb h3
theorem dY
  {lower B e3:Nat}
  (f2: ∀y,a9 lower B {x:=e3,y:=y}->a1 {x:=e3,y:=y})
  {start finish:LatticePoint} (walk:ab.Walk start finish)
  (g2:start.x<e3) (g1:e3≤finish.x)
  (h0: ∀p,p∈walk.support-> a9 lower B p)
  (h4: ∀p,p∈walk.support-> am p):False:=by
 obtain ⟨index,h5,e4⟩:=et walk g2 g1
 have f1:=walk.getVert_mem_support index
 have ea:=h0 _ f1
 have h3:=f2 (walk.getVert index).y (by
  exact ⟨e4▸ea.1,e4▸ea.2⟩)
 have eb:=h4 _ f1
 have heq:walk.getVert index={x:=e3,y:=(walk.getVert index).y}:=LatticePoint.ext e4 rfl
 rw [heq] at eb
 exact eb h3
theorem cU
  {lower B ea e4:Nat}
  (h0: ∀y,a9 lower B {x:=ea,y:=y}->a1 {x:=ea,y:=y})
  (g2: ∀y,a9 lower B {x:=e4,y:=y}->a1 {x:=e4,y:=y})
  {start finish:LatticePoint} (walk:ab.Walk start finish)
  (g1:ea<start.x) (f2:start.x<e4)
  (h4:ea<e4)
  (eb: ∀p,p∈walk.support-> a9 lower B p)
  (f1: ∀p,p∈walk.support-> am p):
  ∀i,i≤walk.length->ea<(walk.getVert i).x/\(walk.getVert i).x<e4:=by
 intro i hi
 have e3:=walk.getVert_mem_support i
 constructor
 ·by_contra hnot
  have hle:(walk.getVert i).x≤ea:=by omega
  have e3:=walk.getVert_mem_support i
  exact dZ h0
   (walk.takeUntil (walk.getVert i) e3) g1 hle
   (fun p hp=>eb p ((walk.support_takeUntil_subset e3) hp))
   (fun p hp=>f1 p ((walk.support_takeUntil_subset e3) hp))
 ·by_contra hnot
  have h3:e4≤(walk.getVert i).x:=by omega
  have e3:=walk.getVert_mem_support i
  exact dY g2
   (walk.takeUntil (walk.getVert i) e3) f2 h3
   (fun p hp=>eb p ((walk.support_takeUntil_subset e3) hp))
   (fun p hp=>f1 p ((walk.support_takeUntil_subset e3) hp))
theorem e8
  {lower eb e4 e3 ea:Nat}
  (h0: ∀y,a9 lower eb {x:=e4,y:=y}->a1 {x:=e4,y:=y})
  (g2: ∀y,a9 lower eb {x:=e3,y:=y}->a1 {x:=e3,y:=y})
  {start finish:LatticePoint} (walk:ab.Walk start finish)
  (f2:e4<start.x) (f1:start.x<e3)
  (g1:e4<e3)
  (h3: ∀p,p∈walk.support-> a9 lower eb p)
  (h4: ∀p,p∈walk.support-> am p)
  (h7:start.x≤e4+ea)
  (h6:e3≤ start.x+ea):
  ∀i,i≤walk.length->Nat.dist (walk.getVert i).x start.x≤2*ea:=by
 intro i hi
 obtain ⟨hl,hh⟩:=cU
  h0 g2 walk f2 f1 g1 h3 h4 i hi
 rcases le_total (walk.getVert i).x start.x with hle | h5
 ·rw [Nat.dist_eq_sub_of_le hle]
  have:(walk.getVert i).x≥e4+1:=by omega
  omega
 ·rw [Nat.dist_eq_sub_of_le_right h5]
  have:(walk.getVert i).x≤e3-1:=by omega
  omega
theorem jP
  {lower B e4 e3:Nat}
  (g1: ∀y,a9 lower B {x:=e4,y:=y}->a1 {x:=e4,y:=y})
  (f2: ∀y,a9 lower B {x:=e3,y:=y}->a1 {x:=e3,y:=y})
  {start finish:LatticePoint} (walk:ab.Walk start finish)
  (eb:e4<start.x) (ea:start.x<e3)
  (f1:e4<e3)
  (g2: ∀p,p∈walk.support-> a9 lower B p)
  (h0: ∀p,p∈walk.support-> am p)
  (h5:start.x≤e4+B) (h4:e3≤ start.x+B):
  ∀i,i≤walk.length->Nat.dist (walk.getVert i).x start.x≤2*B:=by
 intro i hi
 obtain ⟨h7,h6⟩:=cU
  g1 f2 walk eb ea f1 g2 h0 i hi
 rcases le_total (walk.getVert i).x start.x with hle | h3
 ·rw [Nat.dist_eq_sub_of_le hle]
  have:(walk.getVert i).x≥e4+1:=by omega
  omega
 ·rw [Nat.dist_eq_sub_of_le_right h3]
  have:(walk.getVert i).x≤e3-1:=by omega
  omega
theorem e9
  {lower eb e4 e3 ea:Nat}
  (h5: ∀y,a9 lower eb {x:=e4,y:=y}->a1 {x:=e4,y:=y})
  (h4: ∀y,a9 lower eb {x:=e3,y:=y}->a1 {x:=e3,y:=y})
  {start finish:LatticePoint} (walk:ab.Walk start finish)
  (g1:e4<start.x) (f2:start.x<e3)
  (h0:e4<e3)
  (h6: ∀p,p∈walk.support-> a9 lower eb p)
  (h7: ∀p,p∈walk.support-> am p)
  (h3:start.x≤e4+ea)
  (g2:e3≤ start.x+ea):
  ∀p,p∈walk.support->Nat.dist p.x start.x≤2*ea:=by
 intro p hp
 obtain ⟨k,hk,hn⟩:=List.mem_iff_getElem.mp hp
 have f1:k≤walk.length:=by
  have hl:k<walk.support.length:=hk
  simpa [SimpleGraph.Walk.length_support] using hl
 have hh:walk.getVert k=p:=by
  rw [walk.getVert_eq_support_getElem f1]
  exact hn
 rw [<-hh]
 exact e8 h5 h4 walk g1
  f2 h0 h6 h7 h3 g2 k f1
theorem e6
  {lower B:Nat} {start finish p:LatticePoint}
  (walk:ab.Walk start finish)
  (e3: ∀q,q∈walk.support-> a9 lower B q)
  (hp:p∈walk.support):
  Nat.dist p.y start.y≤B:=by
 have ea:=e3 p hp
 have e4:=e3 start (by simp)
 rcases ea with ⟨g1,g2⟩
 rcases e4 with ⟨f1,f2⟩
 rcases le_total p.y start.y with hle | eb
 ·rw [Nat.dist_eq_sub_of_le hle]
  omega
 ·rw [Nat.dist_eq_sub_of_le_right eb]
  omega
theorem eB
  {lower ea e4 e3 eb:Nat}
  (h5: ∀y,a9 lower ea {x:=e4,y:=y}->a1 {x:=e4,y:=y})
  (h4: ∀y,a9 lower ea {x:=e3,y:=y}->a1 {x:=e3,y:=y})
  {start finish:LatticePoint} (walk:ab.Walk start finish)
  (g1:e4<start.x) (f2:start.x<e3)
  (h0:e4<e3)
  (f1: ∀p,p∈walk.support-> a9 lower ea p)
  (h6: ∀p,p∈walk.support-> am p)
  (h3:start.x≤e4+eb)
  (g2:e3≤ start.x+eb)
  {p:LatticePoint} (hp:p∈walk.support):
  Nat.dist p.x start.x≤2*eb/\Nat.dist p.y start.y≤ea:=by
 constructor
 ·exact e9 h5 h4 walk
   g1 f2 h0 f1 h6 h3 g2 p hp
 ·exact e6 walk f1 hp
end
end o
end AlgebraicCorridorLocalizedCrossing
section FinitePrefixCertificate
namespace o
inductive a3 where
 | east
 | west
 | north
 | south
deriving DecidableEq
instance:Fintype a3:=⟨{.east, .west, .north, .south},fun d=>by cases d<;>simp⟩
def a2 (p:LatticePoint):a3->LatticePoint
 | .east=>⟨p.x+1,p.y⟩
 | .west=>⟨p.x-1,p.y⟩
 | .north=>⟨p.x,p.y+1⟩
 | .south=>⟨p.x,p.y-1⟩
theorem dg (p:LatticePoint) (direction:a3)
  (hp:a1 p):a8 p (a2 p direction):=by
 rcases hp with ⟨hx,hy, _⟩
 cases direction<;>simp [a2,a8]<;>omega
def ak (start:LatticePoint) {n:Nat}
  (code:Fin n->a3):Nat->LatticePoint
 | 0=>start
 | t+1=>
   if h:t<n then
    a2 (ak start code t) (code ⟨t,h⟩)
   else
    ak start code t
theorem bn (start:LatticePoint) {n:Nat}
  (code:Fin n->a3) {t:Nat} (ht:t<n):
  ak start code (t+1)=a2 (ak start code t) (code ⟨t,ht⟩):=by
 simp [ak,ht]
def bX {i j:Nat} (hij:i<=j)
  (code:Fin j->a3):Fin i->a3:=
 fun t=>code ⟨t.val,lt_of_lt_of_le t.isLt hij⟩
theorem bT (start:LatticePoint) {i j:Nat}
  (hij:i<=j) (code:Fin j->a3) (t:Nat)
  (ht:t<=i):
  ak start (bX hij code) t=ak start code t:=by
 induction t with
 | zero=>rfl
 | succ t ih=>
   have e3:t< i:=by omega
   have e4:t<j:=lt_of_lt_of_le e3 hij
   rw [bn _ _ e3,bn _ _ e4,ih (by omega)]
   rfl
theorem f8 (start:LatticePoint) {n:Nat}
  (code:Fin n->a3) (t:Nat):
  (ak start code t).x<=start.x+t:=by
 induction t with
 | zero=>simp [ak]
 | succ t ih=>
   by_cases ht:t<n
   ·rw [bn start code ht]
    cases code ⟨t,ht⟩<;>simp [a2]<;>omega
   ·simp [ak,ht]
    omega
theorem f9 (start:LatticePoint) {n:Nat}
  (code:Fin n->a3) (t:Nat):
  (ak start code t).y<=start.y+t:=by
 induction t with
 | zero=>simp [ak]
 | succ t ih=>
   by_cases ht:t<n
   ·rw [bn start code ht]
    cases code ⟨t,ht⟩<;>simp [a2]<;>omega
   ·simp [ak,ht]
    omega
def bG (start:LatticePoint) {n:Nat}
  (code:Fin n->a3):Prop:=(forall t,t<=n->a1 (ak start code t))/\
 (forall s t,s<=n->t<=n->s≠t->ak start code s≠ak start code t)
theorem d4 (start:LatticePoint) {i j:Nat}
  (hij:i<=j) (code:Fin j->a3)
  (e3:bG start code):
  bG start (bX hij code):=by
 constructor
 ·intro t ht
  rw [bT start hij code t ht]
  exact e3.1 t (le_trans ht hij)
 ·intro s t hs ht e4 heq
  apply e3.2 s t (le_trans hs hij) (le_trans ht hij) e4
  rw [<-bT start hij code s hs,<-bT start hij code t ht]
  exact heq
def bF (start:LatticePoint) (n:Nat):={code:Fin n->a3//bG start code}
def bB (start:LatticePoint) {i j:Nat}
  (hij:i<=j) (e3:bF start j):bF start i:=
 ⟨bX hij e3.val,d4 start hij e3.val e3.property⟩
theorem eQ (start:LatticePoint) {i:Nat}
  (e3:bF start i):
  bB start (Nat.le_refl i) e3=e3:=by
 apply Subtype.ext
 funext t
 rfl
theorem eK (start:LatticePoint)
  {i j k:Nat} (hij:i<=j) (e3:j<=k)
  (e4:bF start k):
  bB start hij
    (bB start e3 e4)=
   bB start (hij.trans e3) e4:=by
 apply Subtype.ext
 funext t
 rfl
theorem dV
  (start:LatticePoint)
  (e4:forall n,exists code:Fin n->a3,bG start code):
  Erdos1212FullClose:=by
 classical
 let Prefix:Nat->Type:=bF start
 letI f1:forall n,Nonempty (Prefix n):=fun n=>
  ⟨⟨(e4 n).choose,(e4 n).choose_spec⟩⟩
 letI f2:forall n,Finite (Prefix n):=fun n=>
  Finite.of_injective Subtype.val Subtype.val_injective
 apply e0
  (Prefix:=Prefix)
  (project:=fun hij e3=>bB start hij e3)
  (point:=fun _ e3 t=>ak start e3.val t)
 ·intro i e3
  exact eQ start e3
 ·intro i j k hij ea e3
  exact eK start hij ea e3
 ·intro i e3
  exact Set.toFinite _
 ·intro i j hij e3 t ht
  exact bT start hij e3.val t ht
 ·intro n e3 t ht
  exact e3.property.1 t ht
 ·intro n e3 t ht
  rw [bn start e3.val ht]
  exact dg (ak start e3.val t) (e3.val ⟨t,ht⟩)
   (e3.property.1 t (Nat.le_of_lt ht))
 ·intro n e3 s t hs ht eb
  exact e3.property.2 s t hs ht eb
theorem dW
  (start:LatticePoint)
  (e4:forall bound,exists n,exists code:Fin n->a3,bG start code/\(bound<=(ak start code n).x\/bound<=(ak start code n).y)):
  Erdos1212FullClose:=by
 apply dV start
 intro depth
 obtain ⟨n,code,f1,f2⟩:=e4 (max start.x start.y+depth)
 have e3:depth<=n:=by
  rcases f2 with hx | hy
  ·have eb:=f8 start code n
   have ea:start.x<=max start.x start.y:=le_max_left _ _
   omega
  ·have eb:=f9 start code n
   have ea:start.y<=max start.x start.y:=le_max_right _ _
   omega
 exact ⟨bX e3 code,d4 start e3 code f1⟩
end o
end FinitePrefixCertificate
section FiniteReachability
namespace o
theorem fb {p q:LatticePoint}:a8 p q->a8 q p:=by
 intro h
 rcases h with h | h | h | h
 ·exact Or.inr (Or.inl ⟨h.1,h.2.symm⟩)
 ·exact Or.inl ⟨h.1,h.2.symm⟩
 ·exact Or.inr (Or.inr (Or.inr ⟨h.1,h.2.symm⟩))
 ·exact Or.inr (Or.inr (Or.inl ⟨h.1,h.2.symm⟩))
theorem f7 (p:LatticePoint): ¬a8 p p:=by
 intro h
 rcases h with h | h | h | h<;>omega
abbrev ac:SimpleGraph LatticePoint where
 Adj:=a8
 symm:=⟨fun _ _ h=>fb h⟩
 loopless:={ irrefl:=fun p=>f7 p}
@[simp] theorem ll {p q:LatticePoint}:ac.Adj p q↔a8 p q:=Iff.rfl
theorem cu {p q:LatticePoint}
  (h:a8 p q):exists direction,a2 p direction=q:=by
 rcases h with h | h | h | h
 ·refine ⟨.east, ?_⟩
  exact LatticePoint.ext (by simpa [a2] using h.1.symm)
   (by simpa [a2] using h.2.symm)
 ·refine ⟨.west, ?_⟩
  apply LatticePoint.ext
  ·simp [a2]
   omega
  ·simpa [a2] using h.2.symm
 ·refine ⟨.north, ?_⟩
  exact LatticePoint.ext (by simpa [a2] using h.2.symm)
   (by simpa [a2] using h.1.symm)
 ·refine ⟨.south, ?_⟩
  apply LatticePoint.ext
  ·simpa [a2] using h.2.symm
  ·simp [a2]
   omega
noncomputable def d2 {p q:LatticePoint}
  (h:a8 p q):a3:=(cu h).choose
theorem eO {p q:LatticePoint}
  (h:a8 p q):a2 p (d2 h)=q:=(cu h).choose_spec
noncomputable def cp {start finish:LatticePoint}
  (walk:ac.Walk start finish):Fin walk.length->a3:=
 fun t=>d2 (walk.adj_getVert_succ t.isLt)
theorem bU {start finish:LatticePoint}
  (walk:ac.Walk start finish) (t:Nat)
  (ht:t<=walk.length):
  ak start (cp walk) t=walk.getVert t:=by
 induction t with
 | zero=>simp [ak]
 | succ t ih=>
   have e3:t<walk.length:=by omega
   rw [bn start (cp walk) e3,ih (by omega)]
   exact eO (walk.adj_getVert_succ e3)
def aI (start:LatticePoint):Prop:=forall bound,exists finish:LatticePoint,(bound<=finish.x\/bound<=finish.y)/\
  exists walk:ac.Walk start finish,forall p,p∈walk.support->a1 p
theorem fo
  (start:LatticePoint) (eb:aI start):
  Erdos1212FullClose:=by
 apply dW start
 intro bound
 obtain ⟨finish,f1,walk,ea⟩:=eb bound
 let path:ac.Walk start finish:=walk.toPath
 have e4:path.IsPath:=by
  exact walk.toPath.property
 have e3:path.support⊆walk.support:=by
  exact walk.support_toPath_subset
 let code:Fin path.length->a3:=cp path
 refine ⟨path.length,code, ?_, ?_⟩
 ·constructor
  ·intro t ht
   rw [show ak start code t=path.getVert t by
    exact bU path t ht]
   exact ea _ (e3 (path.getVert_mem_support t))
  ·intro s t hs ht f2 heq
   apply f2
   apply e4.getVert_injOn hs ht
   rw [<-bU path s hs,<-bU path t ht]
   exact heq
 ·simpa [code,path,bU path path.length (Nat.le_refl _)]
   using f1
end o
end FiniteReachability
section AlgebraicCorridorRectangleReachability
namespace o
noncomputable section
structure I where
 left:ℕ
 right:ℕ
 bottom:ℕ
 top:ℕ
 horizontal:left≤right
 vertical:bottom≤top
def I.a6 (R:I) (p:LatticePoint):Prop:=R.left≤p.x/\p.x≤R.right/\R.bottom≤p.y/\p.y≤R.top
def I.aX (R:I) (p:LatticePoint):Prop:= ∃a:LatticePoint,a.x=R.left/\ ∃w:ac.Walk a p, ∀v∈w.support,R.a6 v/\a1 v
theorem I.bM {R:I} {p:LatticePoint}
  (hp:R.aX p):R.a6 p/\a1 p:=by
 obtain ⟨a,ha,w,hw⟩:=hp
 exact hw p (by simpa using w.getVert_mem_support w.length)
theorem I.eZ {R:I} {p:LatticePoint}
  (hp:R.a6 p) (hs:a1 p) (hl:p.x=R.left):
  R.aX p:=by
 refine ⟨p,hl, .nil, ?_⟩
 intro v hv
 have heq:v=p:=by simpa using hv
 subst v
 exact ⟨hp,hs⟩
theorem I.dI {R:I} {p q:LatticePoint}
  (hp:R.aX p) (hpq:a8 p q)
  (hq:R.a6 q) (hs:a1 q):R.aX q:=by
 obtain ⟨a,ha,w,hw⟩:=hp
 refine ⟨a,ha,w.concat hpq, ?_⟩
 intro v hv
 rw [SimpleGraph.Walk.support_concat,List.mem_append] at hv
 rcases hv with hv | hv
 ·exact hw v hv
 ·have heq:v=q:=by simpa using hv
  subst v
  exact ⟨hq,hs⟩
theorem I.lG {R:I} {p q:LatticePoint}
  (hp:R.aX p) (hpq:a8 p q)
  (hq:R.a6 q) (hnot: ¬R.aX q):am q:=by
 intro hs
 exact hnot (R.dI hp hpq hq hs)
def I.aO (R:I):Prop:= ∃a b:LatticePoint,a.x=R.left/\b.x=R.right/\ ∃w:ac.Walk a b, ∀v∈w.support,R.a6 v/\a1 v
theorem I.fZ (R:I):R.aO↔ ∃b:LatticePoint,b.x=R.right/\R.aX b:=by
 constructor
 ·rintro ⟨a,b,ha,hb,w,hw⟩
  exact ⟨b,hb,a,ha,w,hw⟩
 ·rintro ⟨b,hb,a,ha,w,hw⟩
  exact ⟨a,b,ha,hb,w,hw⟩
theorem I.f3 (R:I):{p:LatticePoint | R.aX p}.Finite:=by
 have e3:{p:LatticePoint | R.a6 p}.Finite:=by
  let f:LatticePoint->ℕ×ℕ:=fun p=>(p.x,p.y)
  have hinj:Function.Injective f:=by
   intro p q h
   exact LatticePoint.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  apply Set.Finite.of_finite_image (f:=f) ?_ hinj.injOn
  apply (Set.toFinite (Set.Icc R.left R.right×ˢ Set.Icc R.bottom R.top)).subset
  rintro v ⟨p,hp,rfl⟩
  exact ⟨⟨hp.1,hp.2.1⟩,⟨hp.2.2.1,hp.2.2.2⟩⟩
 exact e3.subset (fun p hp=>(R.bM hp).1)
end
end o
end AlgebraicCorridorRectangleReachability
section ConcreteSafeGraph
namespace o
def cJ (p:LatticePoint):Prop:=1<p.x/\1<p.y/\bu p
def PrimePair (p:LatticePoint):Prop:=Nat.Prime p.x/\Nat.Prime p.y
theorem dt {n:Nat} (hn:1<n):Composite n↔ ¬Nat.Prime n:=by
 constructor
 ·rintro ⟨a,b,ha,hb,rfl⟩
  exact Nat.not_prime_mul (by omega) (by omega)
 ·intro e3
  obtain ⟨a,b,ha,hb,hab⟩:=
   (Nat.not_prime_iff_exists_mul_eq (by omega:2≤n)).mp e3
  refine ⟨a,b, ?_, ?_,hab.symm⟩<;>nlinarith
theorem cs (p:LatticePoint):a1 p↔cJ p/\ ¬PrimePair p:=by
 constructor
 ·rintro ⟨hx,hy,e4,f1⟩
  refine ⟨⟨hx,hy,e4⟩, ?_⟩
  rintro ⟨e3,ea⟩
  rcases f1 with f2 | g1
  ·exact (dt hx).mp f2 e3
  ·exact (dt hy).mp g1 ea
 ·rintro ⟨⟨hx,hy,e4⟩,eb⟩
  refine ⟨hx,hy,e4, ?_⟩
  by_cases e3:Nat.Prime p.x
  ·right
   apply (dt hy).mpr
   intro ea
   exact eb ⟨e3,ea⟩
  ·left
   exact (dt hx).mpr e3
def e7 (start:LatticePoint):Prop:= ∀bound, ∃finish:LatticePoint,(bound≤finish.x\/bound≤finish.y)/\ ∃walk:ac.Walk start finish, ∀p,p∈walk.support->cJ p
theorem iP
  (start:LatticePoint)
  (h3:e7 start)
  (e4: ¬aI start):
  ∃bound finish,(bound≤finish.x\/bound≤finish.y)/\ ∃walk:ac.Walk start finish,walk.IsPath/\(∀p,p∈walk.support->cJ p)/\ ∃p,p∈walk.support/\PrimePair p:=by
 classical
 rw [aI] at e4
 push Not at e4
 obtain ⟨bound,hbound⟩:=e4
 obtain ⟨finish,eb,e3,g1⟩:=h3 bound
 let walk:ac.Walk start finish:=e3.toPath
 have g2:walk.IsPath:=e3.toPath.property
 have f2:walk.support⊆e3.support:=e3.support_toPath_subset
 have ea: ∀p,p∈walk.support->cJ p:=by
  intro p hp
  exact g1 p (f2 hp)
 refine ⟨bound,finish,eb,walk,g2,ea, ?_⟩
 obtain ⟨p,hp,h0⟩:=hbound finish eb walk
 refine ⟨p,hp, ?_⟩
 by_contra f1
 exact h0<|
  (cs p).mpr
   ⟨ea p hp,f1⟩
theorem i2
  (start:LatticePoint)
  (h5:e7 start)
  (g2: ¬aI start):
  ∃bound finish,(bound≤finish.x\/bound≤finish.y)/\ ∃walk:ac.Walk start finish,walk.IsPath/\ ∃first,first≤walk.length/\PrimePair (walk.getVert first)/\ ∀s<first,a1 (walk.getVert s):=by
 classical
 obtain ⟨bound,finish,h7,walk,g1,hwalkVisible,p,hp,hpPrimePair⟩:=iP start h5 g2
 have h0: ¬a1 p:=by
  intro h6
  exact (cs p).mp h6 |>.2 hpPrimePair
 obtain ⟨index,f2,f1⟩:=SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hp
 have e3: ∃index,index≤walk.length/\ ¬a1 (walk.getVert index):=⟨index,f1,f2.symm▸h0⟩
 let first:=Nat.find e3
 have e4:=Nat.find_spec e3
 refine ⟨bound,finish,h7,walk,g1,first,e4.1, ?_, ?_⟩
 ·have ea:cJ (walk.getVert first):=by
   exact hwalkVisible _ (walk.getVert_mem_support first)
  by_contra eb
  exact e4.2<|
   (cs _).mpr
    ⟨ea,eb⟩
 ·intro s hs
  by_contra h4
  have h3:s≤walk.length:=hs.le.trans e4.1
  exact Nat.find_min e3 hs ⟨h3,h4⟩
end o
end ConcreteSafeGraph
section ConcreteComponentBoundary
namespace o
def ld (start finish:LatticePoint):Prop:= ∃walk:ac.Walk start finish, ∀p,p∈walk.support->a1 p
def bo (start:LatticePoint):Set LatticePoint:={finish | ld start finish}
def da (start:LatticePoint):Set LatticePoint:={q | q∉bo start/\ ∃p∈bo start,a8 p q}
def dT (bound:Nat):Finset LatticePoint:=((Finset.range bound)×ˢ (Finset.range bound)).image
  (fun e3↦
   ({ x:=e3.1,y:=e3.2}:LatticePoint))
@[simp] theorem mY {bound:Nat} {p:LatticePoint}:p∈dT bound↔p.x<bound/\p.y<bound:=by
 constructor
 ·intro hp
  simp only [dT,Finset.mem_image,Finset.mem_product,Finset.mem_range] at hp
  obtain ⟨e3,⟨hx,hy⟩,ea⟩:=hp
  have e4:(e3.1,e3.2)=(p.x,p.y):=by
   exact congrArg (fun q:LatticePoint↦(q.x,q.y)) ea
  have eb:e3.1=p.x:=congrArg Prod.fst e4
  have f1:e3.2=p.y:=congrArg Prod.snd e4
  exact ⟨eb▸hx,f1▸hy⟩
 ·rintro ⟨hx,hy⟩
  simp only [dT,Finset.mem_image,Finset.mem_product,Finset.mem_range]
  exact ⟨(p.x,p.y),⟨hx,hy⟩,rfl⟩
theorem ip
  (start:LatticePoint)
  (e3: ¬aI start):
  (bo start).Finite:=by
 classical
 rw [aI] at e3
 push Not at e3
 obtain ⟨bound,hbound⟩:=e3
 refine (dT bound).finite_toSet.subset ?_
 intro finish f1
 obtain ⟨walk,ea⟩:=f1
 have e4: ¬(bound≤finish.x\/bound≤finish.y):=by
  intro f2
  obtain ⟨p,hp,eb⟩:=hbound finish f2 walk
  exact eb (ea p hp)
 have hx:finish.x<bound:=by
  exact Nat.lt_of_not_ge (fun hx↦e4 (Or.inl hx))
 have hy:finish.y<bound:=by
  exact Nat.lt_of_not_ge (fun hy↦e4 (Or.inr hy))
 simpa using And.intro hx hy
theorem cx
  {start finish:LatticePoint} (ea:finish∈bo start):
  a1 finish:=by
 obtain ⟨walk,e4⟩:=ea
 have e3:finish∈walk.support:=by
  simpa using walk.getVert_mem_support walk.length
 exact e4 finish e3
noncomputable def aW
  (start:LatticePoint)
  (e3: ¬aI start):Finset LatticePoint:=(ip start e3).toFinset
@[simp] theorem dE
  {start finish:LatticePoint}
  {e3: ¬aI start}:
  finish∈aW start e3↔
   finish∈bo start:=by
 simp [aW]
def dQ (p:LatticePoint):Finset LatticePoint:=Finset.univ.image (a2 p)
noncomputable def fT
  (start:LatticePoint)
  (e3: ¬aI start):Finset LatticePoint:=
 let component:=aW start e3
 (component.biUnion dQ).filter fun q↦q∉component
@[simp] theorem fX {p q:LatticePoint}
  (hp:a1 p):
  q∈dQ p↔a8 p q:=by
 constructor
 ·intro hq
  simp only [dQ,Finset.mem_image,Finset.mem_univ,true_and] at hq
  obtain ⟨direction,e3⟩:=hq
  rw [<-e3]
  exact dg p direction hp
 ·intro hpq
  obtain ⟨direction,e3⟩:=cu hpq
  simp only [dQ,Finset.mem_image,Finset.mem_univ,true_and]
  exact ⟨direction,e3⟩
@[simp] theorem mD
  {start q:LatticePoint}
  {eb: ¬aI start}:
  q∈fT start eb↔
   q∈da start:=by
 classical
 simp only [fT,Finset.mem_filter,Finset.mem_biUnion,dE]
 constructor
 ·rintro ⟨⟨p,e3,ea⟩,e4⟩
  exact ⟨e4,p,e3,
   (fX (cx e3)).mp
    ea⟩
 ·rintro ⟨e4,p,e3,hpq⟩
  exact ⟨⟨p,e3,
   (fX (cx e3)).mpr
    hpq⟩,e4⟩
theorem jY
  {start q:LatticePoint} (hq:q∈da start):
  ¬a1 q:=by
 rintro eb
 rcases hq with ⟨e4,p,e3,hpq⟩
 obtain ⟨walk,ea⟩:=e3
 apply e4
 refine ⟨walk.concat hpq, ?_⟩
 intro r hr
 rw [SimpleGraph.Walk.support_concat] at hr
 rcases List.mem_append.mp hr with hr | hr
 ·exact ea r hr
 ·have f1:r=q:=by simpa using hr
  simpa [f1] using eb
theorem mi
  {start q:LatticePoint}
  (hq:q∈da start)
  (e4:cJ q):
  PrimePair q:=by
 by_contra e3
 exact jY hq<|
  (cs q).mpr
   ⟨e4,e3⟩
theorem jI
  {start q:LatticePoint} (hq:PrimePair q):
  q∉bo start:=by
 rintro ⟨walk,e4⟩
 have e3:q∈walk.support:=by
  simpa using walk.getVert_mem_support walk.length
 have ea:=e4 q e3
 exact (cs q).mp ea |>.2 hq
theorem mt
  (start:LatticePoint)
  (hn:a1 start)
  (hh:e7 start)
  (h6: ¬aI start):
  ∃q,q∈da start/\PrimePair q:=by
 classical
 obtain ⟨_bound, _finish, _hfar,walk, _hwalkPath,first,hfirstLength,hfirstPrime,hbeforeSafe⟩:=i2 start hh h6
 have ht:0<first:=by
  by_contra hu
  have h4:first=0:=by omega
  have h3:PrimePair start:=by
   simpa [h4] using hfirstPrime
  exact (cs start).mp hn |>.2
   h3
 let e4:=walk.getVert (first-1)
 let q:=walk.getVert first
 have ea:e4∈bo start:=by
  let e3:ac.Walk start e4:=walk.take (first-1)
  have g2: ∀p,p∈e3.support->a1 p:=by
   intro p hp
   obtain ⟨index,h0,g1⟩:=SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hp
   have f1:e3.length=first-1:=by
    simpa [e3,SimpleGraph.Walk.take_length,
     Nat.min_eq_left (by omega:first-1≤walk.length)]
   have f2:index<first:=by
    rw [f1] at g1
    omega
   have h7:index≤first-1:=by omega
   have eb:walk.getVert index=p:=by
    rw [<-h0]
    simp [e3,SimpleGraph.Walk.take_getVert,Nat.min_eq_right h7]
   rw [<-eb]
   exact hbeforeSafe index f2
  exact ⟨e3,g2⟩
 have h5:a8 e4 q:=by
  have hl:first-1<walk.length:=by omega
  have hr:=walk.adj_getVert_succ hl
  have ho:first-1+1=first:=by omega
  simpa [e4,q,ho] using hr
 refine ⟨q,⟨?_,e4,ea,h5⟩, ?_⟩
 ·exact jI hfirstPrime
 ·exact hfirstPrime
end o
end ConcreteComponentBoundary
section FiniteComponentBoundaryTrace
namespace o
def ax:a3->a3
 | .east=> .north
 | .north=> .west
 | .west=> .south
 | .south=> .east
def aM:a3->a3
 | .east=> .south
 | .south=> .west
 | .west=> .north
 | .north=> .east
def kS:a3->a3
 | .east=> .west
 | .west=> .east
 | .north=> .south
 | .south=> .north
@[simp] theorem mT (direction:a3):aM (ax direction)=direction:=by
 cases direction<;>rfl
@[simp] theorem mS (direction:a3):ax (aM direction)=direction:=by
 cases direction<;>rfl
@[simp] theorem mI (direction:a3):kS (ax direction)=aM direction:=by
 cases direction<;>rfl
noncomputable def bl
  (start:LatticePoint)
  (e3: ¬aI start):Finset (LatticePoint×a3):=
 ((aW start e3)×ˢ
   (Finset.univ:Finset a3)).filter fun e4↦
  a2 e4.1 e4.2∉aW start e3
@[simp] theorem ch
  {start:LatticePoint}
  {e4: ¬aI start}
  {e3:LatticePoint×a3}:
  e3∈bl start e4↔
   e3.1∈bo start/\
   a2 e3.1 e3.2∉bo start:=by
 classical
 simp [bl]
def aw (e3:LatticePoint×a3):LatticePoint:=a2 e3.1 (ax e3.2)
def av (e3:LatticePoint×a3):LatticePoint:=a2 (a2 e3.1 e3.2) (ax e3.2)
def a5
  (component:Finset LatticePoint)
  (e3:LatticePoint×a3):LatticePoint×a3:=
 if av e3∈component then
  (av e3,aM e3.2)
 else if aw e3∈component then
  (aw e3,e3.2)
 else
  (e3.1,ax e3.2)
def bS (e3:LatticePoint×a3):LatticePoint:=a2 e3.1 (aM e3.2)
def bg (e3:LatticePoint×a3):LatticePoint:=a2 (a2 e3.1 e3.2) (aM e3.2)
def bf
  (component:Finset LatticePoint)
  (e3:LatticePoint×a3):LatticePoint×a3:=
 if bg e3∈component then
  (bg e3,ax e3.2)
 else if bS e3∈component then
  (bS e3,e3.2)
 else
  (e3.1,aM e3.2)
theorem dw
  {cell:LatticePoint} {direction:a3}
  (e3:a1 cell):
  a2
    (av (cell,direction))
    (aM direction)=
   a2 cell direction:=by
 rcases e3 with ⟨hx,hy, _⟩
 cases direction<;>
  apply LatticePoint.ext<;>
  simp [av,ax,aM,a2]<;>omega
theorem du
  {cell:LatticePoint} {direction:a3}
  (e3:a1 cell):
  a2 (aw (cell,direction)) direction=av (cell,direction):=by
 rcases e3 with ⟨hx,hy, _⟩
 cases direction<;>
  apply LatticePoint.ext<;>
  simp [aw,av,ax,a2]<;>omega
theorem ft
  {cell:LatticePoint} {direction:a3}
  (e3:a1 cell):
  bg
    (av (cell,direction),aM direction)=cell:=by
 rcases e3 with ⟨hx,hy, _⟩
 cases direction<;>
  apply LatticePoint.ext<;>
  simp [bg,av,ax,aM,a2]<;>omega
theorem fr
  {cell:LatticePoint} {direction:a3}
  (e3:a1 cell):
  bg
    (aw (cell,direction),direction)=
   a2 cell direction:=by
 rcases e3 with ⟨hx,hy, _⟩
 cases direction<;>
  apply LatticePoint.ext<;>
  simp [bg,aw,ax,aM,a2]<;>omega
theorem fz
  {cell:LatticePoint} {direction:a3}
  (e3:a1 cell):
  bS
    (aw (cell,direction),direction)=cell:=by
 rcases e3 with ⟨hx,hy, _⟩
 cases direction<;>
  apply LatticePoint.ext<;>
  simp [bS,aw,ax,aM,a2]<;>omega
theorem fx
  {cell:LatticePoint} {direction:a3}
  (e3:a1 cell):
  bg (cell,ax direction)=av (cell,direction):=by
 rcases e3 with ⟨hx,hy, _⟩
 cases direction<;>
  apply LatticePoint.ext<;>
  simp [bg,av,ax,aM,a2]<;>omega
theorem fI
  {cell:LatticePoint} {direction:a3}
  (e3:a1 cell):
  bS (cell,ax direction)=a2 cell direction:=by
 rcases e3 with ⟨hx,hy, _⟩
 cases direction<;>
  apply LatticePoint.ext<;>
  simp [bS,aw,ax,aM,a2]<;>omega
theorem k5
  {start:LatticePoint}
  {ea: ¬aI start}
  {e3:LatticePoint×a3}
  (h5:e3∈bl start ea):
  a5 (aW start ea) e3∈
   bl start ea:=by
 classical
 have f1:=ch.mp h5
 have f2:=cx f1.1
 by_cases e4:av e3∈aW start ea
 ·have g1:av e3∈bo start:=dE.mp e4
  apply ch.mpr
  refine ⟨?_, ?_⟩
  ·simpa [a5,e4] using g1
  ·simpa [a5,e4,dw f2] using f1.2
 ·by_cases eb:aw e3∈aW start ea
  ·have h0:aw e3∈bo start:=dE.mp eb
   apply ch.mpr
   refine ⟨?_, ?_⟩
   ·simpa [a5,e4,eb] using h0
   ·have g2:av e3∉bo start:=by
     simpa using e4
    simpa [a5,e4,eb,
     du f2] using g2
  ·have h3:aw e3∉bo start:=by
    simpa using eb
   have h4:
     a5
       (aW start ea) e3=
      (e3.1,ax e3.2):=by
    simp [a5,e4,eb]
   rw [h4]
   apply ch.mpr
   refine ⟨?_, ?_⟩
   ·exact f1.1
   ·simpa [aw] using h3
theorem fu
  {start:LatticePoint}
  {e3: ¬aI start}
  {ea:LatticePoint×a3}
  (h5:ea∈bl start e3):
  bf (aW start e3)
    (a5
     (aW start e3) ea)=ea:=by
 classical
 rcases ea with ⟨cell,direction⟩
 have g1:=ch.mp h5
 have h0:cell∈aW start e3:=dE.mpr g1.1
 have g2:
   a2 cell direction∉aW start e3:=by
  simpa using g1.2
 have e4:=cx g1.1
 by_cases f2:
   av (cell,direction)∈
    aW start e3
 ·have h4:=ft
   (cell:=cell) (direction:=direction) e4
  simp [a5,f2,bf,h4,h0]
 ·by_cases h3:aw (cell,direction)∈
     aW start e3
  ·have eb:=fr
     (cell:=cell) (direction:=direction) e4
   have f1:=fz
    (cell:=cell) (direction:=direction) e4
   simp [a5,f2,h3,bf,eb,f1,g2,h0]
  ·have eb:=fx
     (cell:=cell) (direction:=direction) e4
   have f1:=fI
    (cell:=cell) (direction:=direction) e4
   simp [a5,f2,h3,bf,eb,f1,g2]
noncomputable def bx
  (start:LatticePoint)
  (e4: ¬aI start):
  {e3//e3∈bl start e4}->{e3//e3∈bl start e4}:=
 fun e3↦
  ⟨a5
    (aW start e4) e3.1,k5 e3.2⟩
theorem mu
  (start:LatticePoint)
  (e3: ¬aI start):
  Function.Injective (bx start e3):=by
 intro left right heq
 apply Subtype.ext
 have e4:=congrArg Subtype.val heq
 have ea:=congrArg
  (bf (aW start e3))
  e4
 simpa [bx,fu left.2,fu right.2] using ea
def af (e3:LatticePoint×a3):LatticePoint:=a2 e3.1 e3.2
theorem mm
  {start:LatticePoint}
  {ea: ¬aI start}
  {e3:LatticePoint×a3}
  (eb:e3∈bl start ea):
  af e3∈da start:=by
 have e4:=ch.mp eb
 have f1:=cx e4.1
 exact ⟨e4.2,e3.1,e4.1,
  by simpa [af] using dg e3.1 e3.2 f1⟩
def c6 (left right:LatticePoint):Prop:=left=right\/aq left right
theorem fl
  {cell:LatticePoint} {direction:a3}
  (e3:a1 cell):
  aq (a2 cell direction)
   (av (cell,direction)):=by
 rcases e3 with ⟨hx,hy, _⟩
 cases direction<;>
  simp [aq,av,ax,a2]<;>omega
theorem fs
  {cell:LatticePoint} {direction:a3}
  (e3:a1 cell):
  aq (a2 cell direction)
   (aw (cell,direction)):=by
 rcases e3 with ⟨hx,hy, _⟩
 cases direction<;>
  simp [aq,aw,ax,a2]<;>omega
theorem gX
  {start:LatticePoint}
  {e4: ¬aI start}
  {e3:LatticePoint×a3}
  (g1:e3∈bl start e4):
  c6 (af e3)
   (af
    (a5
     (aW start e4) e3)):=by
 classical
 have g2:=ch.mp g1
 have ea:=cx g2.1
 by_cases eb:av e3∈aW start e4
 ·left
  simpa [af,a5,eb]
   using (dw ea).symm
 ·by_cases f1:aw e3∈aW start e4
  ·right
   simpa [af,a5,eb,f1,
    du ea] using fl ea
  ·right
   have f2:=fs (direction:=e3.2) ea
   simp only [aw] at f2
   simpa [af,a5,eb,f1] using f2
noncomputable def aJ
  {start:LatticePoint}
  {e3: ¬aI start}
  (e4:{value//value∈bl start e3}):LatticePoint:=af e4.1
theorem gF
  {start:LatticePoint}
  {e4: ¬aI start}
  (e3:{value//value∈bl start e4}):
  c6 (aJ e3)
   (aJ
    (bx start e4 e3)):=by
 simpa [aJ,
  bx] using gX e3.2
theorem gI
  {start:LatticePoint}
  {f1: ¬aI start}
  (e3:{value//value∈bl start f1})
  (steps:Nat):
  ∃walk:ab.Walk
    (aJ e3)
    (aJ
     ((bx start f1)^[steps] e3)),walk.length≤ steps/\
   (∀index,index≤ steps->aJ
      ((bx start f1)^[index] e3)∈
     walk.support)/\
   (∀point∈walk.support, ∃index≤ steps,point=aJ
      ((bx start f1)^[index] e3)):=by
 let successor:=bx start f1
 induction steps with
 | zero=>
   refine ⟨SimpleGraph.Walk.nil,by simp, ?_, ?_⟩
   ·intro index ea
    have hzero:index=0:=by omega
    subst index
    simp
   ·intro point eb
    have e4:
      point=aJ e3:=by
     simpa using eb
    exact ⟨0,le_refl _,by simpa using e4⟩
 | succ steps ih=>
   obtain ⟨walk,hh,h0,h5⟩:=ih
   let current:=successor^[steps] e3
   let next:=successor current
   have f2:successor^[steps+1] e3=next:=by
    simpa [current,next] using (Function.iterate_succ_apply' successor steps e3)
   rw [f2]
   have hl:c6
     (aJ current)
     (aJ next):=by
    simpa [successor,next] using gF current
   rcases hl with h4 | h3
   ·let copied:ab.Walk
      (aJ e3)
      (aJ next):=walk.copy rfl h4
    refine ⟨copied, ?_, ?_, ?_⟩
    ·simpa [copied] using hh.trans (Nat.le_succ steps)
    ·intro index ea
     by_cases g2:index≤ steps
     ·simpa [copied] using h0 index g2
     ·have hlast:index=steps+1:=by omega
      subst index
      have h6:
        aJ current∈walk.support:=by
       change aJ
        (successor^[steps] e3)∈walk.support
       exact h0 steps (le_refl _)
      change aJ
        (successor^[steps+1] e3)∈copied.support
      rw [f2]
      rw [SimpleGraph.Walk.support_copy]
      rw [<-h4]
      exact h6
    ·intro point eb
     have g1:point∈walk.support:=by
      simpa [copied] using eb
     obtain ⟨index,ea,e4⟩:=h5 point g1
     exact ⟨index,ea.trans (Nat.le_succ _),e4⟩
   ·let extended:ab.Walk
      (aJ e3)
      (aJ next):=walk.concat h3
    refine ⟨extended, ?_, ?_, ?_⟩
    ·simp only [extended,SimpleGraph.Walk.length_concat]
     omega
    ·intro index ea
     by_cases g2:index≤ steps
     ·apply walk.support_subset_support_concat h3
      simpa [current] using h0 index g2
     ·have hlast:index=steps+1:=by omega
      subst index
      change aJ
        (successor^[steps+1] e3)∈extended.support
      rw [f2]
      simpa [extended] using extended.getVert_mem_support extended.length
    ·intro point eb
     rw [show extended.support=
       walk.support++[aJ next] by
      simp [extended]] at eb
     rcases List.mem_append.mp eb with g1 | h7
     ·obtain ⟨index,ea,e4⟩:=h5 point g1
      exact ⟨index,ea.trans (Nat.le_succ _),e4⟩
     ·have e4:point=aJ next:=by
       simpa using h7
      refine ⟨steps+1,le_refl _, ?_⟩
      rw [f2]
      exact e4
theorem ms
  {start:LatticePoint}
  {e4: ¬aI start}
  (e3:{value//value∈bl start e4})
  (steps:Nat):
  ∃walk:ab.Walk
    (aJ e3)
    (aJ
     ((bx start e4)^[steps] e3)),
   (∀index,index≤ steps->aJ
      ((bx start e4)^[index] e3)∈
     walk.support)/\
   (∀point∈walk.support, ∃index≤ steps,point=aJ
      ((bx start e4)^[index] e3)):=by
 obtain ⟨walk, _hlength,ea,eb⟩:=gI e3 steps
 exact ⟨walk,ea,eb⟩
theorem gK
  {α:Type*} [Fintype α]
  (f:α->α) (eb:Function.Injective f) (x:α):
  ∃period,0<period/\period≤Fintype.card α/\f^[period] x=x:=by
 let orbit:Fin (Fintype.card α+1)->α:=
  fun index↦f^[index.val] x
 have f2:
   Fintype.card α<Fintype.card (Fin (Fintype.card α+1)):=by
  simp
 obtain ⟨left,right,g2,heq⟩:=Fintype.exists_ne_map_eq_of_card_lt orbit f2
 have f1:left.val≠right.val:=by
  intro g1
  exact g2 (Fin.ext g1)
 rcases lt_or_gt_of_ne f1 with h5 | h4
 ·let period:=right.val-left.val
  have e3:0<period:=by
   dsimp [period]
   omega
  have e4:period≤Fintype.card α:=by
   have h0:=right.isLt
   dsimp [period]
   omega
  have ea:f^[period] x=x:=by
   apply Function.iterate_cancel eb
   dsimp [orbit] at heq
   exact heq.symm
  exact ⟨period,e3,e4,ea⟩
 ·let period:=left.val-right.val
  have e3:0<period:=by
   dsimp [period]
   omega
  have e4:period≤Fintype.card α:=by
   have h3:=left.isLt
   dsimp [period]
   omega
  have ea:f^[period] x=x:=by
   apply Function.iterate_cancel eb
   dsimp [orbit] at heq
   exact heq
  exact ⟨period,e3,e4,ea⟩
end o
end FiniteComponentBoundaryTrace
section AlgebraicCorridorRectangleBoundary
namespace o
noncomputable section
def I.bp (R:I):Finset LatticePoint:=R.f3.toFinset
@[simp] theorem I.fc (R:I) (p:LatticePoint):p∈R.bp↔R.aX p:=Set.Finite.mem_toFinset _
def I.dS (R:I)
  (d:LatticePoint×a3):Prop:=d.1∈R.bp/\a2 d.1 d.2∉R.bp
theorem I.mU (R:I)
  {d:LatticePoint×a3} (hd:R.dS d):
  R.dS (a5 R.bp d):=by
 classical
 have hs:=(R.bM ((R.fc d.1).mp hd.1)).2
 by_cases e3:av d∈R.bp
 ·constructor
  ·simpa [a5,e3] using e3
  ·simpa [a5,e3,dw hs] using hd.2
 ·by_cases e4:aw d∈R.bp
  ·constructor
   ·simpa [a5,e3,e4] using e4
   ·simpa [a5,e3,e4,du hs] using e3
  ·constructor
   ·simpa [a5,e3,e4] using hd.1
   ·simp only [a5,if_neg e3,if_neg e4]
    exact e4
theorem I.mE (R:I)
  {d:LatticePoint×a3} (hd:R.dS d):
  bf R.bp
   (a5 R.bp d)=d:=by
 classical
 rcases d with ⟨cell,direction⟩
 have hs:=(R.bM ((R.fc cell).mp hd.1)).2
 have e4:=hd.1
 have eb:=hd.2
 by_cases e3:av (cell,direction)∈R.bp
 ·have hb:=ft
   (cell:=cell) (direction:=direction) hs
  simp [a5,e3,bf,hb,e4]
 ·by_cases ea:aw (cell,direction)∈R.bp
  ·have hb:=fr
    (cell:=cell) (direction:=direction) hs
   have hc:=fz
    (cell:=cell) (direction:=direction) hs
   simp [a5,e3,ea,bf,hb,hc,eb,e4]
  ·have hb:=fx
    (cell:=cell) (direction:=direction) hs
   have hc:=fI
    (cell:=cell) (direction:=direction) hs
   simp [a5,e3,ea,bf,hb,hc,eb]
theorem I.mO (R:I)
  {d:LatticePoint×a3} (hd:R.dS d):
  c6 (af d)
   (af (a5 R.bp d)):=by
 classical
 have hs:=(R.bM ((R.fc d.1).mp hd.1)).2
 by_cases e3:av d∈R.bp
 ·left
  simpa [af,a5,e3]
   using (dw hs).symm
 ·by_cases e4:aw d∈R.bp
  ·right
   simpa [af,a5,e3,e4,du hs] using fl hs
  ·right
   have ea:=fs (direction:=d.2) hs
   simp only [aw] at ea
   simpa [af,a5,e3,e4] using ea
end
end o
end AlgebraicCorridorRectangleBoundary
section AlgebraicCorridorAuxiliarySide
namespace o
noncomputable section
def I.c9 (R:I) (p:LatticePoint):Prop:=p.x+1=R.left/\R.bottom≤p.y/\p.y≤R.top
def I.bd (R:I) (p:LatticePoint):Prop:=R.c9 p\/R.aX p
theorem I.kP {R:I} {p:LatticePoint}
  (hp:R.c9 p): ¬R.a6 p:=by
 intro h
 have hx:=hp.1
 have hl:=h.1
 omega
theorem I.mJ {R:I} {p:LatticePoint}
  (hp:R.a6 p):R.bd p↔R.aX p:=by
 constructor
 ·rintro (ha | hr)
  ·exact False.elim (R.kP ha hp)
  ·exact hr
 ·exact Or.inr
theorem I.jM
  {R:I} {p q:LatticePoint}
  (hp:R.c9 p) (hq:R.a6 q) (e3:a8 p q):
  q.x=R.left:=by
 have hx:=hp.1
 have e4:=hq.1
 rcases e3 with h | h | h | h<;>omega
theorem I.kJ
  {R:I} {p q:LatticePoint}
  (hp:R.bd p) (hq:R.a6 q)
  (e3:a8 p q) (hnot: ¬R.bd q):am q:=by
 intro hs
 apply hnot
 right
 rcases hp with hp | hp
 ·exact R.eZ hq hs
   (R.jM hp hq e3)
 ·exact R.dI hp e3 hq hs
theorem I.kV (R:I):{p:LatticePoint | R.bd p}.Finite:=by
 have e3:{p:LatticePoint | R.c9 p}.Finite:=by
  have hs:=(Set.toFinite (Set.Icc R.bottom R.top)).image
   (fun y=>(⟨R.left-1,y⟩:LatticePoint))
  apply hs.subset
  intro p hp
  refine ⟨p.y,⟨hp.2.1,hp.2.2⟩, ?_⟩
  apply LatticePoint.ext
  ·have hx:=hp.1
   dsimp
   omega
  ·rfl
 exact e3.union R.f3
theorem I.mL (R:I)
  (hl:0<R.left):{p:LatticePoint | R.bd p}.Nonempty:=by
 refine ⟨⟨R.left-1,R.bottom⟩,Or.inl ?_⟩
 exact ⟨by dsimp;omega,le_rfl,R.vertical⟩
theorem I.kn
  {R:I} (e3: ¬R.aO)
  {p:LatticePoint} (hp:R.bd p):p.x≠R.right:=by
 intro hx
 rcases hp with ha | hr
 ·have ea:=ha.1
  have e4:=R.horizontal
  omega
 ·exact e3 ((R.fZ).mpr ⟨p,hx,hr⟩)
theorem I.kF (R:I)
  (hl:0<R.left) (k:ℕ) (hk:R.bottom+k≤R.top):
  ∃w:ac.Walk
   ⟨R.left-1,R.bottom⟩ ⟨R.left-1,R.bottom+k⟩,
   ∀p∈w.support,R.c9 p:=by
 induction k with
 | zero=>
  refine ⟨.nil, ?_⟩
  intro p hp
  have heq:p=⟨R.left-1,R.bottom⟩:=by simpa using hp
  subst p
  exact ⟨by dsimp;omega,le_rfl,R.vertical⟩
 | succ k ih=>
  obtain ⟨w,hw⟩:=ih (by omega)
  have e3:a8
    ⟨R.left-1,R.bottom+k⟩ ⟨R.left-1,R.bottom+(k+1)⟩:=by
   exact Or.inr (Or.inr (Or.inl ⟨by dsimp;omega,rfl⟩))
  refine ⟨w.concat e3, ?_⟩
  intro p hp
  rw [SimpleGraph.Walk.support_concat,List.mem_append] at hp
  rcases hp with hp | hp
  ·exact hw p hp
  ·have heq:p=⟨R.left-1,R.bottom+(k+1)⟩:=by simpa using hp
   subst p
   exact ⟨by dsimp;omega,by dsimp;omega,hk⟩
theorem I.mR (R:I)
  (hl:0<R.left) {p:LatticePoint} (hp:R.bd p):
  ∃w:ac.Walk ⟨R.left-1,R.bottom⟩ p, ∀v∈w.support,R.bd v:=by
 classical
 have e4: ∀a:LatticePoint,R.c9 a->
   ∃w:ac.Walk ⟨R.left-1,R.bottom⟩ a, ∀v∈w.support,R.bd v:=by
  intro a ha
  obtain ⟨w,hw⟩:=R.kF hl (a.y-R.bottom) (by
   have hb:=ha.2.1
   have ht:=ha.2.2
   omega)
  have heq:(⟨R.left-1,R.bottom+(a.y-R.bottom)⟩:LatticePoint)=a:=by
   apply LatticePoint.ext<;>dsimp
   ·have hx:=ha.1
    omega
   ·have hy:=ha.2.1
    omega
  refine ⟨w.copy rfl heq, ?_⟩
  intro v hv
  exact Or.inl (hw v (by simpa using hv))
 rcases hp with hp | ⟨a,ha,w,hw⟩
 ·exact e4 p hp
 ·have e3:=(hw a w.start_mem_support).1
  let b:LatticePoint:=⟨R.left-1,a.y⟩
  have hb:R.c9 b:=
   ⟨by dsimp [b];omega,e3.2.2.1,e3.2.2.2⟩
  obtain ⟨u,hu⟩:=e4 b hb
  have ea:a8 b a:=by
   left
   constructor
   ·dsimp [b]
    omega
   ·rfl
  refine ⟨(u.concat ea).append w, ?_⟩
  intro v hv
  rw [SimpleGraph.Walk.mem_support_append_iff] at hv
  rcases hv with hv | hv
  ·rw [SimpleGraph.Walk.support_concat,List.mem_append] at hv
   rcases hv with hv | hv
   ·exact hu v hv
   ·have heq:v=a:=by simpa using hv
    subst v
    exact Or.inr (R.eZ e3 (hw a w.start_mem_support).2 ha)
  ·right
   refine ⟨a,ha,w.takeUntil v hv, ?_⟩
   intro z hz
   exact hw z ((w.isSubwalk_takeUntil hv).support_subset hz)
end
end o
end AlgebraicCorridorAuxiliarySide
section AlgebraicCorridorAugmentedBoundary
namespace o
noncomputable section
def I.ai (R:I):Finset LatticePoint:=R.kV.toFinset
@[simp] theorem I.b1 (R:I) (p:LatticePoint):p∈R.ai↔R.bd p:=Set.Finite.mem_toFinset _
def I.b6 (R:I)
  (d:LatticePoint×a3):Prop:=d.1∈R.ai/\a2 d.1 d.2∉R.ai
theorem I.dM {R:I}
  (hl:2<R.left) (hb:1<R.bottom) {p:LatticePoint}
  (hp:R.bd p):1<p.x/\1<p.y:=by
 rcases hp with hp | hp
 ·have hx:=hp.1
  have hy:=hp.2.1
  constructor<;>omega
 ·have h:=(R.bM hp).1
  constructor
  ·have hx:=h.1
   omega
  ·have hy:=h.2.2.1
   omega
theorem I.eL (R:I)
  (hl:2<R.left) (hb:1<R.bottom)
  {d:LatticePoint×a3} (hd:R.b6 d):
  R.b6 (a5 R.ai d):=by
 classical
 have ea:=R.dM hl hb ((R.b1 d.1).mp hd.1)
 have eb:a2 (av d) (aM d.2)=
   a2 d.1 d.2:=by
  rcases d with ⟨p,dir⟩
  rcases ea with ⟨hx,hy⟩
  change 1<p.x at hx
  change 1<p.y at hy
  cases dir<;>apply LatticePoint.ext<;>
   simp [av,ax,aM,a2]<;>omega
 have f1:a2 (aw d) d.2=av d:=by
  rcases d with ⟨p,dir⟩
  rcases ea with ⟨hx,hy⟩
  change 1<p.x at hx
  change 1<p.y at hy
  cases dir<;>apply LatticePoint.ext<;>
   simp [aw,av,ax,a2]<;>omega
 by_cases e3:av d∈R.ai
 ·constructor
  ·simpa only [a5,if_pos e3] using e3
  ·simpa only [a5,if_pos e3,eb] using hd.2
 ·by_cases e4:aw d∈R.ai
  ·constructor
   ·simpa only [a5,if_neg e3,if_pos e4] using e4
   ·simpa only [a5,if_neg e3,if_pos e4,f1] using e3
  ·constructor
   ·simpa only [a5,if_neg e3,if_neg e4] using hd.1
   ·simp only [a5,if_neg e3,if_neg e4]
    exact e4
theorem I.jL (R:I)
  (hl:2<R.left) (hb:1<R.bottom)
  {d:LatticePoint×a3} (hd:R.b6 d)
  (ea:R.a6 (af d)):am (af d):=by
 have hp:=(R.b1 d.1).mp hd.1
 have e4:=R.dM hl hb hp
 have e3:a8 d.1 (af d):=by
  rcases d with ⟨p,dir⟩
  rcases e4 with ⟨hx,hy⟩
  change 1<p.x at hx
  change 1<p.y at hy
  cases dir<;>simp [af,a2,a8]<;>omega
 exact R.kJ hp ea e3
  (fun h=>hd.2 ((R.b1 _).mpr h))
theorem I.jD (R:I)
  (hl:2<R.left) (hb:1<R.bottom)
  {d:LatticePoint×a3} (hd:R.b6 d):
  c6 (af d)
   (af (a5 R.ai d)):=by
 classical
 have ea:=R.dM hl hb ((R.b1 d.1).mp hd.1)
 rcases d with ⟨p,dir⟩
 rcases ea with ⟨hx,hy⟩
 change 1<p.x at hx
 change 1<p.y at hy
 by_cases e3:av (p,dir)∈R.ai
 ·left
  simp only [a5,if_pos e3]
  cases dir<;>apply LatticePoint.ext<;>
   simp [af,av,ax,aM,a2]<;>omega
 ·by_cases e4:aw (p,dir)∈R.ai
  ·right
   simp only [a5,if_neg e3,if_pos e4]
   cases dir<;>
    simp [af,aw,ax,a2,aq]<;>omega
  ·right
   simp only [a5,if_neg e3,if_neg e4]
   cases dir<;>
    simp [af,ax,a2,aq]<;>omega
theorem I.fN (R:I)
  (hl:2<R.left) (hb:1<R.bottom)
  {d:LatticePoint×a3} (hd:R.b6 d):
  bf R.ai
   (a5 R.ai d)=d:=by
 classical
 have g1:=R.dM hl hb ((R.b1 d.1).mp hd.1)
 rcases d with ⟨p,dir⟩
 rcases g1 with ⟨hx,hy⟩
 change 1<p.x at hx
 change 1<p.y at hy
 have eb:=hd.1
 have f2:=hd.2
 by_cases e3:av (p,dir)∈R.ai
 ·have heq:bg
    (av (p,dir),aM dir)=p:=by
   cases dir<;>apply LatticePoint.ext<;>
    simp [bg,av,ax,aM,a2]<;>omega
  simp [a5,e3,bf,heq,eb]
 ·by_cases f1:aw (p,dir)∈R.ai
  ·have e4:bg (aw (p,dir),dir)=a2 p dir:=by
    cases dir<;>apply LatticePoint.ext<;>
     simp [bg,aw,ax,aM,a2]<;>omega
   have ea:bS (aw (p,dir),dir)=p:=by
    cases dir<;>apply LatticePoint.ext<;>
     simp [bS,aw,ax,aM,a2]<;>omega
   simp [a5,e3,f1,bf,e4,ea,f2,eb]
  ·have e4:bg (p,ax dir)=av (p,dir):=by
    cases dir<;>apply LatticePoint.ext<;>
     simp [bg,av,ax,aM,a2]<;>omega
   have ea:bS (p,ax dir)=a2 p dir:=by
    cases dir<;>rfl
   simp [a5,e3,f1,bf,e4,ea,f2]
theorem I.eF (R:I)
  (hl:2<R.left) (hb:1<R.bottom):
  Set.InjOn (a5 R.ai)
   {d | R.b6 d}:=by
 intro d hd e he h
 have h':=congrArg (bf R.ai) h
 rwa [R.fN hl hb hd,R.fN hl hb he] at h'
def I.bV (R:I):Finset (LatticePoint×a3):=by
 classical
 exact (R.ai×ˢ Finset.univ).filter
  (fun d=>a2 d.1 d.2∉R.ai)
@[simp] theorem I.cG (R:I)
  (d:LatticePoint×a3):d∈R.bV↔R.b6 d:=by
 classical
 simp [bV,b6]
def I.de (R:I)
  (hl:2<R.left) (hb:1<R.bottom):R.bV->R.bV:=
 fun d=>⟨a5 R.ai d.val,
  (R.cG _).mpr
   (R.eL hl hb ((R.cG _).mp d.property))⟩
theorem I.k4 (R:I)
  (hl:2<R.left) (hb:1<R.bottom):
  Function.Injective (R.de hl hb):=by
 intro d e h
 apply Subtype.ext
 exact R.eF hl hb
  ((R.cG _).mp d.property)
  ((R.cG _).mp e.property) (congrArg Subtype.val h)
theorem I.g3 (R:I)
  (hl:2<R.left) (hb:1<R.bottom) (d:R.bV):
  ∃n:ℕ,0<n/\n≤R.bV.card/\(R.de hl hb)^[n] d=d:=by
 classical
 simpa only [Fintype.card_coe] using
  gK
   (R.de hl hb) (R.k4 hl hb) d
end
end o
end AlgebraicCorridorAugmentedBoundary
section AlgebraicCorridorWestBoundary
namespace o
noncomputable section
theorem I.dh {R:I} {p:LatticePoint}
  (hp:R.bd p):R.left≤p.x+1:=by
 rcases hp with hp | hp
 ·exact hp.1.ge
 ·have h:=(R.bM hp).1.1
  omega
theorem I.dH {R:I} {p:LatticePoint}
  (hp:R.bd p):R.bottom≤p.y/\p.y≤R.top:=by
 rcases hp with hp | hp
 ·exact hp.2
 ·exact (R.bM hp).1.2.2
def I.az (R:I) (y:ℕ):LatticePoint×a3:=(⟨R.left-1,y⟩, .west)
theorem I.ff (R:I)
  (hl:2<R.left) {y:ℕ} (hy:R.bottom≤y/\y≤R.top):
  R.b6 (R.az y):=by
 constructor
 ·apply (R.b1 _).mpr
  left
  exact ⟨by dsimp [az];omega,hy⟩
 ·intro h
  have hx:=R.dh ((R.b1 _).mp h)
  dsimp [az,a2] at hx
  omega
theorem I.gi (R:I)
  (hl:2<R.left) {y:ℕ} (hy:R.bottom<y) (ht:y≤R.top):
  a5 R.ai (R.az y)=R.az (y-1):=by
 classical
 have e3:av (R.az y)∉R.ai:=by
  intro h
  have hx:=R.dh ((R.b1 _).mp h)
  dsimp [az,av,ax,a2] at hx
  omega
 have e4:aw (R.az y)∈R.ai:=by
  apply (R.b1 _).mpr
  left
  dsimp [c9,aw,az,ax,a2]
  exact ⟨by omega,by omega,by omega⟩
 simp only [a5,if_neg e3,if_pos e4]
 rfl
theorem I.gg (R:I)
  (hl:2<R.left) (hb:0<R.bottom):
  a5 R.ai (R.az R.bottom)=(⟨R.left-1,R.bottom⟩,a3.south):=by
 classical
 have e3:av (R.az R.bottom)∉R.ai:=by
  intro h
  have hx:=R.dh ((R.b1 _).mp h)
  dsimp [az,av,ax,a2] at hx
  omega
 have e4:aw (R.az R.bottom)∉R.ai:=by
  intro h
  have hy:=(R.dH ((R.b1 _).mp h)).1
  dsimp [az,aw,ax,a2] at hy
  omega
 simp only [a5,if_neg e3,if_neg e4]
 rfl
theorem I.kr (R:I)
  (hl:2<R.left) (k:ℕ) (hk:R.bottom+k≤R.top):
  (a5 R.ai)^[k]
   (R.az (R.bottom+k))=R.az R.bottom:=by
 induction k with
 | zero=>simp
 | succ k ih=>
  rw [Function.iterate_succ_apply]
  rw [R.gi hl (by omega) hk]
  have hy:R.bottom+(k+1)-1=R.bottom+k:=by omega
  rw [hy]
  exact ih (by omega)
theorem I.g8 (R:I)
  (hl:2<R.left):
  (a5 R.ai)^[R.top-R.bottom]
   (R.az R.top)=R.az R.bottom:=by
 have hy:R.bottom+(R.top-R.bottom)=R.top:=by
  have h:=R.vertical
  omega
 have h:=R.kr hl (R.top-R.bottom) (by omega)
 rwa [hy] at h
end
end o
end AlgebraicCorridorWestBoundary
section AlgebraicCorridorReturnOrbit
namespace o
noncomputable section
theorem I.g9 (R:I)
  (hl:2<R.left) (hb:1<R.bottom) (d:R.bV) (n:ℕ):
  ((R.de hl hb)^[n] d).val=(a5 R.ai)^[n] d.val:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
  change a5 R.ai
   ((R.de hl hb)^[n] d).val= _
  rw [ih]
theorem I.dB (R:I)
  (hl:2<R.left) (hb:1<R.bottom)
  {d:LatticePoint×a3} (hd:R.b6 d) (n:ℕ):
  R.b6 ((a5 R.ai)^[n] d):=by
 induction n with
 | zero=>exact hd
 | succ n ih=>
  rw [Function.iterate_succ_apply']
  exact R.eL hl hb ih
theorem I.lb (R:I)
  (hl:2<R.left) (hb:1<R.bottom):
  ∃n:ℕ,0<n/\(a5 R.ai)^[n] (R.az R.top)=R.az R.top:=by
 let d:R.bV:=⟨R.az R.top,(R.cG _).mpr (R.ff hl ⟨R.vertical,le_rfl⟩)⟩
 obtain ⟨n,hn, _,e3⟩:=R.g3 hl hb d
 refine ⟨n,hn, ?_⟩
 have h:=congrArg Subtype.val e3
 rw [R.g9] at h
 exact h
theorem I.mN (R:I)
  (hl:2<R.left) (hb:1<R.bottom):
  ∃n:ℕ,(a5 R.ai)^[n] (R.az R.bottom)=R.az R.top:=by
 obtain ⟨m,hm,e3⟩:=R.lb hl hb
 let k:=R.top-R.bottom
 have e4:(a5 R.ai)^[m*(k+1)]
   (R.az R.top)=R.az R.top:=(Function.IsPeriodicPt.mul_const e3 (k+1)).eq
 have hle:k≤ m*(k+1):=by nlinarith
 refine ⟨m*(k+1)-k, ?_⟩
 rw [<-R.g8 hl,<-Function.iterate_add_apply]
 change (a5 R.ai)^[m*(k+1)-k+k]
  (R.az R.top)= _
 rw [Nat.sub_add_cancel hle]
 exact e4
end
end o
end AlgebraicCorridorReturnOrbit
section AlgebraicCorridorBoundaryCorners
namespace o
noncomputable section
def I.aK (R:I):LatticePoint×a3:=(⟨R.left-1,R.top⟩, .north)
def I.aZ (R:I):LatticePoint×a3:=(⟨R.left-1,R.bottom⟩, .south)
theorem I.go (R:I) (hl:2<R.left):R.b6 R.aK:=by
 constructor
 ·apply (R.b1 _).mpr
  left
  exact ⟨by dsimp [aK];omega,R.vertical,le_rfl⟩
 ·intro h
  have hy:=(R.dH ((R.b1 _).mp h)).2
  dsimp [aK,a2] at hy
  omega
theorem I.gc (R:I)
  (hl:2<R.left):
  a5 R.ai R.aK=R.az R.top:=by
 classical
 have e3:av R.aK∉R.ai:=by
  intro h
  have hy:=(R.dH ((R.b1 _).mp h)).2
  dsimp [aK,av,ax,a2] at hy
  omega
 have e4:aw R.aK∉R.ai:=by
  intro h
  have hx:=R.dh ((R.b1 _).mp h)
  dsimp [aK,aw,ax,a2] at hx
  omega
 simp only [a5,if_neg e3,if_neg e4]
 rfl
theorem I.kI (R:I)
  (hl:2<R.left) (hb:1<R.bottom):
  (a5 R.ai)^[R.top-R.bottom+2]
   R.aK=R.aZ:=by
 rw [show R.top-R.bottom+2=(R.top-R.bottom+1)+1 by omega,Function.iterate_succ_apply,R.gc hl,Function.iterate_succ_apply',R.g8 hl,
  R.gg hl (by omega)]
 rfl
theorem I.kZ (R:I)
  (hl:2<R.left) (hb:1<R.bottom):
  ∃n:ℕ,(a5 R.ai)^[n]
   R.aZ=R.aK:=by
 let d:R.bV:=⟨R.aK,(R.cG _).mpr (R.go hl)⟩
 obtain ⟨m,hm, _,e4⟩:=R.g3 hl hb d
 have e3:=congrArg Subtype.val e4
 rw [R.g9] at e3
 let k:=R.top-R.bottom+2
 have ea:(a5 R.ai)^[m*(k+1)]
   R.aK=R.aK:=(Function.IsPeriodicPt.mul_const e3 (k+1)).eq
 have hle:k≤ m*(k+1):=by nlinarith
 refine ⟨m*(k+1)-k, ?_⟩
 rw [<-R.kI hl hb,<-Function.iterate_add_apply]
 change (a5 R.ai)^[m*(k+1)-k+k]
  R.aK= _
 rw [Nat.sub_add_cancel hle]
 exact ea
end
end o
end AlgebraicCorridorBoundaryCorners
section AlgebraicCorridorBoundaryLocation
namespace o
noncomputable section
theorem I.lf {R:I}
  {p:LatticePoint} (hp:R.bd p):p.x≤R.right:=by
 rcases hp with hp | hp
 ·have hx:=hp.1
  have h:=R.horizontal
  omega
 ·exact (R.bM hp).1.2.1
theorem I.kx (R:I)
  (e3: ¬R.aO)
  {d:LatticePoint×a3} (hd:R.b6 d):
  (af d).x≤R.right:=by
 have hp:=(R.b1 _).mp hd.1
 have hu:=R.lf hp
 have hn:=R.kn e3 hp
 rcases d with ⟨p,dir⟩
 change p.x≤R.right at hu
 change p.x≠R.right at hn
 cases dir<;>simp [af,a2]<;>omega
theorem I.je (R:I)
  (hl:2<R.left) {d:LatticePoint×a3}
  (hd:R.b6 d)
  (hy:R.bottom≤(af d).y/\(af d).y≤R.top)
  (hx:(af d).x<R.left):
  d=R.az (af d).y:=by
 have hp:=(R.b1 _).mp hd.1
 have eb:=R.dh hp
 have ea: ¬R.bd (af d):=
  fun h=>hd.2 ((R.b1 _).mpr h)
 have e3:(af d).x+1≠R.left:=by
  intro heq
  exact ea (Or.inl ⟨heq,hy⟩)
 rcases d with ⟨p,dir⟩
 change R.left≤p.x+1 at eb
 cases dir
 ·simp [af,a2] at hx e3
  omega
 ·have e4:p.x=R.left-1:=by
   simp [af,a2] at hx e3
   omega
  simp [az,af,a2,e4]
  exact LatticePoint.ext e4 rfl
 ·simp [af,a2] at hx e3
  omega
 ·simp [af,a2] at hx e3
  omega
theorem I.ke (R:I)
  (hl:2<R.left) (e3: ¬R.aO)
  {d:LatticePoint×a3} (hd:R.b6 d)
  (hy:R.bottom≤(af d).y/\(af d).y≤R.top)
  (hn:d≠R.az (af d).y):
  R.a6 (af d):=by
 refine ⟨?_,R.kx e3 hd,hy⟩
 by_contra h
 exact hn (R.je hl hd hy (Nat.lt_of_not_ge h))
end
end o
end AlgebraicCorridorBoundaryLocation
section AlgebraicCorridorReturnAvoidsWest
namespace o
noncomputable section
theorem I.dP (R:I)
  (hl:2<R.left) (hb:1<R.bottom):R.b6 R.aZ:=by
 have h:=R.eL hl hb
  (R.ff hl ⟨le_rfl,R.vertical⟩)
 rwa [R.gg hl (by omega)] at h
theorem I.l7 (R:I)
  (hl:2<R.left) (hb:1<R.bottom)
  {d:LatticePoint×a3} (hd:R.b6 d)
  {y:ℕ} (hy:R.bottom≤y/\y≤R.top)
  (e4:a5 R.ai d=R.az y):
  d=R.aK\/d=R.az (y+1):=by
 by_cases ht:y=R.top
 ·left
  apply R.eF hl hb hd (R.go hl)
  rw [R.gc hl,e4,ht]
 ·right
  have e3:R.bottom≤y+1/\y+1≤R.top:=by omega
  apply R.eF hl hb hd (R.ff hl e3)
  rw [R.gi hl (by omega) e3.2]
  simpa using e4
theorem I.kE (R:I)
  (hl:2<R.left) (hb:1<R.bottom) (n:ℕ)
  (e3: ∀i<n,(a5 R.ai)^[i] R.aZ≠R.aK):
  ∀y,R.bottom≤y->y≤R.top->(a5 R.ai)^[n] R.aZ≠R.az y:=by
 induction n with
 | zero=>
  intro y eb f1 heq
  have g1:=congrArg Prod.snd heq
  simp [aZ,az] at g1
 | succ n ih=>
  intro y eb f1 heq
  have e4:=R.dB hl hb (R.dP hl hb) n
  rw [Function.iterate_succ_apply'] at heq
  rcases R.l7 hl hb e4 ⟨eb,f1⟩ heq with hn | hw
  ·exact e3 n (by omega) hn
  ·have ea:=(R.b1 _).mp e4.1
   rw [hw] at ea
   have f2:=R.dH ea
   exact ih (fun i hi=>e3 i (by omega)) (y+1)
    (by omega) f2.2 hw
theorem I.l5 (R:I)
  (hl:2<R.left) (hb:1<R.bottom) (e4: ¬R.aO)
  (n:ℕ)
  (e3: ∀i<n,(a5 R.ai)^[i] R.aZ≠R.aK)
  (hy:R.bottom≤(af
    ((a5 R.ai)^[n] R.aZ)).y/\
   (af
    ((a5 R.ai)^[n] R.aZ)).y≤R.top):
  R.a6 (af
   ((a5 R.ai)^[n] R.aZ)):=by
 apply R.ke hl e4
  (R.dB hl hb (R.dP hl hb) n) hy
 exact R.kE hl hb n e3 _ hy.1 hy.2
end
end o
end AlgebraicCorridorReturnAvoidsWest
section AlgebraicCorridorOrbitWalk
namespace o
noncomputable section
theorem l1 (p:ℕ->LatticePoint) (n:ℕ)
  (e4: ∀i<n,c6 (p i) (p (i+1))):
  ∃w:ab.Walk (p 0) (p n), ∀v∈w.support, ∃i≤n,p i=v:=by
 induction n with
 | zero=>
  refine ⟨.nil, ?_⟩
  intro v hv
  exact ⟨0,le_rfl,(by simpa using hv:v=p 0).symm⟩
 | succ n ih=>
  obtain ⟨w,hw⟩:=ih (fun i hi=>e4 i (by omega))
  rcases e4 n (by omega) with heq | ea
  ·refine ⟨w.copy rfl heq, ?_⟩
   intro v hv
   obtain ⟨i,hi,e3⟩:=hw v (by rwa [SimpleGraph.Walk.support_copy] at hv)
   exact ⟨i,by omega,e3⟩
  ·refine ⟨w.concat ea, ?_⟩
   intro v hv
   rw [SimpleGraph.Walk.support_concat,List.mem_append] at hv
   rcases hv with hv | hv
   ·obtain ⟨i,hi,e3⟩:=hw v hv
    exact ⟨i,by omega,e3⟩
   ·exact ⟨n+1,le_rfl,(by simpa using hv:v=p (n+1)).symm⟩
theorem I.li (R:I)
  (hl:2<R.left) (hb:1<R.bottom) (g2: ¬R.aO):
  ∃w:ab.Walk
    (af R.aZ) (af R.aK),
   ∀v∈w.support,R.bottom≤v.y->v.y≤R.top->R.a6 v/\am v:=by
 classical
 let f:=a5 R.ai
 have hex: ∃n:ℕ,f^[n] R.aZ=R.aK:=R.kZ hl hb
 let n:=Nat.find hex
 have hn:f^[n] R.aZ=R.aK:=Nat.find_spec hex
 have eb: ∀i<n,f^[i] R.aZ≠R.aK:=
  fun i hi=>Nat.find_min hex hi
 let p:ℕ->LatticePoint:=fun i=>af (f^[i] R.aZ)
 have f2: ∀i<n,c6 (p i) (p (i+1)):=by
  intro i hi
  change c6 (af (f^[i] R.aZ))
   (af (f^[i+1] R.aZ))
  rw [Function.iterate_succ_apply']
  exact R.jD hl hb
   (R.dB hl hb (R.dP hl hb) i)
 obtain ⟨w,hw⟩:=l1 p n f2
 have g1:p n=af R.aK:=by
  dsimp [p]
  rw [hn]
 have h0:p 0=af R.aZ:=rfl
 refine ⟨w.copy h0 g1, ?_⟩
 intro v hv h3 h4
 obtain ⟨i,hi,ea⟩:=hw v (by rwa [SimpleGraph.Walk.support_copy] at hv)
 have f1:R.bottom≤(p i).y/\(p i).y≤R.top:=by
  rw [ea]
  exact ⟨h3,h4⟩
 have e3:R.a6 (p i):=R.l5 hl hb g2 i
  (fun j hj=>eb j (by omega)) f1
 have e4:am (p i):=R.jL hl hb
  (R.dB hl hb (R.dP hl hb) i) e3
 rw [ea] at e3 e4
 exact ⟨e3,e4⟩
end
end o
end AlgebraicCorridorOrbitWalk
section AlgebraicCorridorRoughBand
namespace o
def aF (z:ℝ) (n:ℕ):Prop:= ∀p:ℕ,p.Prime->p∣n->z<(p:ℝ)
theorem er {z:ℝ} {a b:ℕ}
  (ha:aF z a) (hab:a≠b)
  (f1:(Nat.dist a b:ℝ)<z):a.Coprime b:=by
 by_contra ea
 obtain ⟨p,hp,e3,e4⟩:=Nat.Prime.not_coprime_iff_dvd.mp ea
 have f2:p∣Nat.dist a b:=by
  unfold Nat.dist
  exact dvd_add (Nat.dvd_sub e3 e4) (Nat.dvd_sub e4 e3)
 have eb:(p:ℝ)≤(Nat.dist a b:ℝ):=by
  exact_mod_cast Nat.le_of_dvd (Nat.dist_pos_of_ne hab) f2
 exact (not_lt_of_ge (eb.trans f1.le)) (ha p hp e3)
theorem ek {z:ℝ} {lower B a b:ℕ}
  (ha:aF z a) (hab:a≠b)
  (eb:lower≤a) (f1:a<lower+B)
  (f2:lower≤b) (g1:b<lower+B)
  (hB:(B:ℝ)<z):a.Coprime b:=by
 apply er ha hab
 have e3:Nat.dist a b<B:=by
  rcases le_total a b with e4 | ea
  ·rw [Nat.dist_eq_sub_of_le e4]
   omega
  ·rw [Nat.dist_eq_sub_of_le_right ea]
   omega
 exact (by exact_mod_cast e3:(Nat.dist a b:ℝ)<(B:ℝ)).trans hB
theorem ej {ι:Type*} {z:ℝ} {lower B:ℕ}
  (row:ι->ℕ) (ea:Function.Injective row)
  (e4: ∀i,aF z (row i))
  (e3: ∀i,lower≤row i/\row i<lower+B)
  (hB:(B:ℝ)<z):Pairwise (fun i j=>(row i).Coprime (row j)):=by
 intro i j hij
 exact ek (e4 i)
  (fun heq=>hij (ea heq)) (e3 i).1 (e3 i).2
  (e3 j).1 (e3 j).2 hB
theorem cR {ι:Type*} {z:ℝ} {lower B:ℕ}
  (row prime:ι->ℕ) (f1:Function.Injective row)
  (ea: ∀i,aF z (row i))
  (eb: ∀i,lower≤row i/\row i<lower+B)
  (hB:(B:ℝ)<z)
  (e4: ∀i,(prime i).Prime) (hdiv: ∀i,prime i∣row i):
  Function.Injective prime:=by
 intro i j heq
 by_contra hij
 have e3:=ej row f1 ea eb hB hij
 have f2:prime i∣row j:=by simpa only [heq] using hdiv j
 exact (Nat.Prime.not_coprime_iff_dvd.mpr
  ⟨prime i,e4 i,hdiv i,f2⟩) e3
end o
end AlgebraicCorridorRoughBand
section AlgebraicCorridorLocalizedWitness
namespace o
noncomputable section
theorem cO
  {z:ℝ} {x y:Nat} (hx:1<x) (hy:1<y)
  (ea:Composite y) (eb:aF z y)
  (f1:am {x:=x,y:=y}):
  ∃q:Nat,q.Prime/\z<(q:ℝ)/\q∣x/\q∣y:=by
 have e3: ¬bu {x:=x,y:=y}:=by
  intro f2
  apply f1
  exact ⟨hx,hy,f2,Or.inr ea⟩
 rw [bu] at e3
 obtain ⟨q,hq,g1,e4⟩:=Nat.Prime.not_coprime_iff_dvd.mp e3
 exact ⟨q,hq,eb q hq e4,g1,e4⟩
theorem jE
  {ι:Type*} {z:ℝ} {lower B:Nat}
  (row:ι->Nat) (hn:Function.Injective row)
  (eb: ∀i,aF z (row i))
  (hh: ∀i,lower≤row i/\row i<lower+B)
  (hB:(B:ℝ)<z)
  (g1: ∀i,Composite (row i))
  {start finish:LatticePoint} (walk:ab.Walk start finish)
  (h0: ∀i,start.y<row i)
  (g2: ∀i,row i≤finish.y)
  (e4: ∀p,p∈walk.support->1<p.x/\1<p.y)
  (hl: ∀p,p∈walk.support-> am p):
  ∃point:ι->LatticePoint, ∃q:ι->Nat,(∀i,point i∈walk.support)/\(∀i,(point i).y=row i)/\(∀i,(q i).Prime)/\(∀i,z<(q i:ℝ))/\(∀i,(q i)∣(point i).x/\(q i)∣(point i).y)/\Function.Injective q:=by
 classical
 choose index hr e3 using fun i=>
  cW walk (h0 i) (g2 i)
 choose q ea h7 ho f2 using fun i=>
  let f1:=e3 i
  have hcomp:Composite (walk.getVert (index i)).y:=by
   simpa [f1] using g1 i
  have h4:aF z (walk.getVert (index i)).y:=by
   simpa [f1] using eb i
  cO
   (e4 _ (walk.getVert_mem_support (index i))).1
   (e4 _ (walk.getVert_mem_support (index i))).2
   hcomp h4
   (hl _ (walk.getVert_mem_support (index i)))
 let point:ι->LatticePoint:=fun i=>walk.getVert (index i)
 have h5: ∀i,point i∈walk.support:=by
  intro i
  exact walk.getVert_mem_support (index i)
 have h6: ∀i,(point i).y=row i:=by
  intro i
  exact e3 i
 have h3:Function.Injective q:=by
  exact cR row q hn eb hh hB
   ea (fun i=>by simpa only [point,e3 i] using f2 i)
 refine ⟨point,q,h5,h6,ea,h7, ?_,h3⟩
 intro i
 exact ⟨ho i,f2 i⟩
theorem cS
  {ι:Type*} {z:ℝ} {lower B:Nat}
  (row:ι->Nat) (ho:Function.Injective row)
  (eb: ∀i,aF z (row i))
  (hl: ∀i,lower≤row i/\row i<lower+B)
  (hB:(B:ℝ)<z)
  (g1: ∀i,Composite (row i))
  {start finish:LatticePoint} (walk:ab.Walk start finish)
  (h3: ∀i,start.y≤row i)
  (h0: ∀i,row i≤finish.y)
  (e4: ∀p,p∈walk.support->1<p.x/\1<p.y)
  (hn: ∀p,p∈walk.support-> am p):
  ∃point:ι->LatticePoint, ∃q:ι->Nat,(∀i,point i∈walk.support)/\(∀i,(point i).y=row i)/\(∀i,(q i).Prime)/\(∀i,z<(q i:ℝ))/\(∀i,(q i)∣(point i).x/\(q i)∣(point i).y)/\Function.Injective q:=by
 classical
 have g2: ∀i, ∃index≤walk.length,
   (walk.getVert index).y=row i:=by
  intro i
  rcases eq_or_lt_of_le (h3 i) with heq | hr
  ·exact ⟨0,Nat.zero_le _,by simpa [heq]⟩
  ·exact cW walk hr (h0 i)
 choose index hu e3 using g2
 choose q ea hh ht f2 using fun i=>
  let f1:=e3 i
  have hcomp:Composite (walk.getVert (index i)).y:=by
   simpa [f1] using g1 i
  have h5:aF z (walk.getVert (index i)).y:=by
   simpa [f1] using eb i
  cO
   (e4 _ (walk.getVert_mem_support (index i))).1
   (e4 _ (walk.getVert_mem_support (index i))).2
   hcomp h5
   (hn _ (walk.getVert_mem_support (index i)))
 let point:ι->LatticePoint:=fun i=>walk.getVert (index i)
 have h6: ∀i,point i∈walk.support:=by
  intro i
  exact walk.getVert_mem_support (index i)
 have h7: ∀i,(point i).y=row i:=by
  intro i
  exact e3 i
 have h4:Function.Injective q:=by
  exact cR row q ho eb hl hB
   ea (fun i=>by simpa only [point,e3 i] using f2 i)
 refine ⟨point,q,h6,h7,ea,hh, ?_,h4⟩
 intro i
 exact ⟨ht i,f2 i⟩
end
end o
end AlgebraicCorridorLocalizedWitness
section AlgebraicCorridorWalkInterval
namespace o
noncomputable section
def b0
  {V:Type*} {G:SimpleGraph V} {start finish:V}
  (walk:G.Walk start finish) (i j:ℕ) (hij:i≤j):G.Walk (walk.getVert i) (walk.getVert j):=
 ((walk.drop i).take (j-i)).copy rfl (by
  rw [SimpleGraph.Walk.drop_getVert]
  congr
  omega)
theorem eA
  {V:Type*} {G:SimpleGraph V} {start finish:V}
  (walk:G.Walk start finish) (i j:ℕ) (hij:i≤j):
  (b0 walk i j hij).IsSubwalk walk:=by
 have e4:((walk.drop i).take (j-i)).IsSubwalk (walk.drop i):=SimpleGraph.Walk.isSubwalk_take _ _
 have e3:(walk.drop i).IsSubwalk walk:=SimpleGraph.Walk.isSubwalk_drop _ _
 have ea:=e4.trans e3
 unfold b0
 exact ea.copy rfl (by
  rw [SimpleGraph.Walk.drop_getVert]
  congr
  omega) rfl rfl
theorem bw
  {V:Type*} {G:SimpleGraph V} {start finish:V}
  (walk:G.Walk start finish) (i j:ℕ) (hij:i≤j):(b0 walk i j hij).support⊆walk.support:=(eA walk i j hij).support_subset
theorem eT
  {start finish:LatticePoint}
  (walk:ab.Walk start finish)
  {i j lower B:ℕ} (hij:i≤j)
  (f2: ∀k,i≤k->k≤j->a9 lower B (walk.getVert k))
  (eb: ∀p,p∈walk.support->1<p.x/\1<p.y)
  (g1: ∀p,p∈walk.support-> am p):
  ∃e3:ab.Walk (walk.getVert i) (walk.getVert j),(∀p,p∈e3.support-> a9 lower B p)/\(∀p,p∈e3.support->1<p.x/\1<p.y)/\(∀p,p∈e3.support-> am p):=by
 let e3:=b0 walk i j hij
 refine ⟨e3, ?_, ?_, ?_⟩
 ·intro p hp
  have h6:p∈walk.support:=bw walk i j hij hp
  obtain ⟨k,hk,h5⟩:=List.mem_iff_getElem.mp hp
  have e4:k≤ e3.length:=by
   have h0:k<e3.support.length:=hk
   simpa [SimpleGraph.Walk.length_support] using h0
  have h3:i≤ i+k:=Nat.le_add_right _ _
  have h4:i+k≤j:=by
   dsimp [e3,b0] at e4
   simp only [SimpleGraph.Walk.length_copy,SimpleGraph.Walk.take_length,SimpleGraph.Walk.drop_length] at e4
   omega
  have f1:e3.getVert k=p:=by
   rw [e3.getVert_eq_support_getElem e4]
   exact h5
  have ea:e3.getVert k=walk.getVert (i+k):=by
   dsimp [e3,b0]
   rw [SimpleGraph.Walk.getVert_copy,SimpleGraph.Walk.take_getVert,SimpleGraph.Walk.drop_getVert]
   congr
   omega
  have g2:p=walk.getVert (i+k):=f1.symm.trans ea
  rw [g2]
  exact f2 (i+k) h3 h4
 ·intro p hp
  exact eb p (bw walk i j hij hp)
 ·intro p hp
  exact g1 p (bw walk i j hij hp)
theorem cV
  {start finish:LatticePoint}
  (walk:ab.Walk start finish)
  {lower B:ℕ} (hB:2≤B)
  (hl:start.y≤lower)
  (h7:lower+B-1≤finish.y)
  (hh: ∀p,p∈walk.support->1<p.x/\1<p.y)
  (hM: ∀p,p∈walk.support-> am p):
  ∃f2 h4:LatticePoint, ∃e4:ab.Walk f2 h4,f2.y=lower/\h4.y=lower+B-1/\f2∈walk.support/\(∀p,p∈e4.support-> a9 lower B p)/\(∀p,p∈e4.support->1<p.x/\1<p.y)/\(∀p,p∈e4.support-> am p):=by
 let upper:=lower+B-1
 have hR:lower<upper:=by
  dsimp [upper]
  omega
 have f1:
   ∃k,k≤walk.length/\upper≤(walk.getVert k).y:=by
  refine ⟨walk.length,Nat.le_refl _, ?_⟩
  simpa [upper] using h7
 let j:=Nat.find f1
 have hj:=Nat.find_spec f1
 have hT:0<j:=by
  by_contra hnot
  have hz:j=0:=by omega
  have hS:upper≤ start.y:=by
   simpa [j,hz] using hj.2
  omega
 have h3: ∀k,k<j->(walk.getVert k).y<upper:=by
  intro k ea
  have hJ:k≤walk.length:=le_trans (Nat.le_of_lt ea) hj.1
  have hnot:=Nat.find_min f1 ea
  push Not at hnot
  exact hnot hJ
 have hr:
   aq (walk.getVert (j-1)) (walk.getVert j):=by
  have h0:j-1<walk.length:=by omega
  have eb:=walk.adj_getVert_succ h0
  have hK:j-1+1=j:=by omega
  rw [hK] at eb
  exact eb
 have g2:(walk.getVert j).y=upper:=by
  have hV:=h3 (j-1) (by omega)
  have eb:=bC hr
  have hX:upper≤(walk.getVert j).y:=by
   simpa [j] using hj.2
  omega
 let e3:ℕ->Prop:=fun k=>(walk.getVert k).y≤lower
 let i:=Nat.findGreatest e3 j
 have hn:e3 0:=by
  dsimp [e3]
  simpa using hl
 have g1:e3 i:=Nat.findGreatest_spec (P:=e3) (Nat.zero_le j) hn
 have hij:i≤j:=Nat.findGreatest_le j
 have hF:i<j:=by
  by_contra hnot
  have hC:i=j:=by omega
  dsimp [e3] at g1
  rw [hC,g2] at g1
  omega
 have ho:
   aq (walk.getVert i) (walk.getVert (i+1)):=by
  have h0:i<walk.length:=lt_of_lt_of_le hF hj.1
  exact walk.adj_getVert_succ h0
 have hQ:lower<(walk.getVert (i+1)).y:=by
  have hnot:=Nat.findGreatest_is_greatest (P:=e3)
   (show i< i+1 by omega) (show i+1≤j by omega)
  dsimp [e3] at hnot
  omega
 have h5:(walk.getVert i).y=lower:=by
  dsimp [e3] at g1
  have eb:=bC ho
  omega
 have hA: ∀k,i≤k->k≤j->
   a9 lower B (walk.getVert k):=by
  intro k hN ea
  constructor
  ·rcases eq_or_lt_of_le hN with rfl | hE
   ·exact h5.ge
   ·have hnot:=Nat.findGreatest_is_greatest (P:=e3) hE ea
    dsimp [e3] at hnot
    omega
  ·rcases eq_or_lt_of_le ea with rfl | hH
   ·rw [g2]
    dsimp [upper]
    omega
   ·have hu:=h3 k hH
    dsimp [upper] at hu
    omega
 obtain ⟨e4,ht,h6,hv⟩:=eT walk hij hA hh hM
 exact ⟨walk.getVert i,walk.getVert j,e4,
  h5,by simpa [upper] using g2,walk.getVert_mem_support i,ht,h6,hv⟩
theorem j7
  {ι:Type*} {z:ℝ} {lower B:ℕ}
  (row:ι->ℕ) (hr:Function.Injective row)
  (hh: ∀i,aF z (row i))
  (eb: ∀i,lower≤row i/\row i<lower+B)
  (ht:(B:ℝ)<z)
  (f1: ∀i,Composite (row i))
  {start finish:LatticePoint}
  (walk:ab.Walk start finish)
  (hB:2≤B)
  (h3:start.y≤lower)
  (f2:lower+B-1≤finish.y)
  (g1: ∀p,p∈walk.support->1<p.x/\1<p.y)
  (ho: ∀p,p∈walk.support-> am p):
  ∃e3 e4:LatticePoint, ∃ea:ab.Walk e3 e4,e3.y=lower/\e4.y=lower+B-1/\e3∈walk.support/\ ∃point:ι->LatticePoint, ∃q:ι->ℕ,(∀i,point i∈ea.support)/\(∀i,(point i).y=row i)/\(∀i,(q i).Prime)/\(∀i,z<(q i:ℝ))/\(∀i,(q i)∣(point i).x/\(q i)∣(point i).y)/\Function.Injective q:=by
 obtain ⟨e3,e4,ea,hstartRow,hfinishRow,hstartMem,hsubBand,hsubCoordinate,hsubBad⟩:=
  cV walk hB h3 f2
   g1 ho
 have h0: ∀i,e3.y≤row i:=by
  intro i
  rw [hstartRow]
  exact (eb i).1
 have g2: ∀i,row i≤e4.y:=by
  intro i
  rw [hfinishRow]
  have hu:=(eb i).2
  omega
 obtain ⟨point,q,h4,h5,h7,h6,hl,hn⟩:=
  cS row hr hh eb ht
   f1 ea h0 g2 hsubCoordinate hsubBad
 exact ⟨e3,e4,ea,hstartRow,hfinishRow,hstartMem,point,q,h4,h5,h7,h6,hl,hn⟩
theorem fB
  {ι:Type*} {z:ℝ} {lower B D f1:ℕ}
  (row:ι->ℕ) (hF:Function.Injective row)
  (ht: ∀i,aF z (row i))
  (ea: ∀i,lower≤row i/\row i<lower+B)
  (hH:(B:ℝ)<z)
  (f2: ∀i,Composite (row i))
  (hl: ∀x:ℕ,f1≤x-> ∃e4 e3:ℕ,e4<x/\x<e3/\e4<e3/\x≤e4+D/\e3≤x+D/\(∀y,a9 lower B {x:=e4,y:=y}->a1 {x:=e4,y:=y})/\(∀y,a9 lower B {x:=e3,y:=y}->a1 {x:=e3,y:=y}))
  {start finish:LatticePoint}
  (walk:ab.Walk start finish)
  (hB:2≤B)
  (h4:start.y≤lower)
  (g1:lower+B-1≤finish.y)
  (g2: ∀p,p∈walk.support->1<p.x/\1<p.y)
  (h5: ∀p,p∈walk.support->f1≤p.x)
  (hE: ∀p,p∈walk.support-> am p):
  ∃base:LatticePoint, ∃point:ι->LatticePoint, ∃q:ι->ℕ,base∈walk.support/\(∀i,Nat.dist (point i).x base.x≤2*D/\Nat.dist (point i).y base.y≤B)/\(∀i,(point i).y=row i)/\(∀i,(q i).Prime)/\(∀i,z<(q i:ℝ))/\(∀i,(q i)∣(point i).x/\(q i)∣(point i).y)/\Function.Injective q:=by
 obtain ⟨base,h6,eb,hbaseRow,hfinishRow,hbaseMem,hsubBand,hsubCoordinate,hsubBad⟩:=
  cV walk hB h4 g1
   g2 hE
 obtain ⟨e4,e3,hC,hu,hn,hwestNear,heastNear,safeWest,safeEast⟩:=hl base.x (h5 base hbaseMem)
 have h3: ∀i,base.y≤row i:=by
  intro i
  rw [hbaseRow]
  exact (ea i).1
 have h0: ∀i,row i≤h6.y:=by
  intro i
  rw [hfinishRow]
  have hJ:=(ea i).2
  omega
 obtain ⟨point,q,h7,hh,hr,ho,hv,hz⟩:=
  cS row hF ht ea hH
   f2 eb h3 h0 hsubCoordinate hsubBad
 have hA: ∀i,Nat.dist (point i).x base.x≤2*D/\
   Nat.dist (point i).y base.y≤B:=by
  intro i
  exact eB safeWest safeEast eb hC
   hu hn hsubBand hsubBad hwestNear heastNear (h7 i)
 exact ⟨base,point,q,hbaseMem,hA,hh,hr,ho,hv,hz⟩
end
end o
end AlgebraicCorridorWalkInterval
section AlgebraicCorridorBandRestriction
namespace o
noncomputable section
theorem kk
  {start finish:LatticePoint}
  (walk:ab.Walk start finish)
  {i j lower B:ℕ} (hij:i≤j)
  (f1: ∀k,i≤k->k≤j->a9 lower B (walk.getVert k)):
  ∃e3:ab.Walk (walk.getVert i) (walk.getVert j),(∀p,p∈e3.support-> a9 lower B p)/\e3.support⊆walk.support:=by
 let e3:=b0 walk i j hij
 refine ⟨e3, ?_,bw walk i j hij⟩
 ·intro p hp
  have h4:p∈walk.support:=bw walk i j hij hp
  obtain ⟨k,hk,h3⟩:=List.mem_iff_getElem.mp hp
  have e4:k≤ e3.length:=by
   have g1:k<e3.support.length:=hk
   simpa [SimpleGraph.Walk.length_support] using g1
  have g2:i≤ i+k:=Nat.le_add_right _ _
  have h0:i+k≤j:=by
   dsimp [e3,b0] at e4
   simp only [SimpleGraph.Walk.length_copy,SimpleGraph.Walk.take_length,SimpleGraph.Walk.drop_length] at e4
   omega
  have eb:e3.getVert k=p:=by
   rw [e3.getVert_eq_support_getElem e4]
   exact h3
  have ea:e3.getVert k=walk.getVert (i+k):=by
   dsimp [e3,b0]
   rw [SimpleGraph.Walk.getVert_copy,SimpleGraph.Walk.take_getVert,SimpleGraph.Walk.drop_getVert]
   congr
   omega
  have f2:p=walk.getVert (i+k):=eb.symm.trans ea
  rw [f2]
  exact f1 (i+k) g2 h0
theorem kb
  {start finish:LatticePoint}
  (walk:ab.Walk start finish)
  {lower B:ℕ} (hB:2≤B)
  (h7:start.y≤lower)
  (h6:lower+B-1≤finish.y):
  ∃f2 h4:LatticePoint, ∃ea:ab.Walk f2 h4,f2.y=lower/\h4.y=lower+B-1/\f2∈walk.support/\(∀p,p∈ea.support-> a9 lower B p)/\ea.support⊆walk.support:=by
 let upper:=lower+B-1
 have hM:lower<upper:=by
  dsimp [upper]
  omega
 have f1:
   ∃k,k≤walk.length/\upper≤(walk.getVert k).y:=by
  refine ⟨walk.length,Nat.le_refl _, ?_⟩
  simpa [upper] using h6
 let j:=Nat.find f1
 have hj:=Nat.find_spec f1
 have hQ:0<j:=by
  by_contra hnot
  have hu:j=0:=by omega
  have hN:upper≤ start.y:=by
   simpa [j,hu] using hj.2
  omega
 have h3: ∀k,k<j->(walk.getVert k).y<upper:=by
  intro k e4
  have hF:k≤walk.length:=le_trans (Nat.le_of_lt e4) hj.1
  have hnot:=Nat.find_min f1 e4
  push Not at hnot
  exact hnot hF
 have ho:
   aq (walk.getVert (j-1)) (walk.getVert j):=by
  have h0:j-1<walk.length:=by omega
  have eb:=walk.adj_getVert_succ h0
  have hH:j-1+1=j:=by omega
  rw [hH] at eb
  exact eb
 have g2:(walk.getVert j).y=upper:=by
  have hR:=h3 (j-1) (by omega)
  have eb:=bC ho
  have hS:upper≤(walk.getVert j).y:=by
   simpa [j] using hj.2
  omega
 let e3:ℕ->Prop:=fun k=>(walk.getVert k).y≤lower
 let i:=Nat.findGreatest e3 j
 have hl:e3 0:=by
  dsimp [e3]
  simpa using h7
 have g1:e3 i:=Nat.findGreatest_spec (P:=e3) (Nat.zero_le j) hl
 have hij:i≤j:=Nat.findGreatest_le j
 have hC:i<j:=by
  by_contra hnot
  have hz:i=j:=by omega
  dsimp [e3] at g1
  rw [hz,g2] at g1
  omega
 have hn:
   aq (walk.getVert i) (walk.getVert (i+1)):=by
  have h0:i<walk.length:=lt_of_lt_of_le hC hj.1
  exact walk.adj_getVert_succ h0
 have hK:lower<(walk.getVert (i+1)).y:=by
  have hnot:=Nat.findGreatest_is_greatest (P:=e3)
   (show i< i+1 by omega) (show i+1≤j by omega)
  dsimp [e3] at hnot
  omega
 have h5:(walk.getVert i).y=lower:=by
  dsimp [e3] at g1
  have eb:=bC hn
  omega
 have hv: ∀k,i≤k->k≤j->
   a9 lower B (walk.getVert k):=by
  intro k hJ e4
  constructor
  ·rcases eq_or_lt_of_le hJ with rfl | hA
   ·exact h5.ge
   ·have hnot:=Nat.findGreatest_is_greatest (P:=e3) hA e4
    dsimp [e3] at hnot
    omega
  ·rcases eq_or_lt_of_le e4 with rfl | hE
   ·rw [g2]
    dsimp [upper]
    omega
   ·have ht:=h3 k hE
    dsimp [upper] at ht
    omega
 obtain ⟨ea,hr,hh⟩:=kk walk hij hv
 exact ⟨walk.getVert i,walk.getVert j,ea,
  h5,by simpa [upper] using g2,walk.getVert_mem_support i,hr,hh⟩
theorem I.dX
  (R:I) (hl:2<R.left) (hb:1<R.bottom)
  (h0:R.bottom<R.top) (g2: ¬R.aO):
  ∃a b:LatticePoint,a.y=R.bottom/\b.y=R.top/\ ∃w:ab.Walk a b, ∀p∈w.support,R.a6 p/\am p:=by
 obtain ⟨w,hw⟩:=R.li hl hb g2
 have hB:2≤R.top-R.bottom+1:=by omega
 have eb:(af R.aZ).y≤R.bottom:=by
  simp [af,aZ,a2]
 have f1:R.bottom+(R.top-R.bottom+1)-1≤
   (af R.aK).y:=by
  simp [af,aK,a2]
  omega
 obtain ⟨a,b,v,ha,h3, _,e4,ea⟩:=kb w hB eb f1
 refine ⟨a,b,ha, ?_,v, ?_⟩
 ·omega
 ·intro p hp
  have e3:=e4 p hp
  have g1:R.bottom≤p.y:=e3.1
  have f2:p.y≤R.top:=by
   have h:=e3.2
   omega
  exact hw p (ea hp) g1 f2
end
end o
end AlgebraicCorridorBandRestriction
section TransposeDefs
namespace o
noncomputable section
theorem cm {V W:Type*} {G:SimpleGraph V} {H:SimpleGraph W}
  (f:G→g H) {a b:V} (w:G.Walk a b) {p:W} (hp:p∈(w.map f).support):
  ∃q∈w.support,f q=p:=by
 rw [SimpleGraph.Walk.support_map,List.mem_map] at hp
 exact hp
def ag (p:LatticePoint):LatticePoint:=⟨p.y,p.x⟩
@[simp] theorem eX (p:LatticePoint):ag (ag p)=p:=by cases p;rfl
theorem dF (p:LatticePoint):a1 (ag p)↔a1 p:=by
 simp only [a1,bu,ag,Nat.gcd_comm]
 tauto
theorem eS (p q:LatticePoint):a8 (ag p) (ag q)↔a8 p q:=by
 simp only [a8,ag]
 tauto
theorem ez (p q:LatticePoint):aq (ag p) (ag q)↔aq p q:=by
 simp [aq,ag,LatticePoint.ext_iff]
 tauto
def I.transpose (R:I):I:=⟨R.bottom,R.top,R.left,R.right,R.vertical,R.horizontal⟩
@[simp] theorem I.df (R:I) (p:LatticePoint):R.transpose.a6 (ag p)↔R.a6 p:=by
 simp only [I.a6,I.transpose,ag]
 tauto
def bq:ac→g ac where
 toFun:=ag
 map_rel':=fun {p q} h=>(eS p q).mpr h
def cZ:ab→g ab where
 toFun:=ag
 map_rel':=fun {p q} h=>(ez p q).mpr h
@[simp] theorem cv (p:LatticePoint):bq p=ag p:=rfl
@[simp] theorem fF (p:LatticePoint):cZ p=ag p:=rfl
def I.bm (R:I):Prop:= ∃a b:LatticePoint,a.y=R.bottom/\b.y=R.top/\ ∃w:ac.Walk a b, ∀v∈w.support,R.a6 v/\a1 v
theorem I.eg (R:I)
  (h:R.transpose.aO):R.bm:=by
 obtain ⟨a,b,ha,hb,w,hw⟩:=h
 refine ⟨ag a,ag b,ha,hb,w.map bq, ?_⟩
 intro v hv
 obtain ⟨p,hp,e3⟩:=cm bq w hv
 rw [cv] at e3
 subst e3
 have hs:=hw p hp
 constructor
 ·have h:=(R.df (ag p)).mp
   (by simpa using hs.1)
  exact h
 ·exact (dF p).mpr hs.2
end
end o
end TransposeDefs
section AlgebraicCorridorTranspose
namespace o
noncomputable section
theorem I.mq
  (R:I) (hb:2<R.bottom) (hl:1<R.left)
  (e4:R.left<R.right) (f1: ¬R.bm):
  ∃a b:LatticePoint,a.x=R.left/\b.x=R.right/\ ∃w:ab.Walk a b, ∀p∈w.support,R.a6 p/\am p:=by
 have hn: ¬R.transpose.aO:=
  fun h=>f1 (R.eg h)
 obtain ⟨a,b,ha,eb,w,hw⟩:=R.transpose.dX hb hl e4 hn
 refine ⟨ag a,ag b,ha,eb,w.map cZ, ?_⟩
 intro v hv
 obtain ⟨p,hp,e3⟩:=cm cZ w hv
 rw [fF] at e3
 subst e3
 have hs:=hw p hp
 constructor
 ·exact (R.df (ag p)).mp (by simpa using hs.1)
 ·intro ea
  exact hs.2 ((dF p).mp ea)
end
end o
end AlgebraicCorridorTranspose
section RosserTruncatedAlternating
namespace o
noncomputable section
open scoped BigOperators
def bR (m r:Nat):Int:= ∑k∈Finset.range (min (2*r) (m+1)),(-1:Int)^k*m.choose k
theorem iC
  (m r:Nat):
  (∑k∈Finset.range (m+1),m.choose k•
    (if k<2*r then (-1:Int)^k else 0))=
   bR m r:=by
 simp only [nsmul_eq_mul',ite_mul,zero_mul]
 rw [<-Finset.sum_filter]
 have e3:
   (Finset.range (m+1)).filter (fun k=>k<2*r)=
    Finset.range (min (2*r) (m+1)):=by
  ext k
  simp [and_comm]
 rw [e3]
 unfold bR
 apply Finset.sum_congr rfl
 intro k _hk
 ring
theorem io (m r:Nat):bR m r≤ if m=0 then 1 else 0:=by
 cases r with
 | zero=>
   simp [bR]
   split_ifs<;>omega
 | succ r=>
   by_cases hm:m<2*(r+1)
   ·have e3:min (2*(r+1)) (m+1)=m+1:=min_eq_right (by omega)
    rw [bR,e3,Int.alternating_sum_range_choose]
   ·have f1:2*(r+1)≤ m:=by omega
    have f2:0< m:=by omega
    let t:=2*(r+1)-1
    have e4:t+1=2*(r+1):=by
     dsimp [t]
     omega
    have ea:Odd t:=by
     refine ⟨r, ?_⟩
     dsimp [t]
     omega
    have eb:m=(m-1)+1:=by omega
    have e3:min (2*(r+1)) (m+1)=2*(r+1):=
     min_eq_left (by omega)
    rw [bR,e3,<-e4,eb,Int.alternating_sum_range_choose_eq_choose,ea.neg_one_pow]
    simp
end
end o
end RosserTruncatedAlternating
section RosserRestrictedPairing
namespace o
noncomputable section
open scoped BigOperators
variable {α:Type*} [DecidableEq α]
def aQ (factors:Finset α) (r:Nat):Finset (Finset α):=factors.powerset.filter fun subset=>subset.card<2*r
def gf
  (factors:Finset α) (r:Nat) (allowed:Finset α->Bool):Finset (Finset α):=
 (aQ factors r).filter fun subset=>allowed subset
def cD
  (factors:Finset α) (r:Nat) (allowed:Finset α->Bool):Finset (Finset α):=
 (aQ factors r).filter fun subset=> !allowed subset
def c5
  (factors:Finset α) (r:Nat) (allowed:Finset α->Bool):Finset (Finset α):=
 (cD factors r allowed).filter fun subset=>Even subset.card
def c8
  (factors:Finset α) (r:Nat) (allowed:Finset α->Bool):Finset (Finset α):=
 (cD factors r allowed).filter fun subset=>Odd subset.card
def eD
  (factors:Finset α) (r:Nat) (allowed:Finset α->Bool):Int:=
 ∑subset∈gf factors r allowed,(-1:Int)^subset.card
omit [DecidableEq α] in
set_option maxHeartbeats 1000000 in
theorem h8
  (factors:Finset α) (r:Nat):
  (∑subset∈aQ factors r,(-1:Int)^subset.card)=bR factors.card r:=by
 unfold aQ
 rw [Finset.sum_filter]
 calc
  (∑subset∈factors.powerset,if subset.card<2*r then (-1:Int)^subset.card else 0)= ∑k∈Finset.range (factors.card+1),factors.card.choose k•
     (if k<2*r then (-1:Int)^k else 0):=by
   exact Finset.sum_powerset_apply_card
    (fun k=>if k<2*r then (-1:Int)^k else 0)
  _=bR factors.card r:=iC factors.card r
set_option maxHeartbeats 1000000 in
theorem kc
  (factors:Finset α) (r:Nat) (allowed:Finset α->Bool):
  c5 factors r allowed∪c8 factors r allowed=cD factors r allowed:=by
 ext subset
 constructor
 ·intro h
  rcases Finset.mem_union.mp h with e3 | e4
  ·exact (Finset.mem_filter.mp e3).1
  ·exact (Finset.mem_filter.mp e4).1
 ·intro h
  rcases Nat.even_or_odd subset.card with e3 | e4
  ·exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,e3⟩)
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,e4⟩)
omit [DecidableEq α] in
set_option maxHeartbeats 1000000 in
theorem jJ
  (factors:Finset α) (r:Nat) (allowed:Finset α->Bool):
  Disjoint (c5 factors r allowed)
   (c8 factors r allowed):=by
 rw [Finset.disjoint_left]
 intro subset e3 e4
 have he:=(Finset.mem_filter.mp e3).2
 have ho:=(Finset.mem_filter.mp e4).2
 exact (Nat.not_even_iff_odd.mpr ho) he
set_option maxHeartbeats 1000000 in
theorem iA
  (factors:Finset α) (r:Nat) (allowed:Finset α->Bool):
  (∑subset∈cD factors r allowed,(-1:Int)^subset.card)=(c5 factors r allowed).card-(c8 factors r allowed).card:=by
 rw [<-kc factors r allowed,Finset.sum_union (jJ factors r allowed)]
 have e4:
   (∑subset∈c5 factors r allowed,(-1:Int)^subset.card)=(c5 factors r allowed).card:=by
  calc
   _= ∑ _subset∈c5 factors r allowed,(1:Int):=by
    apply Finset.sum_congr rfl
    intro subset e3
    exact ((Finset.mem_filter.mp e3).2.neg_one_pow)
   _= _:=by simp
 have ea:
   (∑subset∈c8 factors r allowed,(-1:Int)^subset.card)= -(c8 factors r allowed).card:=by
  calc
   _= ∑ _subset∈c8 factors r allowed,(-1:Int):=by
    apply Finset.sum_congr rfl
    intro subset e3
    exact ((Finset.mem_filter.mp e3).2.neg_one_pow)
   _= _:=by simp
 rw [e4,ea]
 rw [sub_eq_add_neg]
omit [DecidableEq α] in
set_option maxHeartbeats 1000000 in
theorem gJ
  (factors:Finset α) (r:Nat) (allowed:Finset α->Bool):
  (∑subset∈aQ factors r,(-1:Int)^subset.card)=eD factors r allowed+ ∑subset∈cD factors r allowed,(-1:Int)^subset.card:=by
 unfold eD gf
  cD
 simpa using (Finset.sum_filter_add_sum_filter_not
  (s:=aQ factors r)
  (p:=fun subset=>allowed subset)
  (f:=fun subset=>(-1:Int)^subset.card)).symm
set_option maxHeartbeats 1000000 in
theorem ml
  (factors:Finset α) (r:Nat) (allowed:Finset α->Bool)
  (ea:(c8 factors r allowed).card≤
   (c5 factors r allowed).card):
  eD factors r allowed≤
   ∑subset∈aQ factors r,(-1:Int)^subset.card:=by
 have e4:=gJ
  factors r allowed
 have e3:=iA
  factors r allowed
 rw [e3] at e4
 have eb:
   ((c8 factors r allowed).card:Int)≤
    (c5 factors r allowed).card:=by
  exact_mod_cast ea
 omega
end
end o
end RosserRestrictedPairing
section E1212Base
namespace o
open scoped BigOperators
open Filter Topology
section DistinctNNActivity
variable {α:Type*} [DecidableEq α]
def aG (weight:α->NNReal) (e4:Finset α)
  (e3:Nat):NNReal:= ∑labels∈e4.powersetCard e3, ∏label∈labels,weight label
theorem mH (weight:α->NNReal)
  (e3:Finset α):
  aG weight e3 0=1:=by
 simp [aG]
theorem fC
  (weight:α->NNReal) {label:α} {e3:Finset α}
  (eb:label∉e3) (e4:Nat):
  aG weight (insert label e3) (e4+1)=aG weight e3 (e4+1)+weight label*aG weight e3 e4:=by
 classical
 let f2:=e3.powersetCard (e4+1)
 let new:=(e3.powersetCard e4).image (insert label)
 have g2:
   (insert label e3).powersetCard (e4+1)=f2∪new:=by
  simpa [f2,new,Nat.succ_eq_add_one] using (Finset.powersetCard_succ_insert eb e4)
 have h5:Disjoint f2 new:=by
  refine Finset.disjoint_left.mpr ?_
  intro ea ho hn
  obtain ⟨tail,g1,rfl⟩:=Finset.mem_image.mp hn
  have h6:insert label tail⊆e3:=(Finset.mem_powersetCard.mp ho).1
  exact eb (h6 (Finset.mem_insert_self label tail))
 have h3:Set.InjOn (insert label)
   (↑(e3.powersetCard e4):Set (Finset α)):=by
  intro left hl right h7 heq
  have h4:label∉left:=by
   intro f1
   exact eb ((Finset.mem_powersetCard.mp hl).1 f1)
  have h0:label∉right:=by
   intro f1
   exact eb ((Finset.mem_powersetCard.mp h7).1 f1)
  have hh:=congrArg (fun ea:Finset α=>ea.erase label) heq
  simpa [Finset.erase_insert h4,Finset.erase_insert h0] using hh
 rw [aG,g2,Finset.sum_union h5]
 change (∑ea∈f2, ∏prime∈ea,weight prime)+(∑ea∈new, ∏prime∈ea,weight prime)= _
 have hr:
   (∑ea∈new, ∏prime∈ea,weight prime)=weight label* ∑tail∈e3.powersetCard e4, ∏prime∈tail,weight prime:=by
  dsimp [new]
  rw [Finset.sum_image h3]
  calc
   (∑tail∈e3.powersetCard e4, ∏prime∈insert label tail,weight prime)= ∑tail∈e3.powersetCard e4,weight label* ∏prime∈tail,weight prime:=by
    apply Finset.sum_congr rfl
    intro tail g1
    rw [Finset.prod_insert]
    intro f1
    exact eb ((Finset.mem_powersetCard.mp g1).1 f1)
   _=weight label* ∑tail∈e3.powersetCard e4, ∏prime∈tail,weight prime:=by
    rw [Finset.mul_sum]
 rw [hr]
 rfl
theorem my
  (weight:α->NNReal):
  ∀e4 e3,aG weight e4 e3≤
    (∑label∈e4,weight label)^e3:=by
 intro e4
 induction e4 using Finset.induction_on with
 | empty=>
   intro e3
   cases e3 with
   | zero=>simp [aG]
   | succ e3=>
     have g1:(∅ :Finset α).powersetCard (e3+1)= ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simp)
     rw [aG,g1]
     simp
 | @insert label e4 hfresh ih=>
   intro e3
   cases e3 with
   | zero=>simp [aG]
   | succ e3=>
     let total:NNReal:= ∑other∈e4,weight other
     have g2:0≤total:=bot_le
     have h0:=ih (e3+1)
     have eb:=ih e3
     have f2:
       weight label*aG weight e4 e3≤
        weight label*total^e3:=
      mul_le_mul_of_nonneg_left eb (by positivity)
     have f1:
       total^(e3+1)+weight label*total^e3≤
        total^(e3+1)+(((e3+1:Nat):NNReal)*total^e3)*weight label:=by
      have h3:
        weight label*total^e3≤
         ((e3+1:Nat):NNReal)*total^e3*weight label:=by
       calc
       weight label*total^e3=1*(total^e3*weight label):=by ring
       _≤((e3+1:Nat):NNReal)*(total^e3*weight label):=by
        apply mul_le_mul_of_nonneg_right
        ·exact_mod_cast (Nat.succ_le_succ (Nat.zero_le e3))
        ·exact bot_le
       _=((e3+1:Nat):NNReal)*total^e3*weight label:=by ring
      simpa [add_comm] using add_le_add_left h3 (total^(e3+1))
     have ea:
       total^(e3+1)+(((e3+1:Nat):NNReal)*total^e3)*weight label≤
        (total+weight label)^(e3+1):=by
      simpa using pow_add_mul_le_add_pow g2
       (by positivity:0≤2*total+weight label) (e3+1)
     calc
      aG weight (insert label e4)
        (e3+1)=
       aG weight e4 (e3+1)+weight label*aG weight e4 e3:=by
       rw [fC weight hfresh e3]
      _≤total^(e3+1)+weight label*total^e3:=add_le_add h0 f2
      _≤total^(e3+1)+(((e3+1:Nat):NNReal)*total^e3)*weight label:=f1
      _≤(total+weight label)^(e3+1):=ea
      _=(∑other∈insert label e4,weight other)^
        (e3+1):=by
       rw [Finset.sum_insert hfresh]
       dsimp [total]
       rw [add_comm]
theorem gS
  (weight:α->NNReal):
  ∀e4 e3,(e3.factorial:NNReal)*aG weight e4 e3≤
    (∑label∈e4,weight label)^e3:=by
 intro e4
 induction e4 using Finset.induction_on with
 | empty=>
   intro e3
   cases e3 with
   | zero=>simp [aG]
   | succ e3=>
     have f2:(∅ :Finset α).powersetCard (e3+1)= ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simp)
     rw [aG,f2]
     simp
 | @insert label e4 hfresh inductionHypothesis=>
   intro e3
   cases e3 with
   | zero=>simp [aG]
   | succ e3=>
     let total:NNReal:= ∑other∈e4,weight other
     have g1:=inductionHypothesis (e3+1)
     have eb:=inductionHypothesis e3
     have f1:
       (((e3+1:Nat):NNReal)*weight label)*((e3.factorial:NNReal)*aG weight e4 e3)≤
        (((e3+1:Nat):NNReal)*weight label)*total^e3:=
      mul_le_mul_of_nonneg_left eb (by positivity)
     have ea:
       total^(e3+1)+(((e3+1:Nat):NNReal)*total^e3)*weight label≤
        (total+weight label)^(e3+1):=by
      simpa using pow_add_mul_le_add_pow (show 0≤total from bot_le)
       (show 0≤2*total+weight label from bot_le) (e3+1)
     calc
      (((e3+1).factorial:Nat):NNReal)*aG weight (insert label e4)
         (e3+1)=
       (((e3+1).factorial:Nat):NNReal)*(aG weight e4 (e3+1)+weight label*aG weight e4 e3):=by
       rw [fC weight hfresh e3]
      _=(((e3+1).factorial:Nat):NNReal)*aG weight e4 (e3+1)+(((e3+1:Nat):NNReal)*weight label)*((e3.factorial:NNReal)*aG weight e4 e3):=by
       rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
       ring
      _≤total^(e3+1)+(((e3+1:Nat):NNReal)*weight label)*total^e3:=add_le_add g1 f1
      _=total^(e3+1)+(((e3+1:Nat):NNReal)*total^e3)*weight label:=by ring
      _≤(total+weight label)^(e3+1):=ea
      _=(∑other∈insert label e4,weight other)^
        (e3+1):=by
       rw [Finset.sum_insert hfresh]
       dsimp [total]
       rw [add_comm]
theorem hZ
  (weight:α->NNReal) (e4:Finset α) (e3:Nat):
  aG weight e4 e3≤
   (∑label∈e4,weight label)^e3/(e3.factorial:NNReal):=by
 apply (le_div_iff₀ (by positivity:(0:NNReal)< e3.factorial)).2
 simpa [mul_comm] using
  gS
   weight e4 e3
end DistinctNNActivity
noncomputable section
def ay (M:Real) (k:Nat):Real:=M^k/k.factorial
theorem fU {M:Real} (hM:0≤M) (k:Nat):0≤ ay M k:=by
 unfold ay
 positivity
theorem kw (M:Real) (k:Nat):ay M (k+1)=(M/(k+1:Nat))*ay M k:=by
 unfold ay
 rw [pow_succ,Nat.factorial_succ,Nat.cast_mul]
 push_cast
 field_simp
theorem jp
  {M:Real} (hM:0≤M) (k:Nat) (e3:2*M≤(k+1:Nat)):
  ay M (k+1)≤(1/2:Real)*ay M k:=by
 rw [kw]
 apply mul_le_mul_of_nonneg_right _ (fU hM k)
 rw [div_le_iff₀ (by positivity:(0:Real)<(k+1:Nat))]
 linarith
theorem iJ
  {M:Real} (hM:0≤M) (K j:Nat)
  (e3:2*M≤(K+1:Nat)):
  ay M (K+j)≤
   ay M K*(1/2:Real)^j:=by
 induction j with
 | zero=>simp
 | succ j ih=>
   have e4:((K+1:Nat):Real)≤(K+j+1:Nat):=by
    exact_mod_cast (show K+1≤K+j+1 by omega)
   have eb:=jp hM (K+j)
    (e3.trans e4)
   have ea:=mul_le_mul_of_nonneg_left ih (by norm_num:(0:Real)≤1/2)
   simp only [Nat.add_succ,pow_succ]
   nlinarith
theorem jA
  {M:Real} (hM:0≤M) (K upper:Nat)
  (e3:2*M≤(K+1:Nat)):
  (∑k∈Finset.Ico K upper,ay M k)≤
   2*ay M K:=by
 rw [Finset.sum_Ico_eq_sum_range]
 have e4:(∑j∈Finset.range (upper-K),(1/2:Real)^j)≤2:=by
  have h:=geom_sum_Ico_le_of_lt_one (x:=(1/2:Real))
   (m:=0) (n:=upper-K) (by norm_num) (by norm_num)
  norm_num at h
  simpa using h
 calc
  (∑j∈Finset.range (upper-K),ay M (K+j))≤
    ∑j∈Finset.range (upper-K),ay M K*(1/2:Real)^j:=
   Finset.sum_le_sum (fun j _hj=>
    iJ hM K j e3)
  _=ay M K* ∑j∈Finset.range (upper-K),(1/2:Real)^j:=by rw [Finset.mul_sum]
  _≤ ay M K*2:=mul_le_mul_of_nonneg_left e4 (fU hM K)
  _=2*ay M K:=by ring
theorem jO
  (d lower upper:Nat) (ea:lower≤upper):
  ((Finset.Ioc lower upper).filter fun value=>d∣value).card=
   upper/d-lower/d:=by
 have eb:
   ((Finset.Ioc lower upper).filter fun value=>d∣value)=
    ((Finset.Ioc 0 upper).filter fun value=>d∣value)\
     ((Finset.Ioc 0 lower).filter fun value=>d∣value):=by
  ext value
  simp
  omega
 have e4:
   ((Finset.Ioc 0 lower).filter fun value=>d∣value)⊆
    ((Finset.Ioc 0 upper).filter fun value=>d∣value):=by
  intro value e3
  simp only [Finset.mem_filter,Finset.mem_Ioc] at e3⊢
  exact ⟨⟨e3.1.1,e3.1.2.trans ea⟩,e3.2⟩
 rw [eb,Finset.card_sdiff_of_subset e4,Nat.Ioc_filter_dvd_card_eq_div,Nat.Ioc_filter_dvd_card_eq_div]
theorem kN (lower length d:Nat) (hd:d≠0):
  |((((lower+length)/d-lower/d:Nat)):Real)-(length:Real)/d| ≤1:=by
 have eb:lower/d≤(lower+length)/d:=Nat.div_le_div_right (by omega)
 rw [Nat.cast_sub eb]
 have f1:((lower/d:Nat):Real)≤(lower:Real)/d:=Nat.cast_div_le
 have f2:(lower:Real)/d<((lower/d:Nat):Real)+1:=by
  have h:=Nat.lt_floor_add_one ((lower:Real)/d)
  rw [Nat.floor_div_eq_div] at h
  exact h
 have e3:((((lower+length)/d:Nat):Real))≤
   ((lower+length:Nat):Real)/d:=Nat.cast_div_le
 have e4:((lower+length:Nat):Real)/d<
   (((lower+length)/d:Nat):Real)+1:=by
  have h:=Nat.lt_floor_add_one (((lower+length:Nat):Real)/d)
  rw [Nat.floor_div_eq_div] at h
  exact h
 have ea:((lower+length:Nat):Real)/d=(lower:Real)/d+(length:Real)/d:=by
  push_cast
  ring
 rw [abs_le]
 constructor<;>rw [ea] at e3 e4<;>linarith
end
end o
end E1212Base
section AlgebraicCorridorBonferroni
namespace o
noncomputable section
open scoped BigOperators
def cf (m r:ℕ):ℤ:= ∑k∈Finset.range (min (2*r+1) (m+1)),(-1:ℤ)^k*m.choose k
theorem ic (m r:ℕ):(if m=0 then 1 else 0)≤cf m r:=by
 by_cases hm:m<2*r+1
 ·have e3:min (2*r+1) (m+1)=m+1:=min_eq_right (by omega)
  rw [cf,e3,Int.alternating_sum_range_choose]
 ·have f1:2*r+1≤ m:=by omega
  have f2:0< m:=by omega
  let t:=2*r
  have ea:t+1=2*r+1:=by rfl
  have e4:Even t:=by
   refine ⟨r, ?_⟩
   dsimp [t]
   omega
  have eb:m=(m-1)+1:=by omega
  have e3:min (2*r+1) (m+1)=2*r+1:=
   min_eq_left (by omega)
  rw [cf,e3,<-ea,eb,Int.alternating_sum_range_choose_eq_choose,e4.neg_one_pow]
  simp
theorem jK (m r:ℕ):(∑k∈Finset.range (m+1),m.choose k•
    (if k<2*r+1 then (-1:ℤ)^k else 0))=
   cf m r:=by
 simp only [nsmul_eq_mul',ite_mul,zero_mul]
 rw [<-Finset.sum_filter]
 have e3:
   (Finset.range (m+1)).filter (fun k=>k<2*r+1)=
    Finset.range (min (2*r+1) (m+1)):=by
  ext k
  simp [and_comm]
 rw [e3]
 unfold cf
 apply Finset.sum_congr rfl
 intro k hk
 ring
def b9
  {α:Type*} [DecidableEq α] (factors:Finset α) (r:ℕ):Finset (Finset α):=
 factors.powerset.filter fun subset=>subset.card<2*r+1
theorem iG
  {α:Type*} [DecidableEq α] (factors:Finset α) (r:ℕ):
  (∑subset∈b9 factors r,(-1:ℤ)^subset.card)=cf factors.card r:=by
 unfold b9
 rw [Finset.sum_filter]
 calc
  (∑subset∈factors.powerset,if subset.card<2*r+1 then (-1:ℤ)^subset.card else 0)= ∑k∈Finset.range (factors.card+1),factors.card.choose k•
     (if k<2*r+1 then (-1:ℤ)^k else 0):=by
   exact Finset.sum_powerset_apply_card
    (fun k=>if k<2*r+1 then (-1:ℤ)^k else 0)
  _= _:=jK _ _
def cA (Q:Finset ℕ) (n:ℕ):Prop:= ∀q∈Q, ¬q∣n
noncomputable def bJ (Q:Finset ℕ) (n:ℕ):Finset ℕ:=Q.filter (fun q=>q∣n)
def bH (Q:Finset ℕ) (r n:ℕ):ℤ:=bR (bJ Q n).card r
def bI (Q:Finset ℕ) (r n:ℕ):ℤ:=cf (bJ Q n).card r
noncomputable def cB (Q:Finset ℕ) (n:ℕ):ℤ:=by
 classical
 exact if cA Q n then 1 else 0
theorem fm
  (Q:Finset ℕ) (n:ℕ):
  (bJ Q n).card=0↔cA Q n:=by
 classical
 rw [Finset.card_eq_zero]
 simp [bJ,cA]
theorem ik
  (Q:Finset ℕ) (r n:ℕ):
  bH Q r n≤
   cB Q n:=by
 classical
 unfold cB
 unfold bH
 rw [<-fm]
 have e3:=io
  (bJ Q n).card r
 by_cases hzero:(bJ Q n).card=0
 ·simpa [hzero] using e3
 ·simpa [hzero] using e3
theorem i8
  (Q:Finset ℕ) (r n:ℕ):
  cB Q n≤
   bI Q r n:=by
 classical
 unfold cB
 unfold bI
 rw [<-fm]
 have e3:=ic
  (bJ Q n).card r
 by_cases hzero:(bJ Q n).card=0
 ·simpa [hzero] using e3
 ·simpa [hzero] using e3
noncomputable def b5 (lower T:ℕ):Finset ℕ:=(Finset.range T).image (fun i=>lower+i)
noncomputable def aE
  (Q:Finset ℕ) (lower T:ℕ):Finset ℕ:=by
 classical
 exact (b5 lower T).filter (cA Q)
theorem hO
  (Q:Finset ℕ) (r lower T:ℕ):
  (∑n∈b5 lower T,bH Q r n)≤
   (aE Q lower T).card:=by
 classical
 rw [aE,Finset.card_filter,Nat.cast_sum]
 apply Finset.sum_le_sum
 intro n hn
 simpa [cB] using ik Q r n
theorem h9
  (Q:Finset ℕ) (r lower T:ℕ):
  ((aE Q lower T).card:ℤ)≤
   ∑n∈b5 lower T,bI Q r n:=by
 classical
 rw [aE,Finset.card_filter,Nat.cast_sum]
 apply Finset.sum_le_sum
 intro n hn
 simpa [cB] using i8 Q r n
def cC (subset:Finset ℕ) (n:ℕ):Prop:= ∀q∈subset,q∣n
noncomputable def eo
  (Q:Finset ℕ) (r n:ℕ):Finset (Finset ℕ):=by
 classical
 exact (aQ Q r).filter (fun subset=>
  cC subset n)
noncomputable def ed
  (Q:Finset ℕ) (r n:ℕ):Finset (Finset ℕ):=by
 classical
 exact (b9 Q r).filter (fun subset=>
  cC subset n)
theorem j4
  (Q:Finset ℕ) (r n:ℕ):
  eo Q r n=aQ (bJ Q n) r:=by
 classical
 ext subset
 constructor
 ·intro h
  obtain ⟨h1,hdiv⟩:=Finset.mem_filter.mp h
  obtain ⟨hpow,e4⟩:=Finset.mem_filter.mp h1
  have e3:=Finset.mem_powerset.mp hpow
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,e4⟩
  intro q hq
  exact Finset.mem_filter.mpr ⟨e3 hq,hdiv q hq⟩
 ·intro h
  obtain ⟨hpow,e4⟩:=Finset.mem_filter.mp h
  have e3:=Finset.mem_powerset.mp hpow
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,e4⟩, ?_⟩
  ·intro q hq
   exact (Finset.mem_filter.mp (e3 hq)).1
  ·intro q hq
   exact (Finset.mem_filter.mp (e3 hq)).2
theorem iE
  (Q:Finset ℕ) (r n:ℕ):
  ed Q r n=b9 (bJ Q n) r:=by
 classical
 ext subset
 constructor
 ·intro h
  obtain ⟨h1,hdiv⟩:=Finset.mem_filter.mp h
  obtain ⟨hpow,e4⟩:=Finset.mem_filter.mp h1
  have e3:=Finset.mem_powerset.mp hpow
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,e4⟩
  intro q hq
  exact Finset.mem_filter.mpr ⟨e3 hq,hdiv q hq⟩
 ·intro h
  obtain ⟨hpow,e4⟩:=Finset.mem_filter.mp h
  have e3:=Finset.mem_powerset.mp hpow
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,e4⟩, ?_⟩
  ·intro q hq
   exact (Finset.mem_filter.mp (e3 hq)).1
  ·intro q hq
   exact (Finset.mem_filter.mp (e3 hq)).2
theorem i4
  (Q:Finset ℕ) (r n:ℕ):
  bH Q r n= ∑subset∈eo Q r n,(-1:ℤ)^subset.card:=by
 unfold bH
 rw [j4,h8]
theorem i7
  (Q:Finset ℕ) (r n:ℕ):
  bI Q r n= ∑subset∈ed Q r n,(-1:ℤ)^subset.card:=by
 unfold bI
 rw [iE,iG]
noncomputable def bz
  (subset:Finset ℕ) (lower T:ℕ):ℕ:=by
 classical
 exact ((b5 lower T).filter (cC subset)).card
theorem gL
  (Q:Finset ℕ) (r lower T:ℕ):
  (∑n∈b5 lower T,bH Q r n)= ∑subset∈aQ Q r,(-1:ℤ)^subset.card*bz subset lower T:=by
 classical
 simp_rw [i4,eo,Finset.sum_filter]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro subset e3
 unfold bz
 rw [Finset.card_filter,Nat.cast_sum,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro n hn
 by_cases hdiv:cC subset n
 ·simp [hdiv]
 ·simp [hdiv]
theorem gM
  (Q:Finset ℕ) (r lower T:ℕ):
  (∑n∈b5 lower T,bI Q r n)= ∑subset∈b9 Q r,(-1:ℤ)^subset.card*bz subset lower T:=by
 classical
 simp_rw [i7,ed,Finset.sum_filter]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro subset e3
 unfold bz
 rw [Finset.card_filter,Nat.cast_sum,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro n hn
 by_cases hdiv:cC subset n
 ·simp [hdiv]
 ·simp [hdiv]
theorem jg
  {Q subset:Finset ℕ} (e3:subset⊆Q)
  (e4: ∀q∈Q,q.Prime) (n:ℕ):
  cC subset n↔(∏q∈subset,q)∣n:=by
 classical
 constructor
 ·intro hdiv
  induction subset using Finset.induction_on with
  | empty=>simp
  | @insert p subset hpnot ih=>
    rw [Finset.prod_insert hpnot]
    have g2:p∈Q:=e3 (Finset.mem_insert_self p subset)
    have ea:subset⊆Q:=fun q hq=>e3 (Finset.mem_insert_of_mem hq)
    have eb:=e4 p g2
    have g1:Nat.Coprime p (∏q∈subset,q):=by
     rw [Nat.coprime_prod_right_iff]
     intro q hq
     have f1:=e4 q (ea hq)
     apply (Nat.coprime_primes eb f1).2
     intro hpq
     apply hpnot
     simpa [hpq] using hq
    apply g1.mul_dvd_of_dvd_of_dvd
    ·exact hdiv p (Finset.mem_insert_self _ _)
    ·apply ih ea
     intro q hq
     exact hdiv q (Finset.mem_insert_of_mem hq)
 ·intro f2 q hq
  exact (Finset.dvd_prod_of_mem (fun x=>x) hq).trans f2
theorem kG (lower T:ℕ):b5 lower T=Finset.Ico lower (lower+T):=by
 classical
 ext n
 simp only [b5,Finset.mem_image,Finset.mem_range,Finset.mem_Ico]
 constructor
 ·rintro ⟨i,hi,rfl⟩
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hi _⟩
 ·rintro ⟨e3,e4⟩
  exact ⟨n-lower,by omega,by omega⟩
theorem jh
  {Q subset:Finset ℕ} (e3:subset⊆Q)
  (e4: ∀q∈Q,q.Prime) (lower T:ℕ):
  bz subset lower T=((Finset.Ico lower (lower+T)).filter
    (fun n=>(∏q∈subset,q)∣n)).card:=by
 classical
 unfold bz
 rw [kG]
 apply congrArg Finset.card
 ext n
 simp only [Finset.mem_filter]
 exact and_congr_right (fun _=>jg e3 e4 n)
theorem fJ
  {Q subset:Finset ℕ} (e4:subset⊆Q)
  (ea: ∀q∈Q,q.Prime) {lower:ℕ} (f2:0<lower) (T:ℕ):
  |(bz subset lower T:ℝ)-(T:ℝ)/((∏q∈subset,q):ℕ)| ≤1:=by
 classical
 let d:ℕ:= ∏q∈subset,q
 let e3:=lower-1
 have hdPos:0<d:=by
  dsimp [d]
  exact Finset.prod_pos fun q hq=>(ea q (e4 hq)).pos
 have hd:d≠0:=hdPos.ne'
 have f1:Finset.Ico lower (lower+T)=
   Finset.Ioc e3 (e3+T):=by
  ext n
  dsimp [e3]
  simp only [Finset.mem_Ico,Finset.mem_Ioc]
  omega
 rw [jh e4 ea,f1,
  jO d e3 (e3+T) (by omega)]
 have eb:=kN e3 T d hd
 dsimp [d] at eb⊢
 exact eb
noncomputable def cj
  (Q:Finset ℕ) (r:ℕ):ℝ:=
 ∑subset∈aQ Q r,(-1:ℝ)^subset.card/(((∏q∈subset,q):ℕ):ℝ)
noncomputable def ce
  (Q:Finset ℕ) (r:ℕ):ℝ:=
 ∑subset∈b9 Q r,(-1:ℝ)^subset.card/(((∏q∈subset,q):ℕ):ℝ)
noncomputable def au (Q:Finset ℕ):ℝ:= ∏q∈Q,(1-(q:ℝ)⁻¹)
theorem fA (Q:Finset ℕ):au Q= ∑subset∈Q.powerset,(-1:ℝ)^subset.card/((∏q∈subset,q):ℕ):=by
 classical
 unfold au
 rw [show (∏q∈Q,(1-(q:ℝ)⁻¹))=
   ∏q∈Q,(1+(-(q:ℝ)⁻¹)) by
    apply Finset.prod_congr rfl
    intro q hq
    ring]
 rw [Finset.prod_one_add]
 apply Finset.sum_congr rfl
 intro subset e3
 rw [Finset.prod_neg]
 simp only [Finset.prod_inv_distrib,Nat.cast_prod]
 ring
noncomputable def bh
  (Q:Finset ℕ) (K:ℕ):Finset (Finset ℕ):=by
 classical
 exact Q.powerset.filter (fun subset=>K≤ subset.card)
noncomputable def bA
  (Q:Finset ℕ) (K:ℕ):ℝ:=
 ∑subset∈bh Q K,(1:ℝ)/(((∏q∈subset,q):ℕ):ℝ)
theorem ij
  (Q:Finset ℕ) (r:ℕ):
  au Q=cj Q r+ ∑subset∈bh Q (2*r),(-1:ℝ)^subset.card/((∏q∈subset,q):ℕ):=by
 classical
 rw [fA]
 unfold cj bh aQ
 have e3:=Finset.sum_filter_add_sum_filter_not Q.powerset
  (fun subset:Finset ℕ=>subset.card<2*r)
  (fun subset=>(-1:ℝ)^subset.card/((∏q∈subset,q):ℕ))
 simpa only [not_lt] using e3.symm
theorem gY
  (Q:Finset ℕ) (r:ℕ):
  au Q=ce Q r+ ∑subset∈bh Q (2*r+1),(-1:ℝ)^subset.card/((∏q∈subset,q):ℕ):=by
 classical
 rw [fA]
 unfold ce bh
  b9
 have e3:=Finset.sum_filter_add_sum_filter_not Q.powerset
  (fun subset:Finset ℕ=>subset.card<2*r+1)
  (fun subset=>(-1:ℝ)^subset.card/((∏q∈subset,q):ℕ))
 simpa only [not_lt] using e3.symm
theorem hU
  (Q:Finset ℕ) (ea: ∀q∈Q,q.Prime) (r:ℕ):
  |au Q-cj Q r| ≤
   bA Q (2*r):=by
 rw [ij,add_sub_cancel_left]
 unfold bA
 calc
  |∑subset∈bh Q (2*r),(-1:ℝ)^subset.card/((∏q∈subset,q):ℕ)| ≤
   ∑subset∈bh Q (2*r),
    |(-1:ℝ)^subset.card/((∏q∈subset,q):ℕ)| :=Finset.abs_sum_le_sum_abs _ _
  _= ∑subset∈bh Q (2*r),(1:ℝ)/(((∏q∈subset,q):ℕ):ℝ):=by
   apply Finset.sum_congr rfl
   intro subset e4
   have eb:subset⊆Q:=by
    exact (Finset.mem_filter.mp e4).1 |>Finset.mem_powerset.mp
   have e3:(0:ℝ)<((∏q∈subset,q):ℕ):=by
    exact_mod_cast Finset.prod_pos (fun q hq=>(ea q (eb hq)).pos)
   rw [abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos e3]
theorem gR
  (Q:Finset ℕ) (ea: ∀q∈Q,q.Prime) (r:ℕ):
  |au Q-ce Q r| ≤
   bA Q (2*r+1):=by
 rw [gY,add_sub_cancel_left]
 unfold bA
 calc
  |∑subset∈bh Q (2*r+1),(-1:ℝ)^subset.card/((∏q∈subset,q):ℕ)| ≤
   ∑subset∈bh Q (2*r+1),
    |(-1:ℝ)^subset.card/((∏q∈subset,q):ℕ)| :=Finset.abs_sum_le_sum_abs _ _
  _= ∑subset∈bh Q (2*r+1),(1:ℝ)/(((∏q∈subset,q):ℕ):ℝ):=by
   apply Finset.sum_congr rfl
   intro subset e4
   have eb:subset⊆Q:=by
    exact (Finset.mem_filter.mp e4).1 |>Finset.mem_powerset.mp
   have e3:(0:ℝ)<((∏q∈subset,q):ℕ):=by
    exact_mod_cast Finset.prod_pos (fun q hq=>(ea q (eb hq)).pos)
   rw [abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos e3]
theorem it
  (Q:Finset ℕ) (f1: ∀q∈Q,q.Prime)
  (r:ℕ) {lower:ℕ} (eb:0<lower) (T:ℕ):
  (T:ℝ)*cj Q r-(aQ Q r).card≤
   ((∑n∈b5 lower T,bH Q r n:ℤ):ℝ):=by
 classical
 have hsum:=gL Q r lower T
 have ea:=congrArg (fun z:ℤ=>(z:ℝ)) hsum
 push_cast at ea
 have hcast:((∑n∈b5 lower T,bH Q r n:ℤ):ℝ)=
   ∑n∈b5 lower T,(bH Q r n:ℝ):=by push_cast;rfl
 rw [hcast,ea]
 have h0: ∀subset∈aQ Q r,
   (-1:ℝ)^subset.card*((T:ℝ)/((∏q∈subset,q):ℕ))-1≤
    (-1:ℝ)^subset.card*bz subset lower T:=by
  intro subset e3
  have g2:subset⊆Q:=by
   exact (Finset.mem_filter.mp e3).1 |>Finset.mem_powerset.mp
  have e4:=fJ g2 f1 eb T
  rw [abs_le] at e4
  rcases Nat.even_or_odd subset.card with f2 | h3
  ·rw [f2.neg_one_pow]
   norm_num at e4⊢
   linarith
  ·rw [h3.neg_one_pow]
   norm_num at e4⊢
   linarith
 calc
  (T:ℝ)*cj Q r-(aQ Q r).card= ∑subset∈aQ Q r,((-1:ℝ)^subset.card*((T:ℝ)/((∏q∈subset,q):ℕ))-1):=by
   unfold cj
   rw [Finset.mul_sum]
   have g1:((aQ Q r).card:ℝ)=
     ∑ _subset∈aQ Q r,(1:ℝ):=by simp
   rw [g1,<-Finset.sum_sub_distrib]
   push_cast
   apply Finset.sum_congr rfl
   intro subset e3
   ring
  _≤ ∑subset∈aQ Q r,(-1:ℝ)^subset.card*bz subset lower T:=by
   apply Finset.sum_le_sum
   intro subset e3
   exact h0 subset e3
theorem iu
  (Q:Finset ℕ) (f1: ∀q∈Q,q.Prime)
  (r:ℕ) {lower:ℕ} (eb:0<lower) (T:ℕ):
  ((∑n∈b5 lower T,bI Q r n:ℤ):ℝ)≤
   (T:ℝ)*ce Q r+(b9 Q r).card:=by
 classical
 have hsum:=gM Q r lower T
 have ea:=congrArg (fun z:ℤ=>(z:ℝ)) hsum
 push_cast at ea
 have hcast:((∑n∈b5 lower T,bI Q r n:ℤ):ℝ)=
   ∑n∈b5 lower T,(bI Q r n:ℝ):=by push_cast;rfl
 rw [hcast,ea]
 have h0: ∀subset∈b9 Q r,
   (-1:ℝ)^subset.card*bz subset lower T≤
    (-1:ℝ)^subset.card*((T:ℝ)/((∏q∈subset,q):ℕ))+1:=by
  intro subset e3
  have g2:subset⊆Q:=by
   exact (Finset.mem_filter.mp e3).1 |>Finset.mem_powerset.mp
  have e4:=fJ g2 f1 eb T
  rw [abs_le] at e4
  rcases Nat.even_or_odd subset.card with f2 | h3
  ·rw [f2.neg_one_pow]
   norm_num at e4⊢
   linarith
  ·rw [h3.neg_one_pow]
   norm_num at e4⊢
   linarith
 calc
  (∑subset∈b9 Q r,(-1:ℝ)^subset.card*bz subset lower T)≤
   ∑subset∈b9 Q r,((-1:ℝ)^subset.card*((T:ℝ)/((∏q∈subset,q):ℕ))+1):=by
   apply Finset.sum_le_sum
   intro subset e3
   exact h0 subset e3
  _=(T:ℝ)*ce Q r+(b9 Q r).card:=by
   unfold ce
   rw [Finset.mul_sum]
   have g1:((b9 Q r).card:ℝ)=
     ∑ _subset∈b9 Q r,(1:ℝ):=by simp
   rw [g1,<-Finset.sum_add_distrib]
   push_cast
   apply Finset.sum_congr rfl
   intro subset e3
   ring
end
end o
end AlgebraicCorridorBonferroni
section AlgebraicCorridorBonferroniTail
namespace o
noncomputable section
open scoped BigOperators NNReal
noncomputable def d7 (Q:Finset ℕ) (k:ℕ):ℝ:= ∑subset∈Q.powersetCard k,(1:ℝ)/(((∏q∈subset,q):ℕ):ℝ)
noncomputable def ad (Q:Finset ℕ):ℝ:= ∑q∈Q,(q:ℝ)⁻¹
theorem mB
  (Q:Finset ℕ) {K L:ℕ} (e4:K≤L):
  bA Q L≤bA Q K:=by
 classical
 unfold bA bh
 apply Finset.sum_le_sum_of_subset_of_nonneg
 ·intro subset e3
  rw [Finset.mem_filter] at e3⊢
  exact ⟨e3.1,e4.trans e3.2⟩
 ·intro subset e3 hnot
  positivity
theorem il
  (Q:Finset ℕ) (K:ℕ):
  bA Q K= ∑k∈Finset.Ico K (Q.card+1),d7 Q k:=by
 classical
 unfold bA
 let tail:=bh Q K
 have f1: ∀subset∈tail,
   subset.card∈Finset.Ico K (Q.card+1):=by
  intro subset ea
  have hs:=Finset.mem_filter.mp ea
  have f2:=Finset.mem_powerset.mp hs.1
  exact Finset.mem_Ico.mpr ⟨hs.2,Nat.lt_succ_of_le (Finset.card_le_card f2)⟩
 have eb:=Finset.sum_fiberwise_of_maps_to f1
  (fun subset:Finset ℕ=>
   (1:ℝ)/(((∏q∈subset,q):ℕ):ℝ))
 rw [<-eb]
 apply Finset.sum_congr rfl
 intro k hk
 unfold d7
 apply Finset.sum_congr
 ·ext subset
  simp only [tail,bh,Finset.mem_filter,Finset.mem_powerset,Finset.mem_powersetCard]
  constructor
  ·rintro ⟨⟨e4,hK⟩,e3⟩
   exact ⟨e4,e3⟩
  ·rintro ⟨e4,e3⟩
   have g1:=(Finset.mem_Ico.mp hk).1
   exact ⟨⟨e4,by omega⟩,e3⟩
 ·intro subset ea
  rfl
noncomputable def ci (q:ℕ):NNReal:=(q:NNReal)⁻¹
theorem iF
  (Q:Finset ℕ) (k:ℕ):
  d7 Q k≤
   ad Q^k/(k.factorial:ℝ):=by
 have ea:=hZ
  ci Q k
 have e4:(aG ci Q k:ℝ)=
   d7 Q k:=by
  unfold d7 aG ci
  push_cast
  apply Finset.sum_congr rfl
  intro subset eb
  rw [Finset.prod_inv_distrib]
  rw [one_div]
 have hsum:((∑label∈Q,ci label:NNReal):ℝ)=
   ad Q:=by
  unfold ad ci
  simp only [NNReal.coe_sum,NNReal.coe_inv,NNReal.coe_natCast]
 have e3:(aG ci Q k:ℝ)≤
   (((∑label∈Q,ci label)^k/(k.factorial:NNReal):NNReal):ℝ):=by
  exact_mod_cast ea
 rw [e4,NNReal.coe_div,NNReal.coe_pow,hsum,NNReal.coe_natCast] at e3
 exact e3
theorem ir
  (Q:Finset ℕ) (K:ℕ):
  bA Q K≤
   ∑k∈Finset.Ico K (Q.card+1),ay (ad Q) k:=by
 rw [il]
 apply Finset.sum_le_sum
 intro k hk
 exact iF Q k
theorem fv
  (Q:Finset ℕ) (K:ℕ)
  (e3:2*ad Q≤(K+1:ℕ)):
  bA Q K≤
   2*ay (ad Q) K:=by
 have e4:0≤ad Q:=by
  unfold ad
  positivity
 exact (ir Q K).trans
  (jA e4 K (Q.card+1) e3)
end
end o
end AlgebraicCorridorBonferroniTail
section AlgebraicCorridorBonferroniCard
namespace o
noncomputable section
open scoped BigOperators
theorem fY
  {α:Type*} [DecidableEq α] (Q:Finset α) (K:ℕ):
  (Q.powerset.filter fun subset=>subset.card<K).card≤
   K*(Q.card+1)^K:=by
 classical
 rw [Finset.card_filter]
 have e4:=Finset.sum_powerset_apply_card
  (fun k:ℕ=>if k<K then 1 else 0) (x:=Q)
 simp only [nsmul_eq_mul,mul_ite,mul_one,mul_zero] at e4
 rw [e4]
 calc
  (∑k∈Finset.range (Q.card+1),if k<K then Q.card.choose k else 0)≤
   ∑k∈Finset.range (Q.card+1),if k<K then (Q.card+1)^K else 0:=by
   apply Finset.sum_le_sum
   intro k hk
   by_cases e3:k<K
   ·simp only [e3,if_true]
    exact (Nat.choose_le_pow Q.card k).trans
     ((Nat.pow_le_pow_left Q.card.le_succ k).trans
      (Nat.pow_le_pow_right (by omega:0<Q.card+1) e3.le))
   ·simp [e3]
  _=((Finset.range (Q.card+1)).filter fun k=>k<K).card*
    (Q.card+1)^K:=by
   rw [<-Finset.sum_filter]
   simp
  _≤K*(Q.card+1)^K:=by
   apply Nat.mul_le_mul_right
   have ea:((Finset.range (Q.card+1)).filter fun k=>k<K)⊆
     Finset.range K:=by
    intro k hk
    rw [Finset.mem_filter] at hk
    exact Finset.mem_range.mpr hk.2
   simpa using Finset.card_le_card ea
theorem jX (Q:Finset ℕ) (r:ℕ):(aQ Q r).card≤
   (2*r)*(Q.card+1)^(2*r):=by
 exact fY Q (2*r)
theorem iY (Q:Finset ℕ) (r:ℕ):(b9 Q r).card≤
   (2*r+1)*(Q.card+1)^(2*r+1):=by
 exact fY Q (2*r+1)
end
end o
end AlgebraicCorridorBonferroniCard
section E1212Sieve
namespace o
noncomputable section
open scoped BigOperators
theorem gu (Q:Finset ℕ) (hQ: ∀q∈Q,q.Prime) (r:ℕ) {lower:ℕ}
  (e3:0<lower) (T:ℕ)
  (e4:2*ad Q≤((2*r+1:ℕ):ℝ)):
  (T:ℝ)*(au Q-2*ay (ad Q) (2*r))-(((2*r)*(Q.card+1)^(2*r):ℕ):ℝ)≤
   ((aE Q lower T).card:ℝ):=by
 have h1:=it Q hQ r e3 T
 have h2:=hO Q r lower T
 have h3:=hU Q hQ r
 have h4:=fv Q (2*r) e4
 have h5:=jX Q r
 have eb:((∑n∈b5 lower T,bH Q r n:ℤ):ℝ)≤
   ((aE Q lower T).card:ℝ):=by exact_mod_cast h2
 have f2:((aQ Q r).card:ℝ)≤
   (((2*r)*(Q.card+1)^(2*r):ℕ):ℝ):=by exact_mod_cast h5
 have hT:(0:ℝ)≤T:=Nat.cast_nonneg _
 have f1:=(abs_le.mp h3).2
 have ea:(T:ℝ)*(au Q-2*ay (ad Q) (2*r))≤
   (T:ℝ)*cj Q r:=
  mul_le_mul_of_nonneg_left (by linarith) hT
 linarith
theorem gv (Q:Finset ℕ) (hQ: ∀q∈Q,q.Prime) (r:ℕ) {lower:ℕ}
  (e3:0<lower) (T:ℕ)
  (e4:2*ad Q≤((2*r+1+1:ℕ):ℝ)):
  ((aE Q lower T).card:ℝ)≤
   (T:ℝ)*(au Q+2*ay (ad Q) (2*r+1))+
   (((2*r+1)*(Q.card+1)^(2*r+1):ℕ):ℝ):=by
 have h1:=iu Q hQ r e3 T
 have h2:=h9 Q r lower T
 have h3:=gR Q hQ r
 have h4:=fv Q (2*r+1) e4
 have h5:=iY Q r
 have eb:((aE Q lower T).card:ℝ)≤
   ((∑n∈b5 lower T,bI Q r n:ℤ):ℝ):=by
  exact_mod_cast h2
 have f2:((b9 Q r).card:ℝ)≤
   (((2*r+1)*(Q.card+1)^(2*r+1):ℕ):ℝ):=by exact_mod_cast h5
 have hT:(0:ℝ)≤T:=Nat.cast_nonneg _
 have f1:=(abs_le.mp h3).1
 have ea:(T:ℝ)*ce Q r≤
   (T:ℝ)*(au Q+2*ay (ad Q) (2*r+1)):=
  mul_le_mul_of_nonneg_left (by linarith) hT
 linarith
theorem fP (Q1 Q2:Finset ℕ) (lower T M:ℕ)
  (e4: ∀q∈Q2,q.Prime/\q≤M) (hM:M<lower):
  ((aE Q1 lower T).card:ℝ)-((aE Q2 lower T).card:ℝ)≤
   ((((aE Q1 lower T)\
    (aE Q2 lower T))).card:ℝ)/\
  ∀n∈(aE Q1 lower T)\
    (aE Q2 lower T),
   lower≤n/\n<lower+T/\(∀q∈Q1, ¬q∣n)/\ ∃a b:ℕ,1<a/\1<b/\n=a*b:=by
 classical
 constructor
 ·have h:=Finset.le_card_sdiff (aE Q2 lower T)
   (aE Q1 lower T)
  have h':((aE Q1 lower T).card:ℤ)-(aE Q2 lower T).card≤
    ((((aE Q1 lower T)\
     (aE Q2 lower T))).card:ℤ):=by omega
  exact_mod_cast h'
 ·intro n hn
  rw [Finset.mem_sdiff] at hn
  obtain ⟨h1,h2⟩:=hn
  unfold aE at h1 h2
  rw [Finset.mem_filter] at h1
  obtain ⟨hI,ea⟩:=h1
  have e3:lower≤n/\n<lower+T:=by
   unfold b5 at hI
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hI
   have:=Finset.mem_range.mp hi
   omega
  have hnot: ¬cA Q2 n:=by
   intro h
   exact h2 (Finset.mem_filter.mpr ⟨hI,h⟩)
  unfold cA at hnot
  push_neg at hnot
  obtain ⟨q,hq,eb⟩:=hnot
  obtain ⟨f1,f2⟩:=e4 q hq
  obtain ⟨b,rfl⟩:=eb
  refine ⟨e3.1,e3.2,ea,q,b,f1.one_lt, ?_,rfl⟩
  by_contra hb
  push_neg at hb
  interval_cases b
  ·omega
  ·omega
end
end o
end E1212Sieve
section AlgebraicCorridorBandState
namespace o
noncomputable section
def c4 (lower B:ℕ):Finset ℕ:=(Finset.range B).biUnion (fun i=>(lower+i).primeFactors)
theorem fG
  {lower B y p:ℕ} (f1:0<lower)
  (e3:lower≤y) (eb:y<lower+B)
  (hp:p.Prime) (ea:p∣y):
  p∈c4 lower B:=by
 obtain ⟨i,hi⟩:=Nat.exists_eq_add_of_le e3
 have e4:i<B:=by omega
 apply Finset.mem_biUnion.mpr
 refine ⟨i,Finset.mem_range.mpr e4, ?_⟩
 apply Nat.mem_primeFactors.mpr
 refine ⟨hp, ?_, ?_⟩
 ·simpa [hi] using ea
 ·subst y
  omega
theorem mF
  {lower B:ℕ} (ea:0<lower):
  ∀y,lower≤y->y<lower+B-> ∀p,p.Prime->p∣y->p∈c4 lower B:=by
 intro y e3 e4 p hp eb
 exact fG ea e3 e4 hp eb
theorem iV
  {lower B p:ℕ} (hp:p∈c4 lower B):
  p.Prime:=by
 rcases Finset.mem_biUnion.mp hp with ⟨i,hi,e3⟩
 exact Nat.prime_of_mem_primeFactors e3
theorem mx
  {lower B p:ℕ} (hp:p∈c4 lower B):
  ∃i,i<B/\p∣lower+i:=by
 rcases Finset.mem_biUnion.mp hp with ⟨i,hi,e3⟩
 exact ⟨i,Finset.mem_range.mp hi,Nat.dvd_of_mem_primeFactors e3⟩
end
end o
end AlgebraicCorridorBandState
section E1212Window
namespace o
noncomputable section
open scoped BigOperators
theorem jy (Q1 Q2:Finset ℕ) (h3: ∀q∈Q1,q.Prime)
  (e3: ∀q∈Q2,q.Prime) (M s T r:ℕ) (ea: ∀q∈Q2,q≤M) (h0:M<s)
  (h1:2*ad Q1≤((2*r+1:ℕ):ℝ))
  (h2:2*ad Q2≤((2*r+1+1:ℕ):ℝ))
  (h6:(T:ℝ)*(au Q2+2*ay (ad Q2) (2*r+1))+(((2*r+1)*(Q2.card+1)^(2*r+1):ℕ):ℝ)<(T:ℝ)*(au Q1-2*ay (ad Q1) (2*r))-(((2*r)*(Q1.card+1)^(2*r):ℕ):ℝ)):
  ∃n,s≤n/\n<s+T/\(∀q∈Q1, ¬q∣n)/\ ∃a b:ℕ,1<a/\1<b/\n=a*b:=by
 classical
 have hs:0<s:=by omega
 have hl:=gu Q1 h3 r hs T h1
 have hu:=gv Q2 e3 r hs T h2
 obtain ⟨h5,eb⟩:=fP Q1 Q2 s T M
  (fun q hq=>⟨e3 q hq,ea q hq⟩) h0
 have e4:(0:ℝ)<((((aE Q1 s T)\
   (aE Q2 s T))).card:ℝ):=by linarith
 have h4:((aE Q1 s T)\
   (aE Q2 s T)).Nonempty:=by
  rw [<-Finset.card_pos]
  exact_mod_cast e4
 obtain ⟨n,hn⟩:=h4
 obtain ⟨f1,f2,g1,g2⟩:=eb n hn
 exact ⟨n,f1,f2,g1,g2⟩
theorem kU (E:Finset ℕ) (hE: ∀q∈E,1≤q):1-ad E≤au E:=by
 classical
 induction E using Finset.induction_on with
 | empty=>simp [ad,au]
 | @insert a E ha ih=>
  have ea:=ih (fun q hq=>hE q (Finset.mem_insert_of_mem hq))
  have e4:(1:ℝ)≤a:=by exact_mod_cast hE a (Finset.mem_insert_self a E)
  have hinv:(a:ℝ)⁻¹≤1:=inv_le_one_of_one_le₀ e4
  have e3:0≤(a:ℝ)⁻¹:=inv_nonneg.mpr (by linarith)
  have hS:0≤ad E:=by
   unfold ad
   exact Finset.sum_nonneg fun q _=>inv_nonneg.mpr (Nat.cast_nonneg q)
  unfold ad au at*
  rw [Finset.sum_insert ha,Finset.prod_insert ha]
  have hmul:=mul_le_mul_of_nonneg_left ea (sub_nonneg.mpr hinv)
  nlinarith [mul_nonneg e3 hS]
theorem lI (P E:Finset ℕ) (h:Disjoint P E):au (P∪E)=au P*au E:=by
 unfold au
 exact Finset.prod_union h
theorem lO (P E:Finset ℕ) (h:Disjoint P E):ad (P∪E)=ad P+ad E:=by
 unfold ad
 exact Finset.sum_union h
theorem ln (E:Finset ℕ) (w:ℕ) (hw:0<w) (hE: ∀q∈E,w≤q):ad E≤E.card/(w:ℝ):=by
 unfold ad
 have e3:(0:ℝ)<w:=by exact_mod_cast hw
 calc ∑q∈E,(q:ℝ)⁻¹≤ ∑ _q∈E,(w:ℝ)⁻¹:=by
       apply Finset.sum_le_sum
       intro q hq
       have:(w:ℝ)≤q:=by exact_mod_cast hE q hq
       exact inv_anti₀ e3 this
  _=E.card/(w:ℝ):=by rw [Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]
theorem dn (E:Finset ℕ):0≤ad E:=by
 unfold ad
 exact Finset.sum_nonneg fun q _=>inv_nonneg.mpr (Nat.cast_nonneg q)
theorem dC {S:ℝ} (hS:0≤S) (k:ℕ) (hk:2*Real.exp 1*S≤k):ay S k≤(1/2:ℝ)^k:=by
 unfold ay
 rcases Nat.eq_zero_or_pos k with rfl | e4
 ·simp
 have eb:(0:ℝ)<k:=by exact_mod_cast e4
 have g1:=Stirling.le_factorial_stirling k
 have f1:(1:ℝ)≤ √(2*Real.pi*k):=by
  rw [Real.one_le_sqrt]
  have:(1:ℝ)≤k:=by exact_mod_cast e4
  nlinarith [Real.pi_gt_three]
 have he:0<Real.exp 1:=Real.exp_pos 1
 have e3:0<(k:ℝ)/Real.exp 1:=div_pos eb he
 have ea:((k:ℝ)/Real.exp 1)^k≤(k.factorial:ℝ):=by
  have hp:0≤((k:ℝ)/Real.exp 1)^k:=by positivity
  nlinarith
 have f2:S≤(1/2)*((k:ℝ)/Real.exp 1):=by
  rw [mul_div_assoc',le_div_iff₀ he]
  linarith
 calc S^k/(k.factorial:ℝ)≤S^k/((k:ℝ)/Real.exp 1)^k:=div_le_div_of_nonneg_left (pow_nonneg hS k) (pow_pos e3 k) ea
  _≤((1/2)*((k:ℝ)/Real.exp 1))^k/((k:ℝ)/Real.exp 1)^k:=by
       gcongr
  _=(1/2:ℝ)^k:=by
       rw [mul_pow,mul_div_assoc,div_self (pow_pos e3 k).ne',mul_one]
theorem kz (m:ℕ) (hm:m≠0):m.primeFactors.card≤Nat.log 2 m:=by
 apply Nat.le_log_of_pow_le (by norm_num)
 calc 2^m.primeFactors.card≤ ∏p∈m.primeFactors,p:=
    Finset.pow_card_le_prod _ _ _ (fun p hp=>(Nat.prime_of_mem_primeFactors hp).two_le)
  _≤ m:=Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)
theorem ky (lower B M:ℕ) (e3:0<lower)
  (hM:lower+B≤M+1):
  (c4 lower B).card≤B*Nat.log 2 M:=by
 unfold c4
 calc ((Finset.range B).biUnion fun i=>(lower+i).primeFactors).card
    ≤ ∑i∈Finset.range B,(lower+i).primeFactors.card:=Finset.card_biUnion_le
  _≤ ∑ _i∈Finset.range B,Nat.log 2 M:=by
       apply Finset.sum_le_sum
       intro i hi
       have e4:=Finset.mem_range.mp hi
       exact (kz _ (by omega)).trans (Nat.log_mono_right (by omega))
  _=B*Nat.log 2 M:=by rw [Finset.sum_const,Finset.card_range,smul_eq_mul]
end
end o
end E1212Window
section AlgebraicCorridorMonomials
namespace o
noncomputable section
open scoped BigOperators
def aN (d:ℕ):Finset (Fin 2→₀ ℕ):=(Finset.range (d+1)).biUnion fun n=>(Finset.univ:Finset (Fin 2)).finsuppAntidiag n
theorem cz {d:ℕ} {e:Fin 2→₀ ℕ}:e∈aN d↔e.sum (fun _ n=>n)≤d:=by
 simp only [aN,Finset.mem_biUnion,Finset.mem_range,Finset.mem_finsuppAntidiag',Finset.subset_univ,and_true]
 constructor
 ·rintro ⟨n,hn,he⟩
  omega
 ·intro he
  exact ⟨e.sum (fun _ n=>n),by omega,rfl⟩
theorem cw (d:ℕ):(aN d).card=(d+2).choose 2:=by
 have e3:(Finset.range (d+1):Set ℕ).PairwiseDisjoint
   (fun n=>(Finset.univ:Finset (Fin 2)).finsuppAntidiag n):=by
  intro a _ b _ hab
  apply Finset.disjoint_left.mpr
  intro e e4 ea
  exact hab ((Finset.mem_finsuppAntidiag.mp e4).1.symm.trans
   (Finset.mem_finsuppAntidiag.mp ea).1)
 calc
  (aN d).card= ∑n∈Finset.range (d+1),((Finset.univ:Finset (Fin 2)).finsuppAntidiag n).card:=Finset.card_biUnion e3
  _= ∑n∈Finset.range (d+1),(2:ℕ).multichoose n:=by
   apply Finset.sum_congr rfl
   intro n _
   simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_finsuppAntidiag_nat_eq_multichoose (s:=(Finset.univ:Finset (Fin 2))) n
  _=(d+2).choose 2:=Nat.sum_range_multichoose d 2
def an (d:ℕ):ℕ:=(d+2).choose 2-1
theorem bQ (d:ℕ):an d+1=(d+2).choose 2:=by
 have e3:0<(d+2).choose 2:=Nat.choose_pos (by omega)
 unfold an
 omega
theorem cy {d:ℕ} {R:ℝ}
  (x:Fin 2->ℤ) (e:Fin 2→₀ ℕ)
  (hR:1≤R) (hx: ∀i, |(x i:ℝ)| ≤R)
  (he:e.sum (fun _ n=>n)≤d):
  |(MvPolynomial.eval x (MvPolynomial.monomial e (1:ℤ)):ℝ)| ≤R^d:=by
 rw [MvPolynomial.eval_monomial,one_mul]
 simp only [Finsupp.prod,Int.cast_prod,Int.cast_pow,Finset.abs_prod,abs_pow]
 calc
  (∏i∈e.support, |(x i:ℝ)| ^e i)≤ ∏i∈e.support,R^e i:=by
   apply Finset.prod_le_prod
   ·intro i _
    exact pow_nonneg (abs_nonneg _) _
   ·intro i _
    exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
  _=R^e.sum (fun _ n=>n):=by
   rw [Finset.prod_pow_eq_pow_sum]
   rfl
  _≤R^d:=pow_le_pow_right₀ hR he
end
end o
end AlgebraicCorridorMonomials
section AlgebraicCorridorScales
namespace o.U
noncomputable section
open Filter
def O (N:ℝ):ℝ:=Real.log N
def L (N:ℝ):ℝ:=Real.log (O N)
def u (N:ℝ):ℝ:=1000*L N
def z (N:ℝ):ℝ:=N^(1/u N)
def degree (N:ℝ):ℕ:=Nat.ceil (4*u N)
def Y (N:ℝ):ℕ:=an (degree N)
def ar (N:ℝ):ℕ:=Nat.ceil (10000*O N^2)
def aS (N:ℝ):ℕ:=Nat.ceil (Real.exp (L N^2))
def radius (N:ℝ):ℕ:=2*aS N+ar N
def height (N:ℝ):ℕ:=Nat.ceil (Real.exp (L N^6))
def a7 (N:ℝ):ℝ:=Real.exp (-O N/(20000*L N))
def bN (N:ℝ):ℝ:=((Y N).factorial:ℝ)*(radius N:ℝ)^(degree N*Y N)
def bY (N:ℝ):ℝ:=((Y N:ℝ)+1)*bN N*(4*N)^degree N
theorem b2:Tendsto O atTop atTop:=Real.tendsto_log_atTop
theorem bt:Tendsto L atTop atTop:=Real.tendsto_log_atTop.comp b2
theorem ao: ∀ᶠ N:ℝ in atTop,1<N/\1≤O N/\1≤L N:=by
 filter_upwards [eventually_gt_atTop (1:ℝ),b2.eventually_ge_atTop 1,bt.eventually_ge_atTop 1] with N hN e3 hL
 exact ⟨hN,e3,hL⟩
theorem bZ {N:ℝ} (hN:0<N):Real.exp (O N)=N:=Real.exp_log hN
theorem bP {N:ℝ} (e3:0<O N):Real.exp (L N)=O N:=Real.exp_log e3
theorem cq {N:ℝ} (hN:0<N) (_hu:0<u N):0<z N:=Real.rpow_pos_of_pos hN _
theorem cL {N:ℝ} (hN:0<N) (_hu:0<u N):Real.log (z N)=O N/u N:=by
 rw [z,Real.log_rpow hN]
 simp only [O,div_eq_mul_inv,one_mul,mul_comm]
theorem dl (N:ℝ):4*u N≤(degree N:ℝ):=Nat.le_ceil _
theorem dm {N:ℝ} (hu:0≤u N):(degree N:ℝ)≤4*u N+1:=(Nat.ceil_lt_add_one (mul_nonneg (by norm_num:(0:ℝ)≤4) hu)).le
theorem ba {N:ℝ} (hL:1≤L N):1≤degree N/\(degree N:ℝ)≤5000*L N:=by
 have hu:0<u N:=by unfold u;linarith
 have e4:1≤degree N:=Nat.one_le_ceil_iff.mpr (mul_pos (by norm_num) hu)
 have e3:=dm hu.le
 unfold u at e3
 exact ⟨e4,by linarith⟩
theorem ca (N:ℝ):2*(Y N:ℝ)=(degree N:ℝ)^2+3*(degree N:ℝ):=by
 have hc:=congrArg (fun n:ℕ=>(n:ℝ)) (bQ (degree N))
 simp only [Nat.cast_add,Nat.cast_one,Nat.cast_choose_two,Nat.cast_ofNat] at hc
 unfold Y
 nlinarith
theorem cb {N:ℝ} (hL:1≤L N):1≤Y N/\(Y N:ℝ)≤20000000*L N^2:=by
 obtain ⟨hd,e3⟩:=ba hL
 have eb:(1:ℝ)≤degree N:=by exact_mod_cast hd
 have ea:=ca N
 have f2:=pow_le_pow_left₀ (Nat.cast_nonneg (degree N)) e3 2
 have f1:L N≤L N^2:=by nlinarith
 have e4:(1:ℝ)≤Y N:=by nlinarith [sq_nonneg ((degree N:ℝ)-1)]
 refine ⟨by exact_mod_cast e4, ?_⟩
 nlinarith
theorem eU {N:ℝ} (hu:0<u N):2*(degree N:ℝ)≤(Y N:ℝ)/u N:=by
 apply (le_div_iff₀ hu).mpr
 have eb:=ca N
 have e3:=dl N
 have e4:(0:ℝ)≤degree N:=Nat.cast_nonneg _
 have ea:=mul_nonneg e4 (sub_nonneg.mpr e3)
 nlinarith
theorem c3 (C:ℝ) (k:ℕ): ∀ᶠ N:ℝ in atTop,C*L N^k<O N:=by
 have ht:=(Real.tendsto_exp_div_pow_atTop k).comp bt
 filter_upwards [ht.eventually_gt_atTop C,ao] with N h e3
 change C<Real.exp (L N)/L N^k at h
 rw [bP (zero_lt_one.trans_le e3.2.1)] at h
 exact (lt_div_iff₀ (pow_pos (zero_lt_one.trans_le e3.2.2) k)).mp h
theorem eJ (C:ℝ) (k:ℕ): ∀ᶠ N:ℝ in atTop,C*O N^k<N:=by
 have ht:=(Real.tendsto_exp_div_pow_atTop k).comp b2
 filter_upwards [ht.eventually_gt_atTop C,ao] with N h e3
 change C<Real.exp (O N)/O N^k at h
 rw [bZ (zero_lt_one.trans e3.1)] at h
 exact (lt_div_iff₀ (pow_pos (zero_lt_one.trans_le e3.2.1) k)).mp h
end
end o.U
end AlgebraicCorridorScales
section DBMertensSecond
open Finset Real Nat
namespace bj.dR
theorem kC {m:ℕ} (hm:m≠0) {S:Finset ℕ} (hS:m.primeFactors⊆S):Real.log m= ∑p∈S,(m.factorization p:ℝ)*Real.log p:=by
 have key:(m:ℝ)= ∏p∈m.primeFactors,(p:ℝ)^(m.factorization p):=by
  exact_mod_cast congrArg (Nat.cast (R:=ℝ)) (Nat.prod_primeFactors_pow_factorization hm)
 rw [key,Real.log_prod (fun p hp=>by
  have:=(Nat.prime_of_mem_primeFactors hp).pos
  positivity)]
 simp_rw [Real.log_pow]
 apply Finset.sum_subset hS
 intro p _ hp
 have:m.factorization p=0:=by
  rw [<-Finsupp.notMem_support_iff,Nat.support_factorization];exact hp
 simp [this]
lemma k3 (n:ℕ):(n !).primeFactors⊆primesLE n:=by
 intro p hp
 have e3:=Nat.prime_of_mem_primeFactors hp
 rw [mem_primesLE]
 exact ⟨(e3.dvd_factorial).1 (Nat.dvd_of_mem_primeFactors hp),e3⟩
theorem kY (n:ℕ):Real.log (n ! :ℕ)= ∑p∈primesLE n,((n !).factorization p:ℝ)*Real.log p:=kC (Nat.factorial_ne_zero n) (k3 n)
lemma jS {p:ℕ} (hp:p.Prime) (n:ℕ):n/p≤(n !).factorization p:=by
 rw [Nat.factorization_factorial hp (b:=Nat.log p n+2) (by omega)]
 have h1:(1:ℕ)∈Ico 1 (Nat.log p n+2):=by simp
 have:=Finset.single_le_sum (f:=fun i=>n/p^i) (fun _ _=>Nat.zero_le _) h1
 simpa using this
lemma l9 {n p:ℕ} (hp:0<p):(n:ℝ)/p-1≤((n/p:ℕ):ℝ):=by
 have h:=Nat.div_add_mod n p
 have h2:=Nat.mod_lt n hp
 have e3:(0:ℝ)<p:=by exact_mod_cast hp
 have h3:(n:ℝ)<p*((n/p:ℕ):ℝ)+p:=by
  have:n<p*(n/p)+p:=by omega
  exact_mod_cast this
 rw [div_sub_one e3.ne',div_le_iff₀ e3]
 linarith
lemma lm (n:ℕ):Real.log (n ! :ℕ)≤n*Real.log n:=by
 rcases Nat.eq_zero_or_pos n with rfl | hn
 ·simp
 rw [<-Real.log_pow]
 apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos n)
 exact_mod_cast Nat.factorial_le_pow n
lemma mW (n:ℕ):n*Real.log n-n≤Real.log (n ! :ℕ):=by
 rcases Nat.eq_zero_or_pos n with rfl | hn
 ·simp
 have hf:(0:ℝ)<(n ! :ℕ):=by exact_mod_cast Nat.factorial_pos n
 have h:=Real.pow_div_factorial_le_exp (x:=(n:ℝ)) (by positivity) n
 have h2:Real.log ((n:ℝ)^n/(n ! :ℕ))≤n:=by
  calc Real.log ((n:ℝ)^n/(n ! :ℕ))≤Real.log (Real.exp n):=
     Real.log_le_log (by positivity) h
   _=n:=Real.log_exp _
 rw [Real.log_div (by positivity) hf.ne',Real.log_pow] at h2
 linarith
theorem gq (n:ℕ): ∑p∈primesLE n,Real.log p/p≤Real.log n+Real.log 4:=by
 rcases Nat.eq_zero_or_pos n with rfl | hn
 ·simp [primesLE_zero];exact Real.log_nonneg (by norm_num)
 have e4:(0:ℝ)<n:=by exact_mod_cast hn
 have h1: ∑p∈primesLE n,((n:ℝ)/p-1)*Real.log p≤Real.log (n ! :ℕ):=by
  rw [kY]
  apply Finset.sum_le_sum
  intro p hp
  have e3:=(mem_primesLE.1 hp).2
  have hl:0≤Real.log p:=Real.log_nonneg (by exact_mod_cast e3.one_lt.le)
  apply mul_le_mul_of_nonneg_right _ hl
  calc (n:ℝ)/p-1≤((n/p:ℕ):ℝ):=l9 e3.pos
   _≤ _:=by exact_mod_cast jS e3 n
 have eb: ∑p∈primesLE n,Real.log p≤Real.log 4*n:=by
  have:=Chebyshev.theta_le_log4_mul_x (x:=(n:ℝ)) e4.le
  rwa [Chebyshev.theta_eq_sum_primesLE_log] at this
 have ea: ∑p∈primesLE n,((n:ℝ)/p-1)*Real.log p=
   n* ∑p∈primesLE n,Real.log p/p- ∑p∈primesLE n,Real.log p:=by
  rw [Finset.mul_sum,<-Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro p _;ring
 have h2:=lm n
 have:(n:ℝ)* ∑p∈primesLE n,Real.log p/p≤n*(Real.log n+Real.log 4):=by
  nlinarith
 exact le_of_mul_le_mul_left this e4
lemma gl (f:ℕ->ℝ) (n:ℕ): ∑p∈primesLE (n+1),f p= ∑p∈primesLE n,f p+(if (n+1).Prime then f (n+1) else 0):=by
 rw [primesLE_eq_filter_range,primesLE_eq_filter_range,Finset.range_add_one,filter_insert]
 split_ifs with h
 ·rw [Finset.sum_insert (by simp),add_comm]
 ·simp
lemma lH:primesLE 2={2}:=by
 ext p;rw [mem_primesLE,mem_singleton];constructor
 ·rintro ⟨h,hp⟩
  have:=hp.two_le
  omega
 ·rintro rfl;exact ⟨le_rfl,Nat.prime_two⟩
lemma kO {a b:ℝ} (ha:0<a) (hb:0<b):1-a/b≤Real.log b-Real.log a:=by
 have h:=Real.log_le_sub_one_of_pos (show 0<a/b by positivity)
 rw [Real.log_div ha.ne' hb.ne'] at h
 linarith
theorem ly (n:ℕ) (hn:2≤n): ∑p∈primesLE n,(1:ℝ)/p-(∑p∈primesLE n,Real.log p/p)/Real.log n≤
   Real.log (Real.log n)-Real.log (Real.log 2)+Real.log 4*(1/Real.log 2-1/Real.log n):=by
 induction n,hn using Nat.le_induction with
 | base=>
  rw [lH]
  have hl:Real.log 2≠0:=(Real.log_pos (by norm_num)).ne'
  simp only [sum_singleton,Nat.cast_ofNat]
  field_simp
  ring_nf
  rfl
 | succ n hn ih=>
  have f2:(2:ℝ)≤n:=by exact_mod_cast hn
  have hl:0<Real.log n:=Real.log_pos (by linarith)
  have f1:0<Real.log ((n:ℝ)+1):=Real.log_pos (by linarith)
  have e3:Real.log n≤Real.log ((n:ℝ)+1):=Real.log_le_log (by linarith) (by linarith)
  set T:= ∑p∈primesLE n,Real.log p/p with hT
  set R:= ∑p∈primesLE n,(1:ℝ)/p with hR
  have eb:=gl (fun p=>Real.log p/p) n
  have ea:=gl (fun p=>(1:ℝ)/p) n
  have key: ∑p∈primesLE (n+1),(1:ℝ)/p-(∑p∈primesLE (n+1),Real.log p/p)/Real.log ((n+1:ℕ):ℝ)=
    (R-T/Real.log n)+T*(1/Real.log n-1/Real.log ((n:ℝ)+1)):=by
   rw [eb,ea]
   push_cast
   split_ifs
   ·field_simp
    ring
   ·field_simp
    ring
  rw [key]
  have e4:T≤Real.log n+Real.log 4:=gq n
  have hd:0≤1/Real.log n-1/Real.log ((n:ℝ)+1):=by
   rw [sub_nonneg];exact one_div_le_one_div_of_le hl e3
  have h1:T*(1/Real.log n-1/Real.log ((n:ℝ)+1))≤
    (Real.log n+Real.log 4)*(1/Real.log n-1/Real.log ((n:ℝ)+1)):=mul_le_mul_of_nonneg_right e4 hd
  have h2:Real.log n*(1/Real.log n-1/Real.log ((n:ℝ)+1))≤
    Real.log (Real.log ((n:ℝ)+1))-Real.log (Real.log n):=by
   have:=kO hl f1
   have e:Real.log n*(1/Real.log n-1/Real.log ((n:ℝ)+1))=
     1-Real.log n/Real.log ((n:ℝ)+1):=by field_simp
   linarith
  push_cast
  nlinarith
theorem lc (n:ℕ) (hn:2≤n): ∑p∈primesLE n,(1:ℝ)/p≤Real.log (Real.log n)+3-Real.log (Real.log 2):=by
 have h:=ly n hn
 have ea:(2:ℝ)≤n:=by exact_mod_cast hn
 have hl:0<Real.log n:=Real.log_pos (by linarith)
 have e4:0<Real.log 2:=Real.log_pos (by norm_num)
 have hT:=gq n
 have h4:Real.log 4=2*Real.log 2:=by
  rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num
 have e3:(∑p∈primesLE n,Real.log p/p)/Real.log n≤1+Real.log 4/Real.log n:=by
  rw [div_le_iff₀ hl]
  have:(1+Real.log 4/Real.log n)*Real.log n=Real.log n+Real.log 4:=by
   field_simp
  linarith
 have e:Real.log 4*(1/Real.log 2-1/Real.log n)=2-Real.log 4/Real.log n:=by
  rw [h4];field_simp
 linarith
theorem lj (n:ℕ) (hn:2≤n): ∑p∈primesLE n,(1:ℝ)/p≤Real.log (Real.log n)+4:=by
 have h:=lc n hn
 have e3:0<Real.log 2:=Real.log_pos (by norm_num)
 have h1:=Real.log_le_sub_one_of_pos (show 0<1/Real.log 2 by positivity)
 rw [Real.log_div (by norm_num) e3.ne',Real.log_one] at h1
 have h2:1/Real.log 2<2:=by
  rw [div_lt_iff₀ e3];have:=Real.log_two_gt_d9;linarith
 linarith
end bj.dR
end DBMertensSecond
section DBMertensThirdLower
namespace bj.dJ
open Real Finset
noncomputable def Sm (n:ℕ):ℝ:= ∑p∈(range (n+1)).filter Nat.Prime,Real.log p/p
noncomputable def Lm (n:ℕ):ℝ:= ∑p∈(range (n+1)).filter Nat.Prime,-Real.log (1-1/(p:ℝ))
noncomputable def Qm (n:ℕ):ℝ:= ∏p∈(range (n+1)).filter Nat.Prime,(1-1/(p:ℝ))
noncomputable def cM:ℝ:=2*Real.log 2-1+1/12
noncomputable def Hm (n:ℕ):ℝ:=Lm n-Real.log (Real.log n)+(Real.log n+cM-Sm n)/Real.log n+1/n
lemma fg (n:ℕ):(range (n+2)).filter Nat.Prime=if (n+1).Prime then insert (n+1) ((range (n+1)).filter Nat.Prime)
  else (range (n+1)).filter Nat.Prime:=by
 rw [Finset.range_add_one,Finset.filter_insert]
lemma fa (n:ℕ):n+1∉(range (n+1)).filter Nat.Prime:=by simp
lemma m4 (n:ℕ):Sm (n+1)=Sm n+(if (n+1).Prime then Real.log ((n:ℝ)+1)/((n:ℝ)+1) else 0):=by
 unfold Sm
 rw [fg]
 split_ifs
 ·rw [sum_insert (fa n)];push_cast;ring
 ·simp
lemma m1 (n:ℕ):Lm (n+1)=Lm n+(if (n+1).Prime then-Real.log (1-1/((n:ℝ)+1)) else 0):=by
 unfold Lm
 rw [fg]
 split_ifs
 ·rw [sum_insert (fa n)];push_cast;ring
 ·simp
lemma m3 (n:ℕ):Qm (n+1)=Qm n*(if (n+1).Prime then (1-1/((n:ℝ)+1)) else 1):=by
 unfold Qm
 rw [fg]
 split_ifs
 ·rw [prod_insert (fa n)];push_cast;ring
 ·simp
lemma lS (n:ℕ):0≤Qm n:=by
 unfold Qm
 apply prod_nonneg
 intro p hp
 have e3:(2:ℝ)≤p:=by exact_mod_cast (mem_filter.mp hp).2.two_le
 have:1/(p:ℝ)≤1:=by rw [div_le_iff₀ (by linarith)];linarith
 linarith
lemma m2 (n:ℕ): ∀m,n≤ m->Qm m≤Qm n:=by
 intro m hm
 induction m,hm using Nat.le_induction with
 | base=>exact le_refl _
 | succ m hm ih=>
  rw [m3]
  refine le_trans ?_ ih
  split_ifs
  ·have h0:=lS m
   have h1:(0:ℝ)≤1/((m:ℝ)+1):=by positivity
   nlinarith
  ·simp
lemma gy (n:ℕ):Qm n=Real.exp (-Lm n):=by
 unfold Qm Lm
 rw [<-sum_neg_distrib,Real.exp_sum]
 apply prod_congr rfl
 intro p hp
 have e3:(2:ℝ)≤p:=by exact_mod_cast (mem_filter.mp hp).2.two_le
 have:0<1-1/(p:ℝ):=by
  have:1/(p:ℝ)<1:=by rw [div_lt_iff₀ (by linarith)];linarith
  linarith
 rw [neg_neg,Real.exp_log this]
lemma lK (t:ℕ) (ht:1≤t):Real.log (t.factorial)≤((t:ℝ)+1)*Real.log t-t+1:=by
 induction t,ht using Nat.le_induction with
 | base=>simp
 | succ t ht ih=>
  have e3:(0:ℝ)<t:=by exact_mod_cast ht
  rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  have h1:=Real.one_sub_inv_le_log_of_pos (x:=((t:ℝ)+1)/t) (by positivity)
  rw [Real.log_div (by positivity) (by positivity),inv_div] at h1
  have h2:1-(t:ℝ)/(t+1)=1/(t+1):=by field_simp;ring
  rw [h2] at h1
  have h3:1≤((t:ℝ)+1)*(Real.log (t+1)-Real.log t):=by
   rw [div_le_iff₀ (by positivity)] at h1;linarith
  push_cast
  nlinarith
lemma lA (t:ℕ): ∑p∈(range (t+1)).filter Nat.Prime,((t/p:ℕ):ℝ)*Real.log p
   ≤Real.log (t.factorial):=by
 rw [Real.log_nat_eq_sum_factorization,Finsupp.sum]
 refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s:=(range (t+1)).filter Nat.Prime) ?_ ?_)
 ·apply sum_le_sum
  intro p hp
  have e3:=(mem_filter.mp hp).2
  have e4:p≤t:=Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)
  apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
  rw [Nat.factorization_factorial e3 (Nat.lt_succ_of_le (Nat.log_le_self p t))]
  have h1:1∈Ico 1 (t+1):=by
   simp only [mem_Ico];have:=e3.two_le;omega
  have:=Finset.single_le_sum (f:=fun i=>t/p^i) (fun _ _=>Nat.zero_le _) h1
  simp only [pow_one] at this
  exact_mod_cast this
 ·intro p hp
  have e3:=(mem_filter.mp hp).2
  have e4:p≤t:=Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)
  rw [Nat.support_factorization,Nat.mem_primeFactors]
  exact ⟨e3,Nat.dvd_factorial e3.pos e4,Nat.factorial_ne_zero t⟩
 ·intro p _ _
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
lemma m0 (t:ℕ): ∑p∈(range (t+1)).filter Nat.Prime,Real.log p≤2*Real.log 2*t:=by
 have h:=Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg t)
 rw [Chebyshev.theta_eq_sum_primesLE_log,Nat.primesLE_eq_filter_range] at h
 have:Real.log 4=2*Real.log 2:=by
  rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num
 rw [this] at h
 linarith
lemma m5 (t:ℝ) (ht:64≤t):Real.log t+1≤t/12:=by
 have e3:Real.log 64=6*Real.log 2:=by
  rw [show (64:ℝ)=2^6 by norm_num,Real.log_pow];norm_num
 have h1:=Real.log_le_sub_one_of_pos (x:=t/64) (by positivity)
 rw [Real.log_div (by positivity) (by norm_num),e3] at h1
 have:=Real.log_two_lt_d9
 linarith
lemma gz (t:ℕ) (ht:64≤t):Sm t≤Real.log t+cM:=by
 have f1:(64:ℝ)≤t:=by exact_mod_cast ht
 have h1:(t:ℝ)*Sm t≤ ∑p∈(range (t+1)).filter Nat.Prime,
   (((t/p:ℕ):ℝ)*Real.log p+Real.log p):=by
  unfold Sm
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have e3:=(mem_filter.mp hp).2
  have ea:(0:ℝ)<p:=by exact_mod_cast e3.pos
  have e4:=Nat.lt_mul_div_succ t e3.pos
  have hle:(t:ℝ)≤p*(((t/p:ℕ):ℝ)+1):=by exact_mod_cast e4.le
  have:(t:ℝ)/p≤((t/p:ℕ):ℝ)+1:=by
   rw [div_le_iff₀ ea];linarith
  have hl:=Real.log_natCast_nonneg p
  calc (t:ℝ)*(Real.log p/p)=((t:ℝ)/p)*Real.log p:=by ring
   _≤(((t/p:ℕ):ℝ)+1)*Real.log p:=mul_le_mul_of_nonneg_right this hl
   _= _:=by ring
 rw [sum_add_distrib] at h1
 have h2:=lA t
 have h3:=m0 t
 have h4:=lK t (by omega)
 have h5:=m5 t f1
 have eb:(0:ℝ)<t:=by linarith
 have key:(t:ℝ)*Sm t≤t*(Real.log t+cM):=by
  unfold cM;nlinarith
 exact le_of_mul_le_mul_left key eb
lemma lZ (a b u:ℝ) (ha:0<a) (hab:a<b) (hu: -a≤u):u/b-Real.log b≤u/a-Real.log a:=by
 have hb:0<b:=by linarith
 have h1:=Real.one_sub_inv_le_log_of_pos (x:=b/a) (by positivity)
 rw [Real.log_div hb.ne' ha.ne',inv_div] at h1
 have e1:u/b-u/a= -(u*(b-a))/(a*b):=by field_simp;ring
 have e2:1-a/b=(b-a)/b:=by field_simp
 have h2: -(u*(b-a))/(a*b)≤(b-a)/b:=by
  rw [div_le_div_iff₀ (by positivity) hb]
  have:0<b-a:=by linarith
  have: -u*(b-a)≤a*(b-a):=mul_le_mul_of_nonneg_right (by linarith) this.le
  nlinarith
 linarith
lemma m6 (m:ℕ) (hm:64≤ m):Hm (m+1)≤Hm m:=by
 have hS:=gz m hm
 have e4:(64:ℝ)≤ m:=by exact_mod_cast hm
 have ha:0<Real.log m:=Real.log_pos (by linarith)
 have hab:Real.log m<Real.log ((m:ℝ)+1):=Real.log_lt_log (by linarith) (by linarith)
 have hb:0<Real.log ((m:ℝ)+1):=by linarith
 have K:=lZ _ _ (cM-Sm m) ha hab (by linarith)
 have hD: -Real.log (1-1/((m:ℝ)+1))≤1/m:=by
  have e:1-1/((m:ℝ)+1)=((m:ℝ)+1)⁻¹*m:=by field_simp;ring
  have:=Real.log_le_sub_one_of_pos (x:=((m:ℝ)+1)/m) (by positivity)
  rw [e,Real.log_mul (by positivity) (by positivity),Real.log_inv]
  rw [Real.log_div (by positivity) (by positivity)] at this
  have e2:((m:ℝ)+1)/m-1=1/m:=by field_simp;ring
  linarith
 have hinv:1/((m:ℝ)+1)≤1/m:=one_div_le_one_div_of_le (by linarith) (by linarith)
 have e3:0≤1/((m:ℝ)+1):=by positivity
 have ea:(Real.log m+cM-Sm m)/Real.log m=1+(cM-Sm m)/Real.log m:=by
  field_simp;ring
 unfold Hm
 rw [m1,m4]
 push_cast
 rw [ea]
 split_ifs
 ·have eb:(Real.log ((m:ℝ)+1)+cM-(Sm m+Real.log ((m:ℝ)+1)/((m:ℝ)+1)))/Real.log ((m:ℝ)+1)=1+(cM-Sm m)/Real.log ((m:ℝ)+1)-1/((m:ℝ)+1):=by
   field_simp;ring
  rw [eb];linarith
 ·have eb:(Real.log ((m:ℝ)+1)+cM-(Sm m+0))/Real.log ((m:ℝ)+1)=1+(cM-Sm m)/Real.log ((m:ℝ)+1):=by
   field_simp;ring
  rw [eb];linarith
lemma mb (n:ℕ) (hn:64≤n):Hm n≤Hm 64:=by
 induction n,hn using Nat.le_induction with
 | base=>exact le_refl _
 | succ n hn ih=>exact le_trans (m6 n hn) ih
lemma aT (p q m:ℕ) (hq:0<q) (h:2^m≤p^q):(m:ℝ)/q*Real.log 2≤Real.log p:=by
 have e3:(0:ℝ)<q:=by exact_mod_cast hq
 have hp:0<p:=by
  rcases Nat.eq_zero_or_pos p with h0 | h0
  ·subst h0;rw [zero_pow hq.ne'] at h;have:=Nat.one_le_two_pow (n:=m);omega
  ·exact h0
 have:(m:ℝ)*Real.log 2≤q*Real.log p:=by
  rw [<-Real.log_pow,<-Real.log_pow]
  apply Real.log_le_log (by positivity)
  exact_mod_cast h
 rw [div_mul_eq_mul_div,div_le_iff₀ e3]
 linarith
lemma gA:(Finset.range 65).filter Nat.Prime={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61}:=by decide
lemma gB:Qm 64=770527199232000/5855632691117327:=by
 unfold Qm
 rw [gA]
 norm_num [prod_insert]
lemma mf:(419/100:ℝ)*Real.log 2≤Sm 64:=by
 unfold Sm
 rw [gA]
 norm_num [sum_insert]
 have h3:=aT 3 2 3 (by norm_num) (by norm_num)
 have h5:=aT 5 4 9 (by norm_num) (by norm_num)
 have h7:=aT 7 4 11 (by norm_num) (by norm_num)
 have e3:=aT 11 3 10 (by norm_num) (by norm_num)
 have e4:=aT 13 3 11 (by norm_num) (by norm_num)
 have ea:=aT 17 1 4 (by norm_num) (by norm_num)
 have eb:=aT 19 1 4 (by norm_num) (by norm_num)
 have f1:=aT 23 2 9 (by norm_num) (by norm_num)
 have f2:=aT 29 4 19 (by norm_num) (by norm_num)
 have g1:=aT 31 4 19 (by norm_num) (by norm_num)
 have g2:=aT 37 1 5 (by norm_num) (by norm_num)
 have h0:=aT 41 3 16 (by norm_num) (by norm_num)
 have h4:=aT 43 3 16 (by norm_num) (by norm_num)
 have h6:=aT 47 2 11 (by norm_num) (by norm_num)
 have hh:=aT 53 3 17 (by norm_num) (by norm_num)
 have hl:=aT 59 4 23 (by norm_num) (by norm_num)
 have hn:=aT 61 4 23 (by norm_num) (by norm_num)
 norm_num at h3 h5 h7 e3 e4 ea eb f1 f2 g1 g2 h0 h4 h6 hh hl hn
 have:=Real.log_two_gt_d9
 linarith
lemma mc:Hm 64≤Real.log 3:=by
 have hL:Lm 64= -Real.log (Qm 64):=by
  rw [gy,Real.log_exp];ring
 have f1:=Real.log_two_gt_d9
 have ea:=Real.log_two_lt_d9
 have e3:Real.log 64=6*Real.log 2:=by
  rw [show (64:ℝ)=2^6 by norm_num,Real.log_pow];norm_num
 have e4:0<Real.log 64:=by rw [e3];linarith
 have hS:=mf
 have hX:(Real.log 64+cM-Sm 64)/Real.log 64≤0.44-1/64:=by
  rw [div_le_iff₀ e4];unfold cM;rw [e3];linarith
 have hE:Real.exp 0.44≤3*Real.log 64*(770527199232000/5855632691117327):=by
  have e:Real.exp (0.44:ℝ)=Real.exp 0.055^8:=by rw [<-Real.exp_nat_mul];norm_num
  have h1:Real.exp 0.055≤1/(1-0.055):=
   Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  have h2:Real.exp 0.055^8≤(1/(1-0.055))^8:=pow_le_pow_left₀ (Real.exp_pos _).le h1 8
  rw [e,e3]
  norm_num at h2⊢
  linarith
 have eb:(0.44:ℝ)≤Real.log 3+Real.log (Real.log 64)
   +Real.log (770527199232000/5855632691117327):=by
  have:=Real.log_le_log (Real.exp_pos _) hE
  rw [Real.log_exp,Real.log_mul (by positivity) (by norm_num),
   Real.log_mul (by norm_num) e4.ne'] at this
  exact this
 unfold Hm
 rw [hL,gB]
 simp only [Nat.cast_ofNat]
 linarith
lemma mg (n:ℕ) (hn:64≤n):1/(3*Real.log n)≤Qm n:=by
 have hH:=le_trans (mb n hn) mc
 have hS:=gz n hn
 have eb:(64:ℝ)≤n:=by exact_mod_cast hn
 have e3:0<Real.log n:=Real.log_pos (by linarith)
 have ea:0≤(Real.log n+cM-Sm n)/Real.log n:=div_nonneg (by linarith) e3.le
 have e4:0≤1/(n:ℝ):=by positivity
 have hL:Lm n≤Real.log 3+Real.log (Real.log n):=by unfold Hm at hH;linarith
 rw [gy]
 have e:1/(3*Real.log n)=Real.exp (-(Real.log 3+Real.log (Real.log n))):=by
  rw [Real.exp_neg,Real.exp_add,Real.exp_log (by norm_num),Real.exp_log e3]
  rw [one_div]
 rw [e]
 exact Real.exp_le_exp.mpr (by linarith)
lemma small (a b:ℕ) (qb r:ℝ) (hQ:Qm b=qb) (hr:r≤Real.log a) (eb:0<r)
  (h:1≤3*r*qb) (n:ℕ) (e4:a≤n) (ea:n≤b):
  1/(3*Real.log n)≤Qm n:=by
 have ha:(a:ℝ)≤n:=by exact_mod_cast e4
 have e3:0<(a:ℝ):=by
  rcases Nat.eq_zero_or_pos a with h0 | h0
  ·subst h0;simp at hr;linarith
  ·exact_mod_cast h0
 have f1:Real.log a≤Real.log n:=Real.log_le_log e3 ha
 calc 1/(3*Real.log n)≤1/(3*r):=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  _≤qb:=by rw [div_le_iff₀ (by positivity)];linarith
  _=Qm b:=hQ.symm
  _≤Qm n:=m2 n b ea
lemma Q4:Qm 4=1/3:=by
 unfold Qm
 rw [show (Finset.range (4+1)).filter Nat.Prime={2,3} by decide]
 norm_num [prod_insert]
lemma md:Qm 10=8/35:=by
 unfold Qm
 rw [show (Finset.range (10+1)).filter Nat.Prime={2,3,5,7} by decide]
 norm_num [prod_insert]
lemma me:Qm 42=19110297600/131710070791:=by
 unfold Qm
 rw [show (Finset.range (42+1)).filter Nat.Prime={2,3,5,7,11,13,17,19,23,29,31,37,41} by decide]
 norm_num [prod_insert]
lemma main (n:ℕ) (hn:3≤n):1/(3*Real.log n)≤Qm n:=by
 have eb:=Real.log_two_gt_d9
 rcases le_or_gt n 4 with h4 | h4
 ·have:=aT 3 2 3 (by norm_num) (by norm_num)
  norm_num at this
  exact small 3 4 (1/3) 1.03 Q4 (by push_cast;linarith) (by norm_num) (by norm_num) n hn h4
 rcases le_or_gt n 10 with e4 | e4
 ·have:=aT 5 4 9 (by norm_num) (by norm_num)
  norm_num at this
  exact small 5 10 (8/35) 1.5 md (by push_cast;linarith) (by norm_num) (by norm_num) n
   (by omega) e4
 rcases le_or_gt n 42 with ea | ea
 ·have:=aT 11 3 10 (by norm_num) (by norm_num)
  norm_num at this
  exact small 11 42 _ 2.3 me (by push_cast;linarith) (by norm_num) (by norm_num) n
   (by omega) ea
 rcases le_or_gt n 64 with e3 | e3
 ·have:=aT 43 3 16 (by norm_num) (by norm_num)
  norm_num at this
  exact small 43 64 _ 3 gB (by push_cast;linarith) (by norm_num) (by norm_num) n
   (by omega) e3
 exact mg n e3.le
theorem l8 (x:ℕ) (hx:2≤x):1/(3*Real.log x)≤ ∏p∈(Finset.range (x+1)).filter Nat.Prime,(1-(p:ℝ)⁻¹):=by
 have key:1/(3*Real.log x)≤Qm x:=by
  rcases Nat.lt_or_ge x 3 with h | h
  ·have e3:x=2:=by omega
   subst e3
   have e4:=Real.log_two_gt_d9
   have hQ:Qm 2=1/2:=by
    unfold Qm
    rw [show (Finset.range (2+1)).filter Nat.Prime={2} by decide]
    norm_num
   rw [hQ]
   push_cast
   rw [div_le_div_iff₀ (by positivity) (by norm_num)]
   linarith
  ·exact main x h
 have heq:Qm x= ∏p∈(Finset.range (x+1)).filter Nat.Prime,(1-(p:ℝ)⁻¹):=by
  unfold Qm
  simp only [one_div]
 rw [<-heq]
 exact key
end bj.dJ
end DBMertensThirdLower
section DBPrimeReciprocalLower
open Finset Real Nat
namespace bj.dG
lemma jB {m:ℕ} (hm:m≠0) {S:Finset ℕ}
  (hS:m.primeFactors⊆S): ∏p∈S,p^m.factorization p=m:=by
 conv_rhs=>rw [Nat.prod_primeFactors_pow_factorization hm]
 symm
 apply Finset.prod_subset hS
 intro p _ hp
 have:m.factorization p=0:=by
  rw [<-Finsupp.notMem_support_iff,Nat.support_factorization];exact hp
 simp [this]
lemma eP {m n:ℕ} (_hm:m≠0) (e3:m≤n):m.primeFactors⊆primesLE n:=by
 intro p hp
 rw [mem_primesLE]
 exact ⟨(Nat.le_of_mem_primeFactors hp).trans e3,Nat.prime_of_mem_primeFactors hp⟩
theorem l2 (n:ℕ): ∑m∈Icc 1 n,(1:ℝ)/m≤
   ∏p∈primesLE n, ∑k∈range (n+1),((1:ℝ)/p)^k:=by
 rw [Finset.prod_sum]
 set P:=primesLE n
 let fac:ℕ->(∀a∈P,ℕ):=fun m a _=>m.factorization a
 let g:(∀a∈P,ℕ)->ℝ:=fun x=> ∏i∈P.attach,((1:ℝ)/i.1)^(x i.1 i.2)
 have hg: ∀m∈Icc 1 n,g (fac m)=(1:ℝ)/m:=by
  intro m hm
  have e3:m≠0:=by simp only [mem_Icc] at hm;omega
  simp only [g,fac]
  rw [Finset.prod_attach P (fun i=>((1:ℝ)/i)^(m.factorization i))]
  simp_rw [div_pow,one_pow]
  rw [Finset.prod_div_distrib,Finset.prod_const_one]
  congr 1
  have:=jB e3
   (eP e3 (mem_Icc.1 hm).2)
  exact_mod_cast this
 have hinj:Set.InjOn fac (Icc 1 n:Set ℕ):=by
  intro m hm m' e4 h
  simp only [coe_Icc,Set.mem_Icc] at hm e4
  apply Nat.eq_of_factorization_eq (by omega) (by omega)
  intro p
  by_cases hp:p∈P
  ·exact congrFun (congrFun h p) hp
  ·have h1:p∉m.primeFactors:=fun h'=>
    hp (eP (by omega) hm.2 h')
   have h2:p∉m'.primeFactors:=fun h'=>
    hp (eP (by omega) e4.2 h')
   rw [<-Nat.support_factorization,Finsupp.notMem_support_iff] at h1 h2
   rw [h1,h2]
 have ea:(Icc 1 n).image fac⊆P.pi (fun _=>range (n+1)):=by
  intro x hx
  rw [mem_image] at hx
  obtain ⟨m,hm,rfl⟩:=hx
  rw [Finset.mem_pi]
  intro a _
  simp only [fac,mem_range]
  have e3:m≠0:=by simp only [mem_Icc] at hm;omega
  have:=Nat.factorization_lt a e3
  have:=(mem_Icc.1 hm).2
  omega
 calc ∑m∈Icc 1 n,(1:ℝ)/m= ∑m∈Icc 1 n,g (fac m):=(Finset.sum_congr rfl hg).symm
  _= ∑x∈(Icc 1 n).image fac,g x:=(Finset.sum_image hinj).symm
  _≤ ∑x∈P.pi (fun _=>range (n+1)),g x:=
    Finset.sum_le_sum_of_subset_of_nonneg ea (fun x _ _=>by
       simp only [g];exact Finset.prod_nonneg fun i _=>by positivity)
lemma geom_le {p:ℝ} (hp:2≤p) (N:ℕ): ∑k∈range N,((1:ℝ)/p)^k≤p/(p-1):=by
 have e3:(1:ℝ)/p≠1:=by
  intro h;rw [div_eq_one_iff_eq (by linarith)] at h;linarith
 rw [geom_sum_eq e3]
 have ea:0<p:=by linarith
 have e4:0<(1:ℝ)/p:=by positivity
 have eb:0≤((1:ℝ)/p)^N:=by positivity
 have e1:(1:ℝ)/p-1= -((p-1)/p):=by field_simp;ring
 rw [e1,div_neg,<-neg_div,neg_sub,div_div_eq_mul_div]
 apply div_le_div_of_nonneg_right _ (by linarith)
 nlinarith
lemma lx (n:ℕ) (hn:1≤n): ∑m∈Icc 2 n,(1:ℝ)/((m:ℝ)*((m:ℝ)-1))=1-1/n:=by
 induction n,hn using Nat.le_induction with
 | base=>norm_num
 | succ n hn ih=>
  rw [Finset.sum_Icc_succ_top (by omega),ih]
  have:(1:ℝ)≤n:=by exact_mod_cast hn
  have e3:(n:ℝ)≠0:=by linarith
  have e:((n+1:ℕ):ℝ)-1=n:=by push_cast;ring
  rw [e]
  push_cast
  field_simp
  ring
theorem gh (n:ℕ):Real.log (n+1)≤ ∏p∈primesLE n,(p:ℝ)/((p:ℝ)-1):=by
 have h1:=log_add_one_le_harmonic n
 rw [harmonic_eq_sum_Icc] at h1
 push_cast at h1
 have h2:=l2 n
 have h3: ∏p∈primesLE n, ∑k∈range (n+1),((1:ℝ)/p)^k≤
   ∏p∈primesLE n,(p:ℝ)/((p:ℝ)-1):=by
  apply Finset.prod_le_prod (fun _ _=>Finset.sum_nonneg fun _ _=>by positivity)
  intro p hp
  exact geom_le (by exact_mod_cast (mem_primesLE.1 hp).2.two_le) _
 simp_rw [one_div] at h2 h3⊢
 calc Real.log (n+1)≤ ∑i∈Icc 1 n,(i:ℝ)⁻¹:=h1
  _≤ _:=h2
  _≤ _:=h3
theorem jq (n:ℕ) (hn:1≤n):Real.log (Real.log (n+1))-1≤ ∑p∈primesLE n,(1:ℝ)/p:=by
 have hl:0<Real.log ((n:ℝ)+1):=Real.log_pos (by
  have:(1:ℝ)≤n:=by exact_mod_cast hn
  linarith)
 have h1:=gh n
 have e3: ∀p∈primesLE n,0<(p:ℝ)/((p:ℝ)-1):=by
  intro p hp
  have:(2:ℝ)≤p:=by exact_mod_cast (mem_primesLE.1 hp).2.two_le
  apply _root_.div_pos<;>linarith
 have h2:Real.log (Real.log (n+1))≤
   ∑p∈primesLE n,((1:ℝ)/p+1/((p:ℝ)*((p:ℝ)-1))):=by
  calc Real.log (Real.log (n+1))≤Real.log (∏p∈primesLE n,(p:ℝ)/((p:ℝ)-1)):=Real.log_le_log hl h1
   _= ∑p∈primesLE n,Real.log ((p:ℝ)/((p:ℝ)-1)):=Real.log_prod (fun p hp=>(e3 p hp).ne')
   _≤ _:=by
        apply Finset.sum_le_sum
        intro p hp
        have ea:(2:ℝ)≤p:=by exact_mod_cast (mem_primesLE.1 hp).2.two_le
        have:=Real.log_le_sub_one_of_pos (e3 p hp)
        have e:(p:ℝ)/((p:ℝ)-1)-1=1/p+1/((p:ℝ)*((p:ℝ)-1)):=by
         have h0:(p:ℝ)≠0:=by linarith
         have h1:(p:ℝ)-1≠0:=by linarith
         field_simp;ring
        linarith
 have h3: ∑p∈primesLE n,(1:ℝ)/((p:ℝ)*((p:ℝ)-1))≤1:=by
  have e4:primesLE n⊆Icc 2 n:=by
   intro p hp
   have:=mem_primesLE.1 hp
   simp only [mem_Icc];exact ⟨this.2.two_le,this.1⟩
  calc _≤ ∑m∈Icc 2 n,(1:ℝ)/((m:ℝ)*((m:ℝ)-1)):=
     Finset.sum_le_sum_of_subset_of_nonneg e4 (fun m hm _=>by
        have:(2:ℝ)≤ m:=by exact_mod_cast (mem_Icc.1 hm).1
        apply div_nonneg zero_le_one;nlinarith)
   _=1-1/n:=lx n hn
   _≤1:=by
        have:(0:ℝ)≤1/n:=by positivity
        linarith
 rw [Finset.sum_add_distrib] at h2
 linarith
theorem mK (C:ℝ): ∃n:ℕ,C≤ ∑p∈primesLE n,(1:ℝ)/p:=by
 refine ⟨⌈Real.exp (Real.exp (C+1))⌉₊ +1, ?_⟩
 set n:=⌈Real.exp (Real.exp (C+1))⌉₊ +1
 have h:=jq n (by omega)
 have h1:Real.exp (Real.exp (C+1))≤(n:ℝ)+1:=by
  have:=Nat.le_ceil (Real.exp (Real.exp (C+1)))
  simp only [n];push_cast;linarith
 have h2:Real.exp (C+1)≤Real.log ((n:ℝ)+1):=by
  rw [<-Real.log_exp (Real.exp (C+1))]
  exact Real.log_le_log (Real.exp_pos _) h1
 have h3:C+1≤Real.log (Real.log ((n:ℝ)+1)):=by
  rw [<-Real.log_exp (C+1)]
  exact Real.log_le_log (Real.exp_pos _) h2
 linarith
end bj.dG
end DBPrimeReciprocalLower
section E1212SupportScale
namespace o.U
noncomputable section
open Filter Real
def sw (N:ℝ):ℕ:=Nat.floor (O N^5)
def sW (N:ℝ):ℕ:=sw N^24
def sR (N:ℝ):ℕ:=Nat.ceil (Real.sqrt (L N))
theorem lF: ∀ᶠ t:ℝ in atTop,Real.log t^2≤t/4:=by
 have h:=(Real.isLittleO_pow_log_id_atTop (n:=2)).bound (show (0:ℝ)<1/4 by norm_num)
 filter_upwards [h,eventually_ge_atTop (1:ℝ)] with t ht h1
 have e3:0≤Real.log t:=Real.log_nonneg h1
 simp only [Real.norm_eq_abs,id] at ht
 rw [abs_of_nonneg (by positivity),abs_of_nonneg (by linarith)] at ht
 linarith
theorem lT: ∀ᶠ t:ℝ in atTop,200*Real.log t≤t:=by
 have h:=Real.isLittleO_log_id_atTop.bound (show (0:ℝ)<1/200 by norm_num)
 filter_upwards [h,eventually_ge_atTop (1:ℝ)] with t ht h1
 have e3:0≤Real.log t:=Real.log_nonneg h1
 simp only [Real.norm_eq_abs,id] at ht
 rw [abs_of_nonneg e3,abs_of_nonneg (by linarith)] at ht
 linarith
theorem lQ {L:ℝ} (hL:100000000≤L):10000≤Real.sqrt L/\Real.sqrt L≤L/10000/\100≤Real.sqrt (Real.sqrt L):=by
 have h1:(10000:ℝ)≤Real.sqrt L:=by
  rw [show (10000:ℝ)=Real.sqrt 100000000 by
   rw [show (100000000:ℝ)=10000^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt hL
 have hs:=Real.sq_sqrt (show (0:ℝ)≤L by linarith)
 refine ⟨h1, ?_, ?_⟩
 ·nlinarith
 ·rw [show (100:ℝ)=Real.sqrt 10000 by
   rw [show (10000:ℝ)=100^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt h1
theorem l6 {L:ℝ} (hL:0<L):Real.log L≤4*Real.sqrt (Real.sqrt L):=by
 have hq:0<Real.sqrt (Real.sqrt L):=Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hL)
 have hpow:Real.sqrt (Real.sqrt L)^4=L:=by
  have h1:=Real.sq_sqrt (Real.sqrt_nonneg L)
  have h2:=Real.sq_sqrt hL.le
  calc Real.sqrt (Real.sqrt L)^4=(Real.sqrt (Real.sqrt L)^2)^2:=by ring
   _=L:=by rw [h1,h2]
 have e3:Real.log L=4*Real.log (Real.sqrt (Real.sqrt L)):=by
  rw [<-hpow,Real.log_pow]
  push_cast
  ring_nf
  rw [hpow]
 rw [e3]
 have:=Real.log_le_sub_one_of_pos hq
 linarith
theorem lJ {u:ℝ} (hu:0≤u):u^4/24≤Real.exp u:=by
 have h:=Real.pow_div_factorial_le_exp u hu 4
 norm_num [Nat.factorial] at h
 linarith
theorem m7 {L:ℝ} (hL:100000000≤L) (R:ℕ) (hv:Real.sqrt L≤R)
  (hz:(R:ℝ)≤Real.sqrt L+1):2*Real.exp 1*(Real.log (120*L)+6)≤2*R/\4*(1/2:ℝ)^(2*R)≤1/(200*L)/\
  2*(2*R+1)*Real.exp (121*L*(2*R+1))<Real.exp (L^2)/(60*L):=by
 obtain ⟨hJ,hK,hq⟩:=lQ hL
 have e3:0<L:=by linarith
 have he:Real.exp 1<3:=lt_trans Real.exp_one_lt_d9 (by norm_num)
 have hM:=Real.sq_sqrt e3.le
 have hH:=Real.sq_sqrt (Real.sqrt_nonneg L)
 refine ⟨?_, ?_, ?_⟩
 ·
  have hl:=l6 e3
  have f1:Real.log (120*L)=Real.log 120+Real.log L:=
   Real.log_mul (by norm_num) e3.ne'
  have h6:Real.log 120<5:=by
   rw [Real.log_lt_iff_lt_exp (by norm_num)]
   have g1:=Real.exp_one_gt_d9
   have hpow:Real.exp 5=Real.exp 1^5:=by
    rw [<-Real.exp_nat_mul];norm_num
   have h5:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤2.7182818283) g1.le 5
   rw [hpow]
   norm_num at h5
   linarith
  rw [f1]
  have g2:=Real.exp_pos 1
  have hC:0≤Real.sqrt (Real.sqrt L):=Real.sqrt_nonneg _
  have hbound:Real.log 120+Real.log L+6≤11+4*Real.sqrt (Real.sqrt L):=by linarith
  have f2:0≤Real.log 120+Real.log L+6:=by
   have:0≤Real.log L:=Real.log_nonneg (by linarith)
   have:0≤Real.log 120:=Real.log_nonneg (by norm_num)
   linarith
  calc 2*Real.exp 1*(Real.log 120+Real.log L+6)
    ≤2*3*(11+4*Real.sqrt (Real.sqrt L)):=by
        apply mul_le_mul (by linarith) hbound f2 (by norm_num)
   _≤2*Real.sqrt L:=by nlinarith
   _≤2*R:=by linarith
 ·
  have h4:(1/2:ℝ)^(2*R)=1/4^R:=by
   rw [pow_mul,one_div_pow,one_div_pow];norm_num
  rw [h4,mul_one_div]
  have h3:Real.exp R≤4^R:=by
   rw [<-Real.exp_one_pow]
   exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) R
  have hu:=lJ (show (0:ℝ)≤R by positivity)
  have hB:(R:ℝ)^4≥L^2:=by
   have:L≤(R:ℝ)^2:=by nlinarith
   nlinarith
  have hn:800*L≤4^R:=by
   have:800*L≤L^2/24:=by nlinarith
   linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith
 ·have hA:(2*R+1:ℝ)≤3*Real.sqrt L:=by linarith
  have hh:(2*R+1:ℝ)≤L/1000:=by linarith
  have ea:121*L*(2*R+1)≤L^2/2:=by nlinarith
  have eb:=Real.exp_le_exp.mpr ea
  have h7:=Real.quadratic_le_exp_of_nonneg (show (0:ℝ)≤L^2/2 by positivity)
  have e4:Real.exp (L^2)=Real.exp (L^2/2)*Real.exp (L^2/2):=by
   rw [<-Real.exp_add];ring_nf
  rw [lt_div_iff₀ (by positivity),e4]
  have hE:=Real.exp_pos (L^2/2)
  have ht:(960:ℝ)<L^2:=by nlinarith
  have hF:120*L^2<(L^2/2)^2/2:=by
   have hm:=mul_pos (by positivity:(0:ℝ)<L^2) (by linarith:(0:ℝ)<L^2-960)
   nlinarith
  have hr:120*L^2<Real.exp (L^2/2):=by nlinarith
  have ho:2*(2*R+1)*Real.exp (121*L*(2*R+1))≤
    2*L*Real.exp (L^2/2):=by
   have h0:(0:ℝ)≤2*(2*R+1):=by positivity
   calc 2*(2*R+1)*Real.exp (121*L*(2*R+1))
     ≤2*(2*R+1)*Real.exp (L^2/2):=mul_le_mul_of_nonneg_left eb h0
    _≤2*L*Real.exp (L^2/2):=by
         apply mul_le_mul_of_nonneg_right _ hE.le
         linarith
  nlinarith
theorem fW: ∀ᶠ N:ℝ in atTop,100000000≤L N/\1000≤O N/\1<N/\Real.exp (L N)=O N/\Real.exp (O N)=N/\L N^2≤O N/4/\200*L N≤O N/\200*Real.log (O N)≤O N:=by
 have e3:=bt.eventually_ge_atTop (100000000:ℝ)
 have e4:=b2.eventually_ge_atTop (1000:ℝ)
 have h1:=b2.eventually lF
 have h2:=b2.eventually lT
 filter_upwards [e3,e4,h1,h2,eventually_gt_atTop (1:ℝ)] with N hL hl h1 h2 hN
 refine ⟨hL,hl,hN,bP (by linarith),bZ (by linarith),h1, ?_,h2⟩
 exact h2
theorem kT (m:ℕ) (hm:0< m):(Nat.log 2 m:ℝ)*Real.log 2≤Real.log m:=by
 have h:=Nat.pow_log_le_self 2 hm.ne'
 have hR:((2:ℝ)^Nat.log 2 m)≤ m:=by exact_mod_cast h
 have:=Real.log_le_log (by positivity) hR
 rwa [Real.log_pow] at this
end
end o.U
end E1212SupportScale
section E1212Support
namespace o.U
noncomputable section
open Filter Real
theorem gj (w:ℕ) (hw:2≤w):1/(3*Real.log w)≤au (Nat.primesLE w):=by
 have h:=bj.dJ.l8 w hw
 unfold au
 convert h using 2
 first
  | rfl
  | (ext p;simp [Nat.mem_primesLE,Nat.lt_succ_iff];try tauto)
theorem gk (W:ℕ) (hW:1≤W):au (Nat.primesLE W)≤1/Real.log (W+1):=by
 have h:=bj.dG.gh W
 have e4:0<Real.log ((W:ℝ)+1):=Real.log_pos (by
  have:(1:ℝ)≤W:=by exact_mod_cast hW
  linarith)
 have eb:au (Nat.primesLE W)*
   ∏p∈Nat.primesLE W,(p:ℝ)/((p:ℝ)-1)=1:=by
  unfold au
  rw [<-Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro p hp
  have e3:(2:ℝ)≤p:=by exact_mod_cast (Nat.two_le_of_mem_primesLE hp)
  have ea:(p:ℝ)-1≠0:=by linarith
  field_simp
  try exact div_self ea
 have hV:0≤au (Nat.primesLE W):=by
  unfold au
  apply Finset.prod_nonneg
  intro p hp
  have e3:(2:ℝ)≤p:=by exact_mod_cast (Nat.two_le_of_mem_primesLE hp)
  have:(p:ℝ)⁻¹≤1/2:=by
   rw [inv_eq_one_div];exact one_div_le_one_div_of_le (by norm_num) e3
  linarith
 rw [le_div_iff₀ e4]
 nlinarith
theorem dN (w:ℕ) (hw:2≤w):ad (Nat.primesLE w)≤Real.log (Real.log w)+4:=by
 have h:=bj.dR.lj w hw
 unfold ad
 simpa [one_div] using h
theorem la {LL:ℝ} (e3:0<LL):1/(60*LL)+1/(100*LL)+1/(200*LL)≤1/(30*LL):=by
 have e1:1/(60*LL)+1/(100*LL)+1/(200*LL)=
   (1/60+1/100+1/200)*LL⁻¹:=by ring
 have e2:1/(30*LL)=(1/30)*LL⁻¹:=by ring
 rw [e1,e2]
 exact mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.mpr e3.le)
theorem lk (R a b W:ℕ) (LL:ℝ)
  (ha:((a:ℕ):ℝ)+1≤(W:ℝ)+2) (hb:((b:ℕ):ℝ)+1≤(W:ℝ)+2)
  (e3:(W:ℝ)+2≤Real.exp (121*LL)):
  (((2*R)*(a+1)^(2*R):ℕ):ℝ)+(((2*R+1)*(b+1)^(2*R+1):ℕ):ℝ)≤
   2*(2*R+1)*Real.exp (121*LL*(2*R+1)):=by
 push_cast
 have e4:(1:ℝ)≤(W:ℝ)+2:=by
  have:(0:ℝ)≤W:=Nat.cast_nonneg _
  linarith
 have hpow:((W:ℝ)+2)^(2*R+1)≤Real.exp (121*LL*(2*R+1)):=by
  calc ((W:ℝ)+2)^(2*R+1)≤Real.exp (121*LL)^(2*R+1):=
     pow_le_pow_left₀ (by linarith) e3 _
   _=Real.exp (121*LL*(2*R+1)):=by
        rw [<-Real.exp_nat_mul];push_cast;ring_nf
 have e1:((a:ℝ)+1)^(2*R)≤((W:ℝ)+2)^(2*R+1):=
  (pow_le_pow_left₀ (by positivity) ha _).trans
   (pow_le_pow_right₀ e4 (by omega))
 have e2:((b:ℝ)+1)^(2*R+1)≤((W:ℝ)+2)^(2*R+1):=
  pow_le_pow_left₀ (by positivity) hb _
 have f2:(0:ℝ)≤R:=Nat.cast_nonneg _
 have ea:=mul_le_mul_of_nonneg_left (e1.trans hpow) (by positivity:(0:ℝ)≤2*R)
 have eb:=mul_le_mul_of_nonneg_left (e2.trans hpow) (by positivity:(0:ℝ)≤2*R+1)
 have f1:=Real.exp_pos (121*LL*(2*R+1))
 linarith
set_option maxHeartbeats 1600000 in
theorem kM: ∀ᶠ N:ℝ in atTop, ∀(lower s:ℕ),1<lower->lower+ar N-1≤Nat.floor (4*N)->sW N<s-> ∃v,s≤v/\v<s+aS N/\(∃a b:ℕ,1<a/\1<b/\v=a*b)/\ ∀y,lower≤y->y<lower+ar N->Nat.Coprime v y:=by
 filter_upwards [fW] with N n6
 obtain ⟨hL,hl,hN,eb,o3,o8,nM, _⟩:=n6
 intro lower s nC o9 hs
 classical
 set ℓ:=O N with nQ
 set LL:=L N with nV
 set B:=ar N with hB
 set w:=sw N with hn
 set W:=sW N with e4
 set R:=sR N with nH
 set T:=aS N with nI
 set M:=Nat.floor (4*N) with nG
 have hS:0<LL:=by linarith
 have nB:0<ℓ:=by linarith
 have hh:(w:ℝ)≤ℓ^5:=Nat.floor_le (by positivity)
 have nK:ℓ^5-1<(w:ℝ):=by
  have:=Nat.lt_floor_add_one (ℓ^5)
  rw [hn];unfold sw;linarith
 have nL:(1000:ℝ)^5≤ℓ^5:=pow_le_pow_left₀ (by norm_num) hl 5
 have hH:ℓ^5/2≤(w:ℝ):=by linarith
 have ho:(2:ℝ)≤w:=by linarith
 have f1:2≤w:=by exact_mod_cast ho
 have e3:(0:ℝ)<w:=by linarith
 have g1:Real.log ℓ=LL:=by rw [<-eb,Real.log_exp]
 have nA:Real.log w≤5*LL:=by
  have:=Real.log_le_log e3 hh
  rw [Real.log_pow,g1] at this
  push_cast at this
  linarith
 have ny:5*LL-1≤Real.log w:=by
  have h1:=Real.log_le_log (by positivity) hH
  rw [Real.log_div (by positivity) (by norm_num),Real.log_pow] at h1
  have h2:Real.log 2<1:=by
   have:=Real.log_two_lt_d9;linarith
  rw [g1] at h1
  push_cast at h1
  linarith
 have hv:0<Real.log w:=Real.log_pos (by linarith)
 have hR:0≤Real.sqrt LL:=Real.sqrt_nonneg _
 have nc:Real.sqrt LL≤R:=Nat.le_ceil _
 have nd:(R:ℝ)≤Real.sqrt LL+1:=(Nat.ceil_lt_add_one hR).le
 obtain ⟨nZ,o0,ni⟩:=m7 hL R nc nd
 have ht:Real.exp (LL^2)≤T:=Nat.le_ceil _
 let E:=(c4 lower B).filter fun q=>w<q
 let Q1:=Nat.primesLE w∪E
 let Q2:=Nat.primesLE W
 have h0:Disjoint (Nat.primesLE w) E:=by
  rw [Finset.disjoint_left]
  intro q hq nn
  have h1:=Nat.le_of_mem_primesLE hq
  have h2:=(Finset.mem_filter.mp nn).2
  omega
 have f2: ∀q∈E,q.Prime:=fun q hq=>
  iV (Finset.mem_filter.mp hq).1
 have hz: ∀q∈Q1,q.Prime:=by
  intro q hq
  rcases Finset.mem_union.mp hq with h | h
  ·exact Nat.prime_of_mem_primesLE h
  ·exact f2 q h
 have hA: ∀q∈Q2,q.Prime:=fun q hq=>Nat.prime_of_mem_primesLE hq
 have nF:1≤B:=by
  have:(1:ℝ)≤B:=by
   have h:=Nat.le_ceil (10000*ℓ^2)
   have:(1:ℝ)≤10000*ℓ^2:=by nlinarith
   rw [hB];unfold ar;linarith
  exact_mod_cast this
 have na:(B:ℝ)≤10000*ℓ^2+1:=by
  rw [hB];unfold ar
  exact (Nat.ceil_lt_add_one (by positivity)).le
 have g2:0<M:=by omega
 have hJ:E.card≤B*Nat.log 2 M:=
  (Finset.card_filter_le _ _).trans
   (ky lower B M (by omega) (by omega))
 have h7:(Nat.log 2 M:ℝ)≤2*ℓ:=by
  have h:=kT M g2
  have nb:(M:ℝ)≤4*N:=Nat.floor_le (by linarith)
  have h7:Real.log M≤Real.log 4+ℓ:=by
   have:=Real.log_le_log (by exact_mod_cast g2) nb
   rwa [Real.log_mul (by norm_num) (by linarith)] at this
  have o5:Real.log 4<2:=by
   rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
   have:=Real.log_two_lt_d9;push_cast;linarith
  have o4:(0.69:ℝ)<Real.log 2:=by have:=Real.log_two_gt_d9;linarith
  have o7:(0:ℝ)≤Nat.log 2 M:=Nat.cast_nonneg _
  nlinarith
 have hK:(E.card:ℝ)≤30000*ℓ^3:=by
  have h1:(E.card:ℝ)≤B*Nat.log 2 M:=by exact_mod_cast hJ
  have h2:(B:ℝ)*Nat.log 2 M≤(10000*ℓ^2+1)*(2*ℓ):=
   mul_le_mul na h7 (Nat.cast_nonneg _) (by positivity)
  nlinarith
 have hr:(E.card:ℝ)/w≤1/2:=by
  have n1:(120000:ℝ)≤ℓ^2:=by
   have o6:(1000:ℝ)*1000≤ℓ*ℓ:=mul_le_mul hl hl (by norm_num) (by linarith)
   rw [sq];linarith
  have n2:(0:ℝ)≤ℓ^3:=by positivity
  have h5:ℓ^3*120000≤ℓ^3*ℓ^2:=mul_le_mul_of_nonneg_left n1 n2
  have nR:ℓ^5=ℓ^3*ℓ^2:=by ring
  have o1:(E.card:ℝ)≤(w:ℝ)/2:=by linarith
  rw [div_le_iff₀ e3]
  linarith
 have nW:ad E≤1/2:=
  (ln E w (by omega) (fun q hq=>(Finset.mem_filter.mp hq).2.le)).trans hr
 have nN:=dn E
 have nX:=dN w f1
 have nx:Real.log (Real.log w)≤Real.log (120*LL):=
  Real.log_le_log hv (by linarith)
 have nf:ad Q1≤Real.log (120*LL)+6:=by
  rw [lO _ _ h0];linarith
 have hT:0≤ad Q1:=dn _
 have n5:2≤W:=by
  rw [e4];unfold sW
  calc 2≤w:=f1
   _≤w^24:=Nat.le_self_pow (by norm_num) w
 have ea:Real.log W=24*Real.log w:=by
  rw [e4];unfold sW;push_cast;rw [Real.log_pow];push_cast;ring
 have ng:ad Q2≤Real.log (120*LL)+6:=by
  have h:=dN W n5
  have hC:0<Real.log W:=by rw [ea];positivity
  have:Real.log (Real.log W)≤Real.log (120*LL):=Real.log_le_log hC (by rw [ea];linarith)
  linarith
 have hV:0≤ad Q2:=dn _
 have o2:(1:ℝ)≤Real.exp 1:=by
  have:=Real.add_one_le_exp (1:ℝ);linarith
 have nD:2*Real.exp 1*ad Q1≤2*R:=by
  have:=mul_le_mul_of_nonneg_left nf (by positivity:(0:ℝ)≤2*Real.exp 1)
  linarith
 have nE:2*Real.exp 1*ad Q2≤2*R:=by
  have:=mul_le_mul_of_nonneg_left ng (by positivity:(0:ℝ)≤2*Real.exp 1)
  linarith
 have n8:2*ad Q1≤((2*R+1:ℕ):ℝ):=by
  push_cast;nlinarith
 have n9:2*ad Q2≤((2*R+1+1:ℕ):ℝ):=by
  push_cast;nlinarith
 have nT:=dC hT (2*R) (by push_cast;linarith)
 have nU:=dC hV (2*R+1) (by push_cast;linarith)
 have nJ:(1/2:ℝ)^(2*R+1)≤(1/2)^(2*R):=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
 have hu:=gj w f1
 have nY:=kU E (fun q hq=>(f2 q hq).one_lt.le)
 have hV1:1/(30*LL)≤au Q1:=by
  rw [lI _ _ h0]
  have hM:0<1/(3*Real.log w):=by positivity
  have h1:1/(3*Real.log w)*(1/2)≤
    au (Nat.primesLE w)*au E:=
   mul_le_mul hu (by linarith) (by norm_num) (hM.le.trans hu)
  have h2:1/(30*LL)≤1/(3*Real.log w)*(1/2):=by
   rw [div_mul_div_comm,one_mul]
   apply one_div_le_one_div_of_le (by positivity)
   linarith
  linarith
 have hV2:au Q2≤1/(100*LL):=by
  have h:=gk W (by omega)
  have mZ:100*LL≤Real.log ((W:ℝ)+1):=by
   have:Real.log W≤Real.log ((W:ℝ)+1):=Real.log_le_log (by positivity) (by linarith)
   rw [ea] at this
   linarith
  exact h.trans (one_div_le_one_div_of_le (by positivity) mZ)
 have ih:(W:ℝ)+2≤Real.exp (121*LL):=by
  have h1:(W:ℝ)≤Real.exp (120*LL):=by
   rw [e4];unfold sW;push_cast
   calc (w:ℝ)^24≤(ℓ^5)^24:=pow_le_pow_left₀ e3.le hh 24
    _=Real.exp (120*LL):=by
         rw [<-pow_mul,<-eb,<-Real.exp_nat_mul];push_cast;ring_nf
  have h2:Real.exp (121*LL)=Real.exp (120*LL)*Real.exp LL:=by
   rw [<-Real.exp_add];ring_nf
  have h3:(3:ℝ)≤Real.exp LL:=by rw [eb];linarith
  have h4:=Real.exp_pos (120*LL)
  have h5:(1:ℝ)≤Real.exp (120*LL):=Real.one_le_exp (by positivity)
  have h6:=mul_le_mul_of_nonneg_left h3 h4.le
  rw [h2]
  linarith only [h1,h5,h6]
 have hE:((Q1.card:ℕ):ℝ)+1≤(W:ℝ)+2:=by
  have h1:Q1.card≤(Nat.primesLE w).card+E.card:=Finset.card_union_le _ _
  have h2:(Nat.primesLE w).card≤w+1:=by
   unfold Nat.primesLE Nat.primesBelow
   exact (Finset.card_filter_le _ _).trans (by simp)
  have h3:((Q1.card:ℕ):ℝ)≤w+1+E.card:=by
   have:Q1.card≤w+1+E.card:=by omega
   exact_mod_cast this
  have h4:(w:ℝ)+E.card≤W:=by
   rw [e4];unfold sW;rw [<-hn];push_cast
   have nP:(w:ℝ)^2≤(w:ℝ)^24:=
    pow_le_pow_right₀ (by linarith) (by norm_num)
   have nS:(E.card:ℝ)≤w:=by
    have:=(div_le_iff₀ e3).mp hr
    linarith
   have oa:(w:ℝ)*2≤w*w:=mul_le_mul_of_nonneg_left ho e3.le
   have nO:(w:ℝ)^2=w*w:=sq _
   linarith
  linarith
 have hF:((Q2.card:ℕ):ℝ)+1≤(W:ℝ)+2:=by
  have h2:Q2.card≤W+1:=by
   unfold Q2 Nat.primesLE Nat.primesBelow
   exact (Finset.card_filter_le _ _).trans (by simp)
  have:((Q2.card:ℕ):ℝ)≤W+1:=by exact_mod_cast h2
  linarith
 have n3:(((2*R)*(Q1.card+1)^(2*R):ℕ):ℝ)+(((2*R+1)*(Q2.card+1)^(2*R+1):ℕ):ℝ)≤
   2*(2*R+1)*Real.exp (121*LL*(2*R+1)):=lk R Q1.card Q2.card W LL hE hF ih
 have hX:(0:ℝ)<T:=lt_of_lt_of_le (Real.exp_pos _) ht
 have n7:(T:ℝ)*(au Q2+2*ay (ad Q2) (2*R+1))+(((2*R+1)*(Q2.card+1)^(2*R+1):ℕ):ℝ)<
   (T:ℝ)*(au Q1-2*ay (ad Q1) (2*R))-
   (((2*R)*(Q1.card+1)^(2*R):ℕ):ℝ):=by
  have nh:1/(60*LL)≤(au Q1-2*ay (ad Q1) (2*R))-(au Q2+
    2*ay (ad Q2) (2*R+1)):=by
   have hq:=la hS
   linarith
  have n0:=mul_le_mul_of_nonneg_left nh hX.le
  have n4:Real.exp (LL^2)/(60*LL)≤(T:ℝ)*(1/(60*LL)):=by
   rw [mul_one_div]
   exact div_le_div_of_nonneg_right ht (by positivity)
  linarith only [n0,n4,n3,ni]
 obtain ⟨v,np,nq,nr,nt⟩:=jy Q1 Q2 hz hA
  W s T R (fun q hq=>Nat.le_of_mem_primesLE hq) hs n8 n9 n7
 refine ⟨v,np,nq,nt, ?_⟩
 intro y nv nw
 apply Nat.coprime_of_dvd
 intro p hp nj nm
 have hQ:p∈c4 lower B:=
  fG (by omega) nv nw hp nm
 apply nr p _ nj
 by_cases nk:p≤w
 ·exact Finset.mem_union_left _ (Nat.mem_primesLE.mpr ⟨nk,hp⟩)
 ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hQ,by omega⟩)
theorem kv: ∀ᶠ N:ℝ in atTop,sW N+aS N+1≤Nat.floor (N/2):=by
 filter_upwards [fW,eJ 8 120]
  with N eb g1
 obtain ⟨hL,hl,hN,h5,e3,f1,g2, _⟩:=eb
 have h6:0≤O N:=by linarith
 have f2:(sw N:ℝ)≤O N^5:=Nat.floor_le (by positivity)
 have h7:(sW N:ℝ)≤O N^120:=by
  unfold sW;push_cast
  calc (sw N:ℝ)^24≤(O N^5)^24:=pow_le_pow_left₀ (Nat.cast_nonneg _) f2 24
   _=O N^120:=by ring
 have h4:(aS N:ℝ)≤Real.exp (O N/4)+1:=by
  unfold aS
  have:=(Nat.ceil_lt_add_one (Real.exp_pos (L N^2)).le).le
  have h2:Real.exp (L N^2)≤Real.exp (O N/4):=Real.exp_le_exp.mpr f1
  linarith
 have h3:8*Real.exp (O N/4)≤N:=by
  refine le_trans ?_ e3.le
  have e4:Real.exp (O N)=Real.exp (O N/4)*Real.exp (O N*(3/4)):=by
   rw [<-Real.exp_add];ring_nf
  have h1:=Real.add_one_le_exp (O N*(3/4))
  have hE:=Real.exp_pos (O N/4)
  rw [e4]
  nlinarith
 have h0:16≤N:=by
  have:=Real.add_one_le_exp (O N)
  rw [e3] at this;linarith
 have ea:((sW N+aS N+1:ℕ):ℝ)≤N/2:=by
  push_cast
  linarith
 exact Nat.le_floor ea
theorem k1: ∀ᶠ N:ℝ in atTop, ∀(lower x:ℕ),1<lower->lower+ar N-1≤Nat.floor (4*N)->Nat.floor (N/2)≤x-> ∃e4 e3:ℕ,e4<x/\x<e3/\e4<e3/\x≤e4+aS N/\e3≤x+aS N/\(∀y,lower≤y->y<lower+ar N->a1 {x:=e4,y:=y})/\(∀y,lower≤y->y<lower+ar N->a1 {x:=e3,y:=y}):=by
 filter_upwards [kM,kv] with N f1 h6
 intro lower x ea eb hx
 obtain ⟨e4,hl,hn,h3,g1⟩:=
  f1 lower (x-aS N) ea eb (by omega)
 obtain ⟨e3,h7,hh,h0,f2⟩:=f1 lower (x+1) ea eb (by omega)
 have safe: ∀v,Composite v->(∀y,lower≤y->y<lower+ar N->Nat.Coprime v y)->
   ∀y,lower≤y->y<lower+ar N->a1 {x:=v,y:=y}:=by
  intro v hv g2 y h4 h5
  obtain ⟨a,b,ha,hb,rfl⟩:=hv
  refine ⟨?_, ?_,g2 y h4 h5,Or.inl ⟨a,b,ha,hb,rfl⟩⟩
  ·show 1<a*b
   nlinarith
  ·show 1<y
   omega
 refine ⟨e4,e3,by omega,by omega,by omega,by omega,by omega,safe e4 h3 g1,safe e3 h0 f2⟩
end
end o.U
end E1212Support
section AlgebraicCorridorBlockSelection
namespace o
noncomputable section
def f6 (lower B n:ℕ):ℕ:=(n-lower)/B
noncomputable def c1
  (z:ℝ) (lower T:ℕ):Finset ℕ:=by
 classical
 exact ((Finset.range T).image (fun i=>lower+i)).filter
  (fun n=>Composite n/\aF z n)
theorem ds
  {z:ℝ} {lower T n:ℕ}:
  n∈c1 z lower T↔
   lower≤n/\n<lower+T/\Composite n/\aF z n:=by
 classical
 simp only [c1,Finset.mem_filter,Finset.mem_image,Finset.mem_range]
 constructor
 ·rintro ⟨⟨i,hi,rfl⟩,hcomp,e3⟩
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hi _,hcomp,e3⟩
 ·rintro ⟨e4,ea,hcomp,e3⟩
  refine ⟨?_,hcomp,e3⟩
  have hi:n-lower<T:=by omega
  exact ⟨n-lower,hi,by omega⟩
theorem jz
  {lower T B r:ℕ} (candidates:Finset ℕ)
  (hB:0<B) (g1:0<T/B)
  (f1: ∀n∈candidates,lower≤n/\n<lower+(T/B)*B)
  (h3:(T/B)*r≤candidates.card):
  ∃e3:ℕ,e3<T/B/\ ∃row:Fin r->ℕ,Function.Injective row/\(∀i,row i∈candidates)/\(∀i,lower+e3*B≤row i/\row i<lower+(e3+1)*B):=by
 classical
 let blocks:=Finset.range (T/B)
 let bucket:ℕ->ℕ:=f6 lower B
 have h5: ∀n∈candidates,bucket n∈blocks:=by
  intro n hn
  have hh:=f1 n hn
  apply Finset.mem_range.mpr
  apply (Nat.div_lt_iff_lt_mul hB).2
  try dsimp [bucket,f6]
  omega
 have f2:blocks.Nonempty:=by
  refine ⟨0, ?_⟩
  simp [blocks,g1]
 have g2:blocks.card*r≤candidates.card:=by
  simpa [blocks] using h3
 obtain ⟨j,hj,e4⟩:=
  Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
   (s:=candidates) (t:=blocks) (f:=bucket)
   h5 f2 g2
 let fiber:=candidates.filter (fun n=>bucket n=j)
 let row:Fin r->ℕ:=fiber.orderEmbOfCardLe e4
 have eb: ∀i,row i∈fiber:=by
  intro i
  exact Finset.orderEmbOfCardLe_mem fiber e4 i
 refine ⟨j,Finset.mem_range.mp hj,row,(fiber.orderEmbOfCardLe e4).injective, ?_, ?_⟩
 ·intro i
  exact (Finset.mem_filter.mp (eb i)).1
 ·intro i
  have ea:=Finset.mem_filter.mp (eb i)
  have h7:=f1 (row i) ea.1
  have h6:(row i-lower)/B=j:=by
   simpa [bucket,f6] using ea.2
  have hl:=Nat.mod_lt (row i-lower) hB
  have h0:=Nat.mod_add_div (row i-lower) B
  rw [h6,Nat.mul_comm B j] at h0
  have h4:(j+1)*B=j*B+B:=by ring
  rw [h4]
  constructor<;>omega
theorem im
  {z:ℝ} {lower T B r:ℕ}
  (hB:0<B) (f2:0<T/B)
  (g1:(T/B)*r≤
   (c1 z lower ((T/B)*B)).card):
  ∃e3:ℕ, ∃row:Fin r->ℕ,Function.Injective row/\(lower≤e3/\e3+B≤lower+T)/\(∀i,e3≤row i/\row i<e3+B)/\(∀i,Composite (row i))/\(∀i,aF z (row i)):=by
 let candidates:=c1 z lower ((T/B)*B)
 have h0: ∀n∈candidates,
   lower≤n/\n<lower+(T/B)*B:=by
  intro n hn
  have ea:=ds.mp hn
  exact ⟨ea.1,ea.2.1⟩
 obtain ⟨j,hj,row,h6,e4,f1⟩:=jz candidates hB f2 h0 g1
 let e3:=lower+j*B
 have h4: ∀i,e3≤row i/\row i<e3+B:=by
  intro i
  have hi:=f1 i
  dsimp [e3]
  have hmul:(j+1)*B=j*B+B:=by ring
  rw [hmul] at hi
  omega
 have eb:lower≤e3/\e3+B≤lower+T:=by
  dsimp [e3]
  constructor
  ·omega
  ·have g2:j+1≤T/B:=by omega
   have hmul:=Nat.mul_le_mul_right B g2
   have h7:(T/B)*B≤T:=Nat.div_mul_le_self T B
   have h5:(j+1)*B=j*B+B:=by ring
   rw [h5] at hmul
   omega
 have hcomp: ∀i,Composite (row i):=by
  intro i
  exact (ds.mp (e4 i)).2.2.1
 have h3: ∀i,aF z (row i):=by
  intro i
  exact (ds.mp (e4 i)).2.2.2
 exact ⟨e3,row,h6,eb,h4,hcomp,h3⟩
end
end o
end AlgebraicCorridorBlockSelection
section E1212Rows
namespace o.U
noncomputable section
open Filter Real
theorem lg:Tendsto (fun N:ℝ=>O N/L N) atTop atTop:=by
 have e3:=(Real.tendsto_exp_div_pow_atTop 1).comp bt
 apply e3.congr'
 filter_upwards [ao] with N e4
 simp only [Function.comp_apply,pow_one,bP (zero_lt_one.trans_le e4.2.1)]
theorem lD:Tendsto (fun N:ℝ=>Real.log (z N)) atTop atTop:=by
 have e4:=lg.const_mul_atTop
  (show (0:ℝ)<1/1000 by norm_num)
 apply e4.congr'
 filter_upwards [ao] with N e3
 have hu:0<u N:=by unfold u;nlinarith [e3.2.2]
 rw [cL (zero_lt_one.trans e3.1) hu]
 unfold u
 field_simp [show L N≠0 by exact (zero_lt_one.trans_le e3.2.2).ne']
theorem lU:Tendsto z atTop atTop:=by
 have e4:=Real.tendsto_exp_atTop.comp lD
 apply e4.congr'
 filter_upwards [ao] with N e3
 have hu:0<u N:=by unfold u;nlinarith [e3.2.2]
 simp only [Function.comp_apply]
 rw [Real.exp_log (cq (zero_lt_one.trans e3.1) hu)]
def fh (N:ℝ):ℕ:=Nat.floor (z N)
def dp (N:ℝ):ℕ:=fh N^24
def m8 (N:ℝ):ℕ:=Nat.ceil (3*(L N+8))
theorem lN: ∀ᶠ t:ℝ in atTop,1000000*Real.log t≤t:=by
 have h:=Real.isLittleO_log_id_atTop.bound (show (0:ℝ)<1/1000000 by norm_num)
 filter_upwards [h,eventually_ge_atTop (1:ℝ)] with t ht h1
 have e3:0≤Real.log t:=Real.log_nonneg h1
 simp only [Real.norm_eq_abs,id] at ht
 rw [abs_of_nonneg e3,abs_of_nonneg (by linarith)] at ht
 linarith
theorem g4: ∀ᶠ N:ℝ in atTop,100000000≤L N/\100000≤O N/\1<N/\Real.exp (L N)=O N/\Real.exp (O N)=N/\1000000*L N≤O N:=by
 have e3:=bt.eventually_ge_atTop (100000000:ℝ)
 have e4:=b2.eventually_ge_atTop (100000:ℝ)
 have h2:=b2.eventually lN
 filter_upwards [e3,e4,h2,eventually_gt_atTop (1:ℝ)] with N hL hl h2 hN
 exact ⟨hL,hl,hN,bP (by linarith),bZ (by linarith),h2⟩
set_option maxHeartbeats 1600000 in
theorem jn: ∀ᶠ N:ℝ in atTop, ∀(lower T:ℕ),Nat.floor (N/2)≤lower->N^(9/10:ℝ)≤(T:ℝ)->0<T/ar N/\(T/ar N)*Y N≤
    (c1 (z N) lower ((T/ar N)*ar N)).card:=by
 filter_upwards [g4] with N nJ
 obtain ⟨hL,hl,hN,o0,hV,nV⟩:=nJ
 intro lower T ng hT
 classical
 set ℓ:=O N with nQ
 set LL:=L N with oy
 set B:=ar N with hB
 set w:=fh N with nC
 set W:=dp N with f2
 set r:=m8 N with oi
 have nk:0<LL:=by linarith
 have ea:0<ℓ:=by linarith
 have hu:u N=1000*LL:=rfl
 set lam:=ℓ/(1000*LL) with eb
 have ob:1000≤lam:=by
  rw [eb,le_div_iff₀ (by positivity)];linarith
 have hF:lam≤ℓ:=by
  rw [eb,div_le_iff₀ (by positivity)]
  have:=mul_le_mul_of_nonneg_left (show (1:ℝ)≤1000*LL by linarith) ea.le
  linarith
 have hz:z N=Real.exp lam:=by
  unfold z
  rw [Real.rpow_def_of_pos (by linarith),hu]
  congr 1
  simp only [eb,nQ,O]
  ring
 have nP:(4:ℝ)≤z N:=by
  rw [hz]
  have:=Real.add_one_le_exp lam
  linarith
 have hH:(w:ℝ)≤z N:=Nat.floor_le (by linarith)
 have oj:z N-1<(w:ℝ):=by
  have:=Nat.lt_floor_add_one (z N)
  rw [nC];unfold fh;linarith
 have nc:z N/2≤(w:ℝ):=by linarith
 have nO:(2:ℝ)≤w:=by linarith
 have hA:2≤w:=by exact_mod_cast nO
 have hJ:(0:ℝ)<w:=by linarith
 have n6:Real.log w≤lam:=by
  have:=Real.log_le_log hJ hH
  rwa [hz,Real.log_exp] at this
 have o8:lam-1≤Real.log w:=by
  have h1:=Real.log_le_log (by positivity) nc
  rw [Real.log_div (by positivity) (by norm_num),hz,Real.log_exp] at h1
  have h2:Real.log 2<1:=by
   have:=Real.log_two_lt_d9;linarith
  linarith
 have n2:0<Real.log w:=by linarith
 let Q1:=Nat.primesLE w
 let Q2:=Nat.primesLE W
 have n3: ∀q∈Q1,q.Prime:=fun q hq=>Nat.prime_of_mem_primesLE hq
 have hC: ∀q∈Q2,q.Prime:=fun q hq=>Nat.prime_of_mem_primesLE hq
 have nH:2≤W:=by
  rw [f2];unfold dp
  calc 2≤w:=hA
   _≤w^24:=Nat.le_self_pow (by norm_num) w
 have hh:Real.log W=24*Real.log w:=by
  rw [f2];unfold dp;push_cast;rw [Real.log_pow];push_cast;ring
 have nW:ad Q1≤LL+8:=by
  have h:=dN w hA
  have:Real.log (Real.log w)≤LL:=(Real.log_le_log n2 (n6.trans hF)).trans (le_of_eq rfl)
  linarith
 have nX:ad Q2≤LL+8:=by
  have h:=dN W nH
  have n5:0<Real.log W:=by rw [hh];positivity
  have oq:Real.log (Real.log W)≤Real.log 24+LL:=by
   have h1:Real.log W≤24*ℓ:=by rw [hh];linarith
   have:=Real.log_le_log n5 h1
   rwa [Real.log_mul (by norm_num) (by linarith)] at this
  have om:Real.log 24<4:=by
   rw [Real.log_lt_iff_lt_exp (by norm_num)]
   have h2:=Real.quadratic_le_exp_of_nonneg (show (0:ℝ)≤2 by norm_num)
   have e4:Real.exp 4=Real.exp 2*Real.exp 2:=by
    rw [<-Real.exp_add];norm_num
   have oo:=mul_le_mul h2 h2 (by norm_num) (Real.exp_pos 2).le
   rw [e4]
   linarith
  linarith
 have h0:=dn Q1
 have h7:=dn Q2
 have hS:Real.exp 1<3:=lt_trans Real.exp_one_lt_d9 (by norm_num)
 have hR:(1:ℝ)≤Real.exp 1:=by
  have:=Real.add_one_le_exp (1:ℝ);linarith
 have mZ:3*(LL+8)≤(r:ℝ):=Nat.le_ceil _
 have oC:(r:ℝ)≤3*(LL+8)+1:=(Nat.ceil_lt_add_one (by positivity)).le
 have nt:=mul_le_mul_of_nonneg_right hS.le h0
 have nv:=mul_le_mul_of_nonneg_right hS.le h7
 have nq:=mul_le_mul_of_nonneg_right hR h0
 have nr:=mul_le_mul_of_nonneg_right hR h7
 have ni:2*Real.exp 1*ad Q1≤2*r:=by
  linarith only [nt,nW,mZ]
 have nj:2*Real.exp 1*ad Q2≤2*r:=by
  linarith only [nv,nX,mZ]
 have nM:2*ad Q1≤((2*r+1:ℕ):ℝ):=by
  push_cast;linarith only [nq,ni]
 have nN:2*ad Q2≤((2*r+1+1:ℕ):ℝ):=by
  push_cast;linarith only [nr,nj]
 have ow:=dC h0 (2*r) (by push_cast;linarith)
 have ox:=dC h7 (2*r+1) (by push_cast;linarith)
 have og:(1/2:ℝ)^(2*r+1)≤(1/2)^(2*r):=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
 have o9:4*(1/2:ℝ)^(2*r)≤1/(30*lam):=by
  have h4:(1/2:ℝ)^(2*r)=1/4^r:=by
   rw [pow_mul,one_div_pow,one_div_pow];norm_num
  rw [h4,mul_one_div]
  have oe:Real.exp r≤4^r:=by
   rw [<-Real.exp_one_pow]
   exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) r
  have o6:Real.exp (3*LL)≤Real.exp r:=Real.exp_le_exp.mpr (by linarith)
  have o3:Real.exp (3*LL)=ℓ^3:=by
   rw [<-o0,<-Real.exp_nat_mul];push_cast;ring_nf
  rw [o3] at o6
  have od:120*ℓ≤ℓ^3:=by
   have n1:(100000:ℝ)*100000≤ℓ*ℓ:=mul_le_mul hl hl (by norm_num) (by linarith)
   have nT:(120:ℝ)≤ℓ^2:=by rw [sq];linarith
   have ot:=mul_le_mul_of_nonneg_left nT ea.le
   have e3:ℓ^3=ℓ*ℓ^2:=by ring
   linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith
 have hV1:1/(3*lam)≤au Q1:=
  (one_div_le_one_div_of_le (by positivity) (by linarith)).trans (gj w hA)
 have hV2:au Q2≤1/(20*lam):=by
  have h:=gk W (by omega)
  have ny:20*lam≤Real.log ((W:ℝ)+1):=by
   have:Real.log W≤Real.log ((W:ℝ)+1):=Real.log_le_log (by positivity) (by linarith)
   rw [hh] at this
   linarith
  exact h.trans (one_div_le_one_div_of_le (by positivity) ny)
 have nm:(W:ℝ)+2≤Real.exp (25*lam):=by
  have h1:(W:ℝ)≤Real.exp (24*lam):=by
   rw [f2];unfold dp;push_cast
   calc (w:ℝ)^24≤(z N)^24:=pow_le_pow_left₀ hJ.le hH 24
    _=Real.exp (24*lam):=by
         rw [hz,<-Real.exp_nat_mul];push_cast;ring_nf
  have h2:Real.exp (25*lam)=Real.exp (24*lam)*Real.exp lam:=by
   rw [<-Real.exp_add];ring_nf
  have h3:(4:ℝ)≤Real.exp lam:=by rw [<-hz];exact nP
  have h5:(1:ℝ)≤Real.exp (24*lam):=Real.one_le_exp (by positivity)
  have h6:=mul_le_mul_of_nonneg_left h3 (Real.exp_pos (24*lam)).le
  rw [h2]
  linarith only [h1,h5,h6]
 have n7:((Q1.card:ℕ):ℝ)+1≤(W:ℝ)+2:=by
  have h2:Q1.card≤w+1:=by
   unfold Q1 Nat.primesLE Nat.primesBelow
   exact (Finset.card_filter_le _ _).trans (by simp)
  have h3:w≤W:=by
   rw [f2];unfold dp;exact Nat.le_self_pow (by norm_num) w
  have:Q1.card+1≤W+2:=by omega
  exact_mod_cast this
 have n8:((Q2.card:ℕ):ℝ)+1≤(W:ℝ)+2:=by
  have h2:Q2.card≤W+1:=by
   unfold Q2 Nat.primesLE Nat.primesBelow
   exact (Finset.card_filter_le _ _).trans (by simp)
  have:((Q2.card:ℕ):ℝ)≤W+1:=by exact_mod_cast h2
  linarith
 have n0:(2*r+1:ℝ)≤7*LL:=by linarith
 have nF:(((2*r)*(Q1.card+1)^(2*r):ℕ):ℝ)+(((2*r+1)*(Q2.card+1)^(2*r+1):ℕ):ℝ)≤
   Real.exp (ℓ/5):=by
  push_cast
  have nn:(1:ℝ)≤(W:ℝ)+2:=by linarith
  have hpow:((W:ℝ)+2)^(2*r+1)≤Real.exp (ℓ*(7/40)):=by
   calc ((W:ℝ)+2)^(2*r+1)≤Real.exp (25*lam)^(2*r+1):=
      pow_le_pow_left₀ (by linarith) nm _
    _=Real.exp (25*lam*(2*r+1)):=by
         rw [<-Real.exp_nat_mul];push_cast;ring_nf
    _≤Real.exp (ℓ*(7/40)):=by
         apply Real.exp_le_exp.mpr
         have:25*lam*(2*r+1)≤25*lam*(7*LL):=mul_le_mul_of_nonneg_left n0 (by positivity)
         have hl:25*lam*(7*LL)=ℓ*(7/40):=by
          rw [eb];field_simp;ring
         linarith
  have e1:((Q1.card:ℝ)+1)^(2*r)≤((W:ℝ)+2)^(2*r+1):=
   (pow_le_pow_left₀ (by positivity) n7 _).trans
    (pow_le_pow_right₀ nn (by omega))
  have e2:((Q2.card:ℝ)+1)^(2*r+1)≤((W:ℝ)+2)^(2*r+1):=
   pow_le_pow_left₀ (by positivity) n8 _
  have nR:=mul_le_mul_of_nonneg_left (e1.trans hpow) (by positivity:(0:ℝ)≤2*r)
  have nS:=mul_le_mul_of_nonneg_left (e2.trans hpow)
   (by positivity:(0:ℝ)≤2*r+1)
  have nh:2*(2*r+1)≤Real.exp (ℓ/40):=by
   have hq:=Real.add_one_le_exp (ℓ/40)
   linarith only [hq,n0,nV,nk]
  have f1:Real.exp (ℓ/5)=Real.exp (ℓ/40)*Real.exp (ℓ*(7/40)):=by
   rw [<-Real.exp_add];ring_nf
  have hM:=Real.exp_pos (ℓ*(7/40))
  have o7:=mul_le_mul_of_nonneg_right nh hM.le
  rw [f1]
  linarith only [nR,nS,o7,hM]
 have oA:Real.exp (ℓ*(9/10))≤(T:ℝ):=by
  rw [<-hV] at hT
  rwa [<-Real.exp_mul] at hT
 have ou:(B:ℝ)≤10000*ℓ^2+1:=by
  rw [hB];unfold ar
  exact (Nat.ceil_lt_add_one (by positivity)).le
 have nE:10000*ℓ^2≤(B:ℝ):=by rw [hB];unfold ar;exact Nat.le_ceil _
 have g2:0<B:=by
  have hX:(0:ℝ)<ℓ^2:=by positivity
  have:(0:ℝ)<B:=by linarith
  exact_mod_cast this
 have oa:2*(10000*ℓ^2+1)≤Real.exp (ℓ*(9/10)):=by
  have hq:=Real.pow_div_factorial_le_exp (ℓ*(9/10)) (by positivity) 3
  have o1:((Nat.factorial 3:ℕ):ℝ)=6:=by norm_num [Nat.factorial]
  rw [o1] at hq
  have nZ:(ℓ*(9/10))^3=(729/1000)*(ℓ^2*ℓ):=by ring
  rw [nZ] at hq
  have hX:(0:ℝ)≤ℓ^2:=by positivity
  have o2:(100000000000000:ℝ)≤ℓ:=by linarith
  have hv:=mul_le_mul_of_nonneg_left o2 hX
  have n1:(100000:ℝ)*100000≤ℓ*ℓ:=mul_le_mul hl hl (by norm_num) (by linarith)
  have ho:ℓ^2=ℓ*ℓ:=sq ℓ
  linarith only [hq,hv,n1,ho]
 have os:2*B≤T:=by
  have:(2*B:ℝ)≤T:=by linarith
  exact_mod_cast this
 have g1:0<T/B:=Nat.div_pos (by omega) g2
 refine ⟨g1, ?_⟩
 set T':=(T/B)*B with hQ
 have nG:T≤2*T':=by
  have nK:=Nat.mod_lt T g2
  have n9:=Nat.mod_add_div T B
  have h1:B≤B*(T/B):=Nat.le_mul_of_pos_right _ g1
  rw [hQ,Nat.mul_comm (T/B) B]
  linarith only [nK,n9,h1]
 have na:W<lower:=by
  have oz:N/2-1<(Nat.floor (N/2):ℝ):=by
   have:=Nat.lt_floor_add_one (N/2);linarith
  have oB:(W:ℝ)+2≤Real.exp (ℓ/5):=by
   have:Real.exp (25*lam)≤Real.exp (ℓ/5):=by
    apply Real.exp_le_exp.mpr
    rw [eb]
    rw [show 25*(ℓ/(1000*LL))=ℓ/(40*LL) by ring]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have:=mul_le_mul_of_nonneg_left (show (5:ℝ)≤40*LL by linarith) ea.le
    linarith
   linarith
  have oc:4*Real.exp (ℓ/5)≤N:=by
   rw [<-hV]
   have hq:=Real.quadratic_le_exp_of_nonneg (show (0:ℝ)≤ℓ*(4/5) by positivity)
   have f1:Real.exp ℓ=Real.exp (ℓ/5)*Real.exp (ℓ*(4/5)):=by
    rw [<-Real.exp_add];ring_nf
   rw [f1]
   have nU:=Real.exp_pos (ℓ/5)
   have h4:(4:ℝ)≤Real.exp (ℓ*(4/5)):=by
    have:=Real.add_one_le_exp (ℓ*(4/5))
    linarith
   have:=mul_le_mul_of_nonneg_left h4 nU.le
   linarith
  have:(W:ℝ)<lower:=by
   have hl:(Nat.floor (N/2):ℝ)≤lower:=by exact_mod_cast ng
   linarith
  exact_mod_cast this
 have nf:(0:ℝ)<T':=by
  have:0<T':=Nat.mul_pos g1 g2
  exact_mod_cast this
 have oh:(T':ℝ)*(1/(8*lam))+Real.exp (ℓ/5)≤
   (T':ℝ)*(au Q1-2*ay (ad Q1) (2*r))-(((2*r)*(Q1.card+1)^(2*r):ℕ):ℝ)-
   ((T':ℝ)*(au Q2+2*ay (ad Q2) (2*r+1))+
   (((2*r+1)*(Q2.card+1)^(2*r+1):ℕ):ℝ)):=by
  have nY:1/(4*lam)≤(au Q1-2*ay (ad Q1) (2*r))-(au Q2+
    2*ay (ad Q2) (2*r+1)):=by
   have hq:1/(4*lam)+1/(20*lam)+1/(30*lam)≤1/(3*lam):=by
    have e1:1/(4*lam)+1/(20*lam)+1/(30*lam)=
      (1/4+1/20+1/30)*lam⁻¹:=by ring
    have e2:1/(3*lam)=(1/3)*lam⁻¹:=by ring
    rw [e1,e2]
    exact mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.mpr (by linarith))
   linarith
  have nA:=mul_le_mul_of_nonneg_left nY nf.le
  have nd:2*Real.exp (ℓ/5)≤(T':ℝ)*(1/(8*lam)):=by
   have hK:Real.exp (ℓ*(9/10))≤2*(T':ℝ):=by
    have:(T:ℝ)≤2*T':=by exact_mod_cast nG
    linarith
   have f1:Real.exp (ℓ*(9/10))=Real.exp (ℓ/5)*Real.exp (ℓ*(7/10)):=by
    rw [<-Real.exp_add];ring_nf
   have hq:=Real.quadratic_le_exp_of_nonneg (show (0:ℝ)≤ℓ*(7/10) by positivity)
   have ht:32*lam≤Real.exp (ℓ*(7/10)):=by
    have:=Real.add_one_le_exp (ℓ*(7/10))
    have hv:=mul_le_mul_of_nonneg_left hl ea.le
    linarith only [hq,hv,hF,ea]
   rw [mul_one_div,le_div_iff₀ (by positivity)]
   have hE:=Real.exp_pos (ℓ/5)
   have nD:=mul_le_mul_of_nonneg_left ht hE.le
   rw [f1] at hK
   linarith only [nD,hK]
  have nb:(T':ℝ)*(1/(4*lam))=(T':ℝ)*(1/(8*lam))+
    (T':ℝ)*(1/(8*lam)):=by ring
  linarith only [nA,nb,nd,nF]
 have oD:=gu Q1 n3 r (by omega:0<lower) T' nM
 have oE:=gv Q2 hC r (by omega:0<lower) T' nN
 obtain ⟨np,nI⟩:=fP Q1 Q2 lower T' W
  (fun q hq=>⟨hC q hq,Nat.le_of_mem_primesLE hq⟩) na
 have nL:((aE Q1 lower T')\
   (aE Q2 lower T'))⊆
   c1 (z N) lower T':=by
  intro n hn
  obtain ⟨h1,h2,h3,h4⟩:=nI n hn
  rw [ds]
  refine ⟨h1,h2,h4, ?_⟩
  intro p hp o4
  by_contra ih
  push_neg at ih
  have o5:p≤w:=Nat.le_floor ih
  exact h3 p (Nat.mem_primesLE.mpr ⟨o5,hp⟩) o4
 have n4:=Finset.card_le_card nL
 have nB:(Y N:ℝ)≤(B:ℝ)*(1/(8*lam)):=by
  have hr:=(cb (by linarith:1≤L N)).2
  rw [mul_one_div,le_div_iff₀ (by positivity)]
  have nx:8*lam=ℓ/(125*LL):=by rw [eb];field_simp;ring
  rw [nx]
  have:(20000000*LL^2)*(ℓ/(125*LL))=160000*LL*ℓ:=by
   field_simp;ring
  have ov:160000*LL*ℓ≤(B:ℝ):=by
   have ht:=mul_le_mul_of_nonneg_left (show 16*LL≤ℓ by linarith) ea.le
   have ho:ℓ^2=ℓ*ℓ:=sq ℓ
   linarith only [ht,ho,nE]
  calc (Y N:ℝ)*(ℓ/(125*LL))≤(20000000*LL^2)*(ℓ/(125*LL)):=
     mul_le_mul_of_nonneg_right hr (by positivity)
   _≤B:=by linarith
 have nw:(((T/B)*Y N:ℕ):ℝ)≤
   ((c1 (z N) lower T').card:ℝ):=by
  have h1:(((T/B)*Y N:ℕ):ℝ)≤(T':ℝ)*(1/(8*lam)):=by
   rw [hQ];push_cast
   rw [mul_assoc]
   exact mul_le_mul_of_nonneg_left nB (Nat.cast_nonneg _)
  have h2:((aE Q1 lower T').card:ℝ)-((aE Q2 lower T').card:ℝ)≤
    ((c1 (z N) lower T').card:ℝ):=
   np.trans (by exact_mod_cast n4)
  have hE:=Real.exp_pos (ℓ/5)
  linarith
 exact_mod_cast nw
theorem kX: ∀ᶠ N:ℝ in atTop, ∀(lower T:ℕ),Nat.floor (N/2)≤lower->N^(9/10:ℝ)≤(T:ℝ)-> ∃e3:ℕ, ∃row:Fin (Y N)->ℕ,Function.Injective row/\(lower≤e3/\e3+ar N≤lower+T)/\(∀i,e3≤row i/\row i<e3+ar N)/\(∀i,Composite (row i))/\(∀i,aF (z N) (row i)):=by
 filter_upwards [jn,g4] with N hc f1
 intro lower T eb hT
 obtain ⟨e4,ea⟩:=hc lower T eb hT
 have hB:0<ar N:=Nat.pos_of_ne_zero (by
  intro h;rw [h] at e4;simp at e4)
 exact im hB e4 ea
end
end o.U
end E1212Rows
section AlgebraicCorridorScaleLogBounds
namespace o.U
noncomputable section
theorem kD (n:ℕ):Real.log (n.factorial:ℝ)≤(n:ℝ)*Real.log n:=by
 have h:(n.factorial:ℝ)≤(n:ℝ)^n:=by exact_mod_cast Nat.factorial_le_pow n
 have e3:(0:ℝ)<n.factorial:=by exact_mod_cast Nat.factorial_pos n
 calc Real.log (n.factorial:ℝ)≤Real.log ((n:ℝ)^n):=Real.log_le_log e3 h
  _=(n:ℝ)*Real.log n:=by rw [Real.log_pow]
theorem fd {N:ℝ} (e3:1≤O N):1≤radius N/\(radius N:ℝ)≤10005*Real.exp (L N^2+2*L N):=by
 have ea:0<O N:=zero_lt_one.trans_le e3
 have g2:0≤L N:=Real.log_nonneg e3
 have f1:(1:ℝ)≤Real.exp (L N^2+2*L N):=Real.one_le_exp (by positivity)
 have f2:Real.exp (L N^2)≤Real.exp (L N^2+2*L N):=
  Real.exp_le_exp.mpr (by linarith)
 have g1:O N^2≤Real.exp (L N^2+2*L N):=by
  have h:O N^2=Real.exp (2*L N):=by
   rw [<-bP ea,<-Real.exp_nat_mul];push_cast;ring_nf
  rw [h]
  exact Real.exp_le_exp.mpr (by nlinarith)
 have hD:(aS N:ℝ)≤Real.exp (L N^2)+1:=(Nat.ceil_lt_add_one (Real.exp_pos _).le).le
 have hB:(ar N:ℝ)≤10000*O N^2+1:=
  (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (sq_nonneg (O N)))).le
 have e4:(1:ℝ)≤ aS N:=
  (Real.one_le_exp (by positivity)).trans (Nat.le_ceil _)
 have eb:1≤ aS N:=by exact_mod_cast e4
 constructor
 ·unfold radius
  omega
 ·simp only [radius,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith
theorem radius_pos {N:ℝ} (e3:1≤O N):0<(radius N:ℝ):=by
 exact_mod_cast (show 0<radius N from (fd e3).1)
theorem lC {N:ℝ} (e3:1≤O N) (hL:1≤L N):Real.log (radius N:ℝ)≤15*L N^2:=by
 have hbound:=Real.log_le_log (radius_pos e3) (fd e3).2
 rw [Real.log_mul (by norm_num:(10005:ℝ)≠0) (Real.exp_ne_zero _),Real.log_exp] at hbound
 have hconst:Real.log 10005<12:=by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h:=Real.pow_div_factorial_le_exp (12:ℝ) (by norm_num) 8
  norm_num [Nat.factorial] at h
  linarith
 nlinarith
theorem lL {N:ℝ} (hL:1≤L N):Real.log (Y N:ℝ)≤20000002*L N:=by
 obtain ⟨hr,e4⟩:=cb hL
 have ea:(0:ℝ)<Y N:=by exact_mod_cast (show 0<Y N from hr)
 have e3:0<L N:=zero_lt_one.trans_le hL
 have hb:=Real.log_le_log ea e4
 rw [Real.log_mul (by norm_num:(20000000:ℝ)≠0) (pow_ne_zero _ e3.ne'),Real.log_pow] at hb
 norm_num only [Nat.cast_ofNat] at hb
 have hc:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<20000000)
 have eb:=Real.log_le_sub_one_of_pos e3
 linarith
theorem f0 {N:ℝ} (e3:1≤O N):0<bN N:=by
 exact mul_pos (by exact_mod_cast Nat.factorial_pos (Y N))
  (pow_pos (radius_pos e3) _)
theorem g5 {N:ℝ} (eb:1≤O N) (hL:1≤L N):Real.log (bN N)≤2000000000000000*L N^5:=by
 obtain ⟨hr,ea⟩:=cb hL
 have f2:=(ba hL).2
 have e4:(0:ℝ)≤Y N:=Nat.cast_nonneg _
 have h0:(0:ℝ)≤degree N:=Nat.cast_nonneg _
 have e3:0≤L N:=zero_le_one.trans hL
 have g2:=kD (Y N)
 have g1:(Y N:ℝ)*Real.log (Y N:ℝ)≤
   (20000000*L N^2)*(20000002*L N):=by
  exact (mul_le_mul_of_nonneg_left (lL hL) e4).trans
   (mul_le_mul_of_nonneg_right ea (mul_nonneg (by norm_num) e3))
 have h3:(degree N:ℝ)*(Y N:ℝ)≤(5000*L N)*(20000000*L N^2):=
  mul_le_mul f2 ea e4 (mul_nonneg (by norm_num) e3)
 have f1:(degree N:ℝ)*(Y N:ℝ)*Real.log (radius N:ℝ)≤
   ((5000*L N)*(20000000*L N^2))*(15*L N^2):=by
  exact (mul_le_mul_of_nonneg_left (lC eb hL) (mul_nonneg h0 e4)).trans
   (mul_le_mul_of_nonneg_right h3 (mul_nonneg (by norm_num) (sq_nonneg _)))
 have h4:L N^3≤L N^5:=pow_le_pow_right₀ hL (by norm_num)
 rw [bN,
  Real.log_mul (by exact_mod_cast (Nat.factorial_ne_zero (Y N)))
   (pow_ne_zero _ (radius_pos eb).ne'),Real.log_pow,Nat.cast_mul]
 calc
  Real.log ((Y N).factorial:ℝ)+(degree N:ℝ)*(Y N:ℝ)*Real.log (radius N:ℝ)≤
    (20000000*L N^2)*(20000002*L N)+((5000*L N)*(20000000*L N^2))*(15*L N^2):=add_le_add (g2.trans g1) f1
  _≤2000000000000000*L N^5:=by
   nlinarith [pow_nonneg e3 5]
theorem lB {N:ℝ} (hN:0<N) (e3:1≤O N):0<bY N:=by
 unfold bY
 exact mul_pos (mul_pos (by positivity) (f0 e3))
  (pow_pos (mul_pos (by norm_num) hN) _)
theorem lh {N:ℝ} (hN:0<N) (e4:1≤O N) (hL:1≤L N):Real.log (bY N)≤(degree N:ℝ)*O N+3000000000000000*L N^5:=by
 have h5:(0:ℝ)≤Y N:=Nat.cast_nonneg _
 have eb:(0:ℝ)≤degree N:=Nat.cast_nonneg _
 have e3:(0:ℝ)<(Y N:ℝ)+1:=by positivity
 have hc:=f0 e4
 have g1:=g5 e4 hL
 have h0:=(cb hL).2
 have f1:=(ba hL).2
 have f2:=Real.log_le_sub_one_of_pos e3
 have ea:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<4)
 have g2:(degree N:ℝ)*Real.log 4≤15000*L N:=by
  have ht:=mul_le_mul_of_nonneg_left ea eb
  nlinarith
 have h4:L N^2≤L N^5:=pow_le_pow_right₀ hL (by norm_num)
 have h3:L N≤L N^5:=by
  simpa only [pow_one] using (pow_le_pow_right₀ hL (by norm_num:1≤5))
 rw [bY,Real.log_mul (mul_ne_zero e3.ne' hc.ne')
  (pow_ne_zero _ (mul_ne_zero (by norm_num:(4:ℝ)≠0) hN.ne')),Real.log_mul e3.ne' hc.ne',Real.log_pow,
  Real.log_mul (by norm_num:(4:ℝ)≠0) hN.ne']
 change _≤(degree N:ℝ)*Real.log N+3000000000000000*L N^5
 nlinarith [pow_nonneg (zero_le_one.trans hL) 5]
end
end o.U
end AlgebraicCorridorScaleLogBounds
section AlgebraicCorridorCofactors
namespace o
noncomputable section
open scoped BigOperators
def aP {t:ℕ}
  (A:Matrix (Fin t) (Fin (t+1)) ℤ) (j:Fin (t+1)):ℤ:=(-1:ℤ)^j.val*(A.submatrix id j.succAbove).det
def b4 {t:ℕ} (row:Fin (t+1)->ℤ)
  (A:Matrix (Fin t) (Fin (t+1)) ℤ):Matrix (Fin (t+1)) (Fin (t+1)) ℤ:=
 Matrix.of (Fin.cons row (fun i=>A i):Fin (t+1)->Fin (t+1)->ℤ)
@[simp] theorem eV {t:ℕ} (row:Fin (t+1)->ℤ)
  (A:Matrix (Fin t) (Fin (t+1)) ℤ) (k:Fin (t+1)):
  b4 row A 0 k=row k:=by
 simp [b4]
@[simp] theorem ks {t:ℕ} (row:Fin (t+1)->ℤ)
  (A:Matrix (Fin t) (Fin (t+1)) ℤ) (i:Fin t) (k:Fin (t+1)):
  b4 row A i.succ k=A i k:=by
 simp [b4]
theorem cQ {t:ℕ}
  (A:Matrix (Fin t) (Fin (t+1)) ℤ) (row:Fin (t+1)->ℤ):
  (∑j,row j*aP A j)=Matrix.det (b4 row A):=by
 rw [Matrix.det_succ_row_zero]
 apply Finset.sum_congr rfl
 intro j _
 have e3:
   Matrix.submatrix (b4 row A) Fin.succ j.succAbove=A.submatrix id j.succAbove:=by
  ext i k
  simp [Matrix.submatrix_apply]
 rw [e3,eV]
 simp only [aP]
 ring
theorem iD {t:ℕ}
  (A:Matrix (Fin t) (Fin (t+1)) ℤ) (i:Fin t):
  ∑j,A i j*aP A j=0:=by
 rw [cQ]
 apply Matrix.det_zero_of_row_eq (M:=b4 (fun j=>A i j) A)
  (Fin.succ_ne_zero i).symm
 funext k
 simp
theorem e5 {t:ℕ}
  (A:Matrix (Fin t) (Fin (t+1)) ℤ) (j:Fin (t+1))
  (e3:(A.submatrix id j.succAbove).det≠0):
  aP A≠0:=by
 have hj:aP A j≠0:=
  mul_ne_zero (pow_ne_zero _ (by decide:(-1:ℤ)≠0)) e3
 intro hzero
 exact hj (congrFun hzero j)
theorem eh {t d:ℕ} {R:ℝ}
  (A:Matrix (Fin t) (Fin (t+1)) ℤ)
  (hA: ∀i j, |(A i j:ℝ)| ≤R^d) (j:Fin (t+1)):
  |(aP A j:ℝ)| ≤(t.factorial:ℝ)*R^(d*t):=by
 have ea:=Matrix.det_le
  (A:=(A.submatrix id j.succAbove).map (fun z:ℤ=>(z:ℝ)))
  (abv:=(AbsoluteValue.abs:AbsoluteValue ℝ ℝ)) (x:=R^d)
  (fun i k=>by simpa using hA i (j.succAbove k))
 have e4: |(aP A j:ℝ)| =
   |((A.submatrix id j.succAbove).det:ℝ)| :=by
  simp [aP,abs_mul,abs_pow]
 rw [e4,Int.cast_det]
 have e3: |((A.submatrix id j.succAbove).map (fun z:ℤ=>(z:ℝ))).det| ≤
   (Fintype.card (Fin t)).factorial•(R^d)^Fintype.card (Fin t):=ea
 simpa only [Fintype.card_fin,nsmul_eq_mul,<-pow_mul] using e3
end
end o
end AlgebraicCorridorCofactors
section AlgebraicCorridorMaximalMinor
namespace o
noncomputable section
open scoped BigOperators
theorem d0 {r c t:ℕ}
  (M:Matrix (Fin r) (Fin c) ℤ) (Y:Fin t->Fin r) (e3:Fin t->Fin c)
  (e4:(M.submatrix Y e3).det≠0):Function.Injective Y:=by
 intro i j heq
 by_contra hij
 apply e4
 apply Matrix.det_zero_of_row_eq hij
 funext k
 exact congrArg (fun a=>M a (e3 k)) heq
theorem eM {r c t:ℕ}
  (M:Matrix (Fin r) (Fin c) ℤ) (Y:Fin t->Fin r) (e3:Fin t->Fin c)
  (e4:(M.submatrix Y e3).det≠0):Function.Injective e3:=by
 intro i j heq
 by_contra hij
 apply e4
 apply Matrix.det_zero_of_column_eq hij
 intro k
 exact congrArg (M (Y k)) heq
theorem eR {r c t:ℕ}
  (M:Matrix (Fin r) (Fin c) ℤ) (Y:Fin t->Fin r) (e3:Fin t->Fin c)
  (e4:(M.submatrix Y e3).det≠0):t≤r:=by
 simpa only [Fintype.card_fin] using Fintype.card_le_of_injective Y (d0 M Y e3 e4)
theorem eI {r:ℕ}
  (M:Matrix (Fin r) (Fin (r+1)) ℤ):
  ∃t:ℕ,t≤r/\ ∃Y:Fin t->Fin r, ∃e3:Fin t->Fin (r+1),Function.Injective Y/\Function.Injective e3/\(M.submatrix Y e3).det≠0/\ ∀(ea:Fin (t+1)->Fin r) (e4:Fin (t+1)->Fin (r+1)),(M.submatrix ea e4).det=0:=by
 classical
 let P:ℕ->Prop:=fun t=>
  ∃Y:Fin t->Fin r, ∃e3:Fin t->Fin (r+1),(M.submatrix Y e3).det≠0
 have hzero:P 0:=by
  refine ⟨Fin.elim0,Fin.elim0, ?_⟩
  simp
 let t:=Nat.findGreatest P r
 have ht:P t:=Nat.findGreatest_spec (Nat.zero_le r) hzero
 obtain ⟨Y,e3,eb⟩:=ht
 refine ⟨t,Nat.findGreatest_le r,Y,e3,d0 M Y e3 eb,eM M Y e3 eb,eb, ?_⟩
 intro ea e4
 by_contra f1
 have hbound:=eR M ea e4 f1
 have f2:=Nat.le_findGreatest hbound (show P (t+1) from ⟨ea,e4,f1⟩)
 change t+1≤t at f2
 omega
theorem ef {r d:ℕ} {R:ℝ}
  (M:Matrix (Fin r) (Fin (r+1)) ℤ) (hR:1≤R)
  (hM: ∀i j, |(M i j:ℝ)| ≤R^d):
  ∃t:ℕ,t≤r/\ ∃e3:Fin (t+1)->Fin (r+1), ∃weight:Fin (t+1)->ℤ,Function.Injective e3/\weight≠0/\(∀i, ∑j,M i (e3 j)*weight j=0)/\(∀j, |(weight j:ℝ)| ≤(r.factorial:ℝ)*R^(d*r)):=by
 classical
 obtain ⟨t,eb,Y,e4, _hrows,h6,hh,hl⟩:=eI M
 have ea: ∃extra:Fin (r+1),extra∉Set.range e4:=by
  by_contra f1
  push_neg at f1
  have h7:Function.Surjective e4:=f1
  have h5:=Fintype.card_le_of_surjective e4 h7
  simp only [Fintype.card_fin] at h5
  omega
 obtain ⟨extra,ea⟩:=ea
 let e3:Fin (t+1)->Fin (r+1):=Fin.cons extra e4
 let A:Matrix (Fin t) (Fin (t+1)) ℤ:=M.submatrix Y e3
 let weight:Fin (t+1)->ℤ:=aP A
 have g2:Function.Injective e3:=Fin.cons_injective_of_injective ea h6
 have h3:(A.submatrix id (0:Fin (t+1)).succAbove).det≠0:=by
  simpa only [A,e3,Matrix.submatrix,Matrix.of_apply,Fin.succAbove_zero,Fin.cons_succ,id_eq] using hh
 refine ⟨t,eb,e3,weight,g2,e5 A 0 h3, ?_, ?_⟩
 ·intro i
  change (∑j,(fun j=>M i (e3 j)) j*aP A j)=0
  rw [cQ]
  have g1:
    b4 (fun j=>M i (e3 j)) A=
     M.submatrix (Fin.cons i Y) e3:=by
   ext j k
   cases j using Fin.cases<;>simp [A,Matrix.submatrix_apply]
  rw [g1]
  exact hl (Fin.cons i Y) e3
 ·intro j
  have h0:=eh A
   (fun i k=>hM (Y i) (e3 k)) j
  have f2:(t.factorial:ℝ)≤(r.factorial:ℝ):=by
   exact_mod_cast Nat.factorial_le eb
  have h4:R^(d*t)≤R^(d*r):=pow_le_pow_right₀ hR (Nat.mul_le_mul_left d eb)
  exact h0.trans (mul_le_mul f2 h4
   (pow_nonneg (zero_le_one.trans hR) _) (Nat.cast_nonneg _))
end
end o
end AlgebraicCorridorMaximalMinor
section AlgebraicCorridorSparsePolynomial
namespace o
noncomputable section
open scoped BigOperators
def aa (H:MvPolynomial (Fin 2) ℤ):ℕ:=H.support.sup fun e=>(MvPolynomial.coeff e H).natAbs
theorem cP
  (H:MvPolynomial (Fin 2) ℤ) {B:ℝ} (hB:0≤B)
  (e3: ∀e, |((MvPolynomial.coeff e H:ℤ):ℝ)| ≤B):
  (aa H:ℝ)≤B:=by
 have e4 (s:Finset (Fin 2→₀ ℕ)):
   ((s.sup (fun e=>(MvPolynomial.coeff e H).natAbs):ℕ):ℝ)≤B:=by
  induction s using Finset.induction_on with
  | empty=>simpa using hB
  | @insert a s ha ih=>
   rw [Finset.sup_insert,Nat.cast_max]
   apply max_le
   ·simpa only [Nat.cast_natAbs,Int.cast_abs] using e3 a
   ·exact ih
 exact e4 H.support
def aC {ι:Type*} [Fintype ι]
  (monomial:ι->(Fin 2→₀ ℕ)) (weight:ι->ℤ):MvPolynomial (Fin 2) ℤ:= ∑i,MvPolynomial.monomial (monomial i) (weight i)
theorem c0 {ι:Type*} [Fintype ι]
  (monomial:ι->(Fin 2→₀ ℕ)) (weight:ι->ℤ)
  (hinj:Function.Injective monomial) (i:ι):
  MvPolynomial.coeff (monomial i) (aC monomial weight)=weight i:=by
 classical
 simp [aC,MvPolynomial.coeff_sum,hinj.eq_iff]
theorem cT {ι:Type*} [Fintype ι]
  (monomial:ι->(Fin 2→₀ ℕ)) (weight:ι->ℤ) (e:Fin 2→₀ ℕ)
  (e3:e∉Set.range monomial):
  MvPolynomial.coeff e (aC monomial weight)=0:=by
 classical
 simp only [aC,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
 apply Finset.sum_eq_zero
 intro i _
 exact if_neg (fun heq=>e3 ⟨i,heq⟩)
theorem dv {ι:Type*} [Fintype ι]
  (monomial:ι->(Fin 2→₀ ℕ)) (weight:ι->ℤ)
  (hinj:Function.Injective monomial) (e3:weight≠0):
  aC monomial weight≠0:=by
 intro hzero
 apply e3
 funext i
 have hi:=(c0 monomial weight hinj i).symm
 rw [hzero,MvPolynomial.coeff_zero] at hi
 exact hi
theorem dq {ι:Type*} [Fintype ι]
  (monomial:ι->(Fin 2→₀ ℕ)) (weight:ι->ℤ) {d:ℕ}
  (e3: ∀i,(monomial i).sum (fun _ n=>n)≤d):
  (aC monomial weight).totalDegree≤d:=by
 apply MvPolynomial.totalDegree_finsetSum_le
 intro i _
 exact (MvPolynomial.totalDegree_monomial_le (monomial i) (weight i)).trans (e3 i)
theorem dr {ι:Type*} [Fintype ι]
  (monomial:ι->(Fin 2→₀ ℕ)) (weight:ι->ℤ)
  (hinj:Function.Injective monomial) {B:ℝ} (hB:0≤B)
  (e3: ∀i, |(weight i:ℝ)| ≤B) (e:Fin 2→₀ ℕ):
  |((MvPolynomial.coeff e (aC monomial weight):ℤ):ℝ)| ≤B:=by
 by_cases he:e∈Set.range monomial
 ·obtain ⟨i,rfl⟩:=he
  rw [c0 monomial weight hinj]
  exact e3 i
 ·rw [cT monomial weight e he]
  simpa using hB
theorem dy {ι:Type*} [Fintype ι]
  (monomial:ι->(Fin 2→₀ ℕ)) (weight:ι->ℤ) (x:Fin 2->ℤ):
  MvPolynomial.eval x (aC monomial weight)= ∑i,weight i*MvPolynomial.eval x (MvPolynomial.monomial (monomial i) 1):=by
 simp only [aC,map_sum,MvPolynomial.eval_monomial,one_mul]
end
end o
end AlgebraicCorridorSparsePolynomial
section AlgebraicCorridorEvaluation
namespace o
open scoped BigOperators
theorem eG {σ:Type*} (H:MvPolynomial σ ℤ)
  {q:ℤ} {a b:σ->ℤ} (hab: ∀i,a i≡b i [ZMOD q]):
  MvPolynomial.eval a H≡MvPolynomial.eval b H [ZMOD q]:=by
 refine MvPolynomial.induction_on
  (motive:=fun P=>MvPolynomial.eval a P≡MvPolynomial.eval b P [ZMOD q]) H ?_ ?_ ?_
 ·intro c
  simpa only [MvPolynomial.eval_C] using (Int.ModEq.refl (n:=q) c)
 ·intro P Q hP hQ
  simpa only [MvPolynomial.eval_add] using hP.add hQ
 ·intro P i hP
  simpa only [MvPolynomial.eval_mul,MvPolynomial.eval_X] using hP.mul (hab i)
theorem ee (H:MvPolynomial (Fin 2) ℤ)
  (root offset:Fin 2->ℤ) (q:ℤ)
  (hzero:MvPolynomial.eval offset H=0)
  (hdiv: ∀i,q∣root i+offset i):
  q∣MvPolynomial.eval (fun i=> -root i) H:=by
 have e3: ∀i,offset i≡ -root i [ZMOD q]:=by
  intro i
  apply Int.modEq_iff_dvd.mpr
  rw [show-root i-offset i= -(root i+offset i) by ring]
  exact dvd_neg.mpr (hdiv i)
 have heval:=eG H e3
 rw [hzero] at heval
 exact Int.modEq_zero_iff_dvd.mp heval.symm
theorem cN
  {ι:Type*} [Fintype ι] (H:MvPolynomial (Fin 2) ℤ)
  (root:Fin 2->ℤ) (offset:ι->Fin 2->ℤ) (q:ι->ℕ)
  (hq: ∀i,(q i).Prime) (hinj:Function.Injective q)
  (hzero: ∀i,MvPolynomial.eval (offset i) H=0)
  (hdiv: ∀i j,(q i:ℤ)∣root j+offset i j):
  ((∏i,q i:ℕ):ℤ)∣MvPolynomial.eval (fun j=> -root j) H:=by
 apply Int.natCast_dvd.mpr
 apply Fintype.prod_dvd_of_isRelPrime
 ·intro i j hij
  apply Nat.coprime_iff_isRelPrime.mp
  apply (Nat.coprime_primes (hq i) (hq j)).mpr
  exact fun heq=>hij (hinj heq)
 ·intro i
  exact Int.natCast_dvd.mp
   (ee H root (offset i) (q i) (hzero i) (hdiv i))
theorem gG
  {ι:Type*} [Fintype ι] (H:MvPolynomial (Fin 2) ℤ)
  (root:Fin 2->ℤ) (offset:ι->Fin 2->ℤ) (q:ι->ℕ)
  (hq: ∀i,(q i).Prime) (hinj:Function.Injective q)
  (hzero: ∀i,MvPolynomial.eval (offset i) H=0)
  (hdiv: ∀i j,(q i:ℤ)∣root j+offset i j)
  (e3:(MvPolynomial.eval (fun j=> -root j) H).natAbs< ∏i,q i):
  MvPolynomial.eval (fun j=> -root j) H=0:=by
 apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
  (cN H root offset q hq hinj hzero hdiv)
 simpa only [Int.natAbs_natCast] using e3
end o
end AlgebraicCorridorEvaluation
section AlgebraicCorridorInterpolation
namespace o
noncomputable section
open scoped BigOperators
theorem eC (d:ℕ) (_hd:1≤d) (R:ℝ) (hR:1≤R)
  (point:Fin (an d)->Fin 2->ℤ)
  (g2: ∀i k, |(point i k:ℝ)| ≤R):
  ∃H:MvPolynomial (Fin 2) ℤ,H≠0/\H.totalDegree≤d/\(∀i,MvPolynomial.eval (point i) H=0)/\(aa H:ℝ)≤
    ((an d).factorial:ℝ)*R^(d*an d):=by
 classical
 let r:=an d
 have h0:(aN d).card=r+1:=(cw d).trans (bQ d).symm
 let enumerate:Fin (r+1)≃ ↥(aN d):=(Finset.equivFinOfCardEq h0).symm
 let monomial:Fin (r+1)->(Fin 2→₀ ℕ):=fun j=>(enumerate j).val
 have h4:Function.Injective monomial:=Subtype.val_injective.comp enumerate.injective
 have eb: ∀j,(monomial j).sum (fun _ n=>n)≤d:=
  fun j=>cz.mp (enumerate j).property
 let M:Matrix (Fin r) (Fin (r+1)) ℤ:=
  fun i j=>MvPolynomial.eval (point i) (MvPolynomial.monomial (monomial j) 1)
 have hM: ∀i j, |(M i j:ℝ)| ≤R^d:=
  fun i j=>cy (point i) (monomial j) hR (g2 i) (eb j)
 obtain ⟨t, _htr,e4,weight,h3,g1,f2,f1⟩:=ef M hR hM
 let e3:Fin (t+1)->(Fin 2→₀ ℕ):=monomial∘e4
 have ea:Function.Injective e3:=h4.comp h3
 let H:=aC e3 weight
 refine ⟨H,dv e3 weight ea g1,
  dq e3 weight (fun j=>eb (e4 j)), ?_, ?_⟩
 ·intro i
  rw [dy]
  calc
   (∑j,weight j*MvPolynomial.eval (point i) (MvPolynomial.monomial (e3 j) 1))= ∑j,M i (e4 j)*weight j:=by
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
   _=0:=f2 i
 ·have hB:0≤(r.factorial:ℝ)*R^(d*r):=mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hR) _)
  exact cP H hB
   (dr e3 weight ea hB f1)
theorem dU
  (d:ℕ) (hd:1≤d) (R:ℝ) (hR:1≤R)
  (point:Fin (an d)->Fin 2->ℤ)
  (f1: ∀i k, |(point i k:ℝ)| ≤R):
  ∃H:MvPolynomial (Fin 2) ℤ,H≠0/\H.totalDegree≤d/\(∀i,MvPolynomial.eval (point i) H=0)/\(aa H:ℝ)≤
    ((an d).factorial:ℝ)*R^(d*an d)/\
   ∀(root:Fin 2->ℤ) (q:Fin (an d)->ℕ),(∀i,(q i).Prime)->Function.Injective q->(∀i k,(q i:ℤ)∣root k+point i k)->((∏i,q i:ℕ):ℤ)∣MvPolynomial.eval (fun k=> -root k) H:=by
 obtain ⟨H,e4,ea,e3,eb⟩:=eC d hd R hR point f1
 refine ⟨H,e4,ea,e3,eb, ?_⟩
 intro root q hq hinj hdiv
 exact cN H root point q hq hinj e3 hdiv
end
end o
end AlgebraicCorridorInterpolation
section AlgebraicCorridorNegation
namespace o
noncomputable section
open scoped BigOperators
def aD:MvPolynomial (Fin 2) ℤ→+*MvPolynomial (Fin 2) ℤ:=MvPolynomial.eval₂Hom MvPolynomial.C (fun i=> -MvPolynomial.X i)
@[simp] theorem kt (a:ℤ):aD (MvPolynomial.C a)=MvPolynomial.C a:=by
 simp [aD]
@[simp] theorem eW (i:Fin 2):aD (MvPolynomial.X i)= -MvPolynomial.X i:=by
 simp [aD]
theorem eN (H:MvPolynomial (Fin 2) ℤ) (x:Fin 2->ℤ):MvPolynomial.eval x (aD H)=MvPolynomial.eval (fun i=> -x i) H:=by
 refine MvPolynomial.induction_on
  (motive:=fun P=>MvPolynomial.eval x (aD P)=
   MvPolynomial.eval (fun i=> -x i) P) H ?_ ?_ ?_
 ·intro a
  simp
 ·intro P Q hP hQ
  simpa only [map_add] using congrArg₂ (fun a b:ℤ=>a+b) hP hQ
 ·intro P i hP
  simp only [map_mul,eW,map_neg,MvPolynomial.eval_X,hP]
theorem ep (e:Fin 2→₀ ℕ) (a:ℤ):aD (MvPolynomial.monomial e a)=MvPolynomial.monomial e ((-1:ℤ)^e.sum (fun _ n=>n)*a):=by
 classical
 rw [aD,MvPolynomial.eval₂Hom_monomial,Finsupp.prod]
 have hpow (i:Fin 2):
   (-MvPolynomial.X i:MvPolynomial (Fin 2) ℤ)^e i=MvPolynomial.C ((-1:ℤ)^e i)*MvPolynomial.X i^e i:=by
  rw [neg_pow]
  simp only [map_pow,map_neg,map_one]
 simp_rw [hpow]
 rw [Finset.prod_mul_distrib]
 have hC:(∏i∈e.support,MvPolynomial.C ((-1:ℤ)^e i))=
   (MvPolynomial.C ((-1:ℤ)^e.sum (fun _ n=>n)):MvPolynomial (Fin 2) ℤ):=by
  rw [<-map_prod,Finset.prod_pow_eq_pow_sum]
  rfl
 have hX:(∏i∈e.support,(MvPolynomial.X i:MvPolynomial (Fin 2) ℤ)^e i)=
   MvPolynomial.monomial e 1:=by
  simpa only [Finsupp.prod] using (MvPolynomial.monic_monomial_eq (R:=ℤ) e).symm
 rw [hC,hX,<-mul_assoc,<-map_mul,MvPolynomial.C_mul_monomial]
 simp only [mul_one,one_mul,mul_comm]
theorem cg (H:MvPolynomial (Fin 2) ℤ) (e:Fin 2→₀ ℕ):MvPolynomial.coeff e (aD H)=(-1:ℤ)^e.sum (fun _ n=>n)*MvPolynomial.coeff e H:=by
 classical
 refine MvPolynomial.induction_on'
  (P:=fun P=>MvPolynomial.coeff e (aD P)=
   (-1:ℤ)^e.sum (fun _ n=>n)*MvPolynomial.coeff e P) H ?_ ?_
 ·intro u a
  rw [ep]
  by_cases e3:u=e
  ·subst u
   simp
  ·simp [MvPolynomial.coeff_monomial,e3]
 ·intro P Q hP hQ
  simp only [map_add,MvPolynomial.coeff_add,hP,hQ,mul_add]
theorem cX (H:MvPolynomial (Fin 2) ℤ):(aD H).support=H.support:=by
 ext e
 have e3:(-1:ℤ)^e.sum (fun _ n=>n)≠0:=pow_ne_zero _ (by decide)
 simp only [MvPolynomial.mem_support_iff,cg,mul_ne_zero_iff]
 exact ⟨And.right,fun h=>⟨e3,h⟩⟩
theorem ev {H:MvPolynomial (Fin 2) ℤ} (hH:H≠0):aD H≠0:=by
 intro hz
 apply hH
 apply MvPolynomial.ext
 intro e
 have e4:(-1:ℤ)^e.sum (fun _ n=>n)≠0:=pow_ne_zero _ (by decide)
 have e3:=cg H e
 rw [hz,MvPolynomial.coeff_zero] at e3
 exact (mul_eq_zero.mp e3.symm).resolve_left e4
theorem ei (H:MvPolynomial (Fin 2) ℤ):(aD H).totalDegree=H.totalDegree:=by
 simp only [MvPolynomial.totalDegree,cX]
theorem ey (H:MvPolynomial (Fin 2) ℤ):aa (aD H)=aa H:=by
 simp [aa,cX,cg,Int.natAbs_mul,Int.natAbs_pow]
end
end o
end AlgebraicCorridorNegation
section AlgebraicCorridorValueBound
namespace o
noncomputable section
open scoped BigOperators
theorem ew (H:MvPolynomial (Fin 2) ℤ) (e:Fin 2→₀ ℕ):(MvPolynomial.coeff e H).natAbs≤aa H:=by
 by_cases hz:MvPolynomial.coeff e H=0
 ·simp only [hz,Int.natAbs_zero]
  exact Nat.zero_le _
 ·exact Finset.le_sup (f:=fun e=>(MvPolynomial.coeff e H).natAbs)
   (MvPolynomial.mem_support_iff.mpr hz)
theorem d1 (H:MvPolynomial (Fin 2) ℤ) (e:Fin 2→₀ ℕ):
  |((MvPolynomial.coeff e H:ℤ):ℝ)| ≤(aa H:ℝ):=by
 have hc:((MvPolynomial.coeff e H).natAbs:ℝ)≤(aa H:ℝ):=by
  exact_mod_cast ew H e
 simpa only [Nat.cast_natAbs,Int.cast_abs] using hc
theorem dx (H:MvPolynomial (Fin 2) ℤ)
  {d:ℕ} {X:ℝ} (e3:H.totalDegree≤d) (hX:1≤X)
  (x:Fin 2->ℤ) (hx: ∀k, |(x k:ℝ)| ≤X):
  |(MvPolynomial.eval x H:ℝ)| ≤
   ((d+2).choose 2:ℝ)*(aa H:ℝ)*X^d:=by
 classical
 have e4:H.support⊆aN d:=by
  intro e he
  exact cz.mpr ((MvPolynomial.le_totalDegree he).trans e3)
 have hsum:MvPolynomial.eval x H=
   ∑e∈H.support,MvPolynomial.coeff e H*MvPolynomial.eval x (MvPolynomial.monomial e 1):=by
  rw [MvPolynomial.eval_eq]
  apply Finset.sum_congr rfl
  intro e _
  simp only [MvPolynomial.eval_monomial,one_mul,Finsupp.prod]
 have ea:(MvPolynomial.eval x H:ℝ)=
   ∑e∈H.support,((MvPolynomial.coeff e H:ℤ):ℝ)*(MvPolynomial.eval x (MvPolynomial.monomial e 1):ℝ):=by
  exact_mod_cast hsum
 let B:ℝ:=(aa H:ℝ)*X^d
 have hB:0≤B:=mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hX) _)
 calc
  |(MvPolynomial.eval x H:ℝ)| =
    |∑e∈H.support,((MvPolynomial.coeff e H:ℤ):ℝ)*(MvPolynomial.eval x (MvPolynomial.monomial e 1):ℝ)| :=congrArg abs ea
  _≤ ∑e∈H.support, |((MvPolynomial.coeff e H:ℤ):ℝ)*(MvPolynomial.eval x (MvPolynomial.monomial e 1):ℝ)| :=Finset.abs_sum_le_sum_abs _ _
  _≤ ∑ _e∈H.support,B:=by
   apply Finset.sum_le_sum
   intro e he
   rw [abs_mul]
   exact mul_le_mul (d1 H e)
    (cy x e hX hx ((MvPolynomial.le_totalDegree he).trans e3))
    (abs_nonneg _) (Nat.cast_nonneg _)
  _=(H.support.card:ℝ)*B:=by simp
  _≤((aN d).card:ℝ)*B:=mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card e4) hB
  _=((d+2).choose 2:ℝ)*(aa H:ℝ)*X^d:=by
   rw [cw]
   exact (mul_assoc _ _ _).symm
theorem fj
  (d:ℕ) (hd:1≤d) (R X:ℝ) (hR:1≤R) (hX:1≤X)
  (root:Fin 2->ℤ) (point:Fin (an d)->Fin 2->ℤ)
  (q:Fin (an d)->ℕ)
  (eb: ∀i k, |(point i k:ℝ)| ≤R)
  (g2: ∀k, |(root k:ℝ)| ≤X)
  (hq: ∀i,(q i).Prime) (hinj:Function.Injective q)
  (hdiv: ∀i k,(q i:ℤ)∣root k+point i k)
  (h0:((d+2).choose 2:ℝ)*(((an d).factorial:ℝ)*R^(d*an d))*X^d<((∏i,q i:ℕ):ℝ)):
  ∃F:MvPolynomial (Fin 2) ℤ,F≠0/\F.totalDegree≤d/\MvPolynomial.eval root F=0/\(aa F:ℝ)≤
    ((an d).factorial:ℝ)*R^(d*an d):=by
 obtain ⟨H,hH,e3, _hvanish,e4,ea⟩:=dU d hd R hR point eb
 have g1:=dx H e3 hX (fun k=> -root k)
  (fun k=>by simpa only [Int.cast_neg,abs_neg] using g2 k)
 have f2:=mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left e4 (Nat.cast_nonneg ((d+2).choose 2)))
  (pow_nonneg (zero_le_one.trans hX) d)
 have f1:=(g1.trans f2).trans_lt h0
 have h3:(MvPolynomial.eval (fun k=> -root k) H).natAbs< ∏i,q i:=by
  have hcast:((MvPolynomial.eval (fun k=> -root k) H).natAbs:ℝ)<((∏i,q i:ℕ):ℝ):=by
   simpa only [Nat.cast_natAbs,Int.cast_abs] using f1
  exact_mod_cast hcast
 have hzero:MvPolynomial.eval (fun k=> -root k) H=0:=by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (ea root q hq hinj hdiv)
  simpa only [Int.natAbs_natCast] using h3
 refine ⟨aD H,ev hH, ?_, ?_, ?_⟩
 ·simpa only [ei] using e3
 ·simpa only [eN] using hzero
 ·simpa only [ey] using e4
end
end o
end AlgebraicCorridorValueBound
section AlgebraicCorridorScaleProduction
namespace o.U
noncomputable section
open Filter
open scoped BigOperators
theorem iU: ∀ᶠ N:ℝ in atTop,bN N≤(height N:ℝ):=by
 filter_upwards [ao,bt.eventually_gt_atTop (2000000000000000:ℝ)] with N e3 e4
 have ea:2000000000000000*L N^5<L N^6:=by
  calc
   _<L N*L N^5:=mul_lt_mul_of_pos_right e4 (pow_pos (zero_lt_one.trans_le e3.2.2) 5)
   _= _:=by ring
 have eb:=(g5 e3.2.1 e3.2.2).trans_lt ea
 have hc:=(Real.log_lt_iff_lt_exp (f0 e3.2.1)).mp eb
 exact hc.le.trans (Nat.le_ceil _)
theorem ja: ∀ᶠ N:ℝ in atTop,bY N<z N^Y N:=by
 filter_upwards [ao,c3 3000000000000000 5] with N e3 eb
 have hN:0<N:=zero_lt_one.trans e3.1
 have hu:0<u N:=by unfold u;linarith [e3.2.2]
 have hd:(1:ℝ)≤degree N:=by exact_mod_cast (ba e3.2.2).1
 have f1:0<O N:=zero_lt_one.trans_le e3.2.1
 have e4:Real.log (bY N)<((Y N:ℝ)/u N)*O N:=by
  calc
   _≤(degree N:ℝ)*O N+3000000000000000*L N^5:=lh hN e3.2.1 e3.2.2
   _<(degree N:ℝ)*O N+O N:=by linarith only [eb]
   _≤(2*(degree N:ℝ))*O N:=by nlinarith
   _≤ _:=mul_le_mul_of_nonneg_right (eU hu) f1.le
 have ea:Real.log (z N^Y N)=((Y N:ℝ)/u N)*O N:=by
  rw [Real.log_pow,cL hN hu]
  ring
 rw [<-ea] at e4
 exact (Real.log_lt_log_iff (lB hN e3.2.1) (pow_pos (cq hN hu) _)).mp e4
theorem gd {N:ℝ} (hN:0<N) (hu:0<u N)
  (hr:0<Y N) (q:Fin (Y N)->ℕ)
  (e3: ∀i,z N<(q i:ℝ)):
  z N^Y N<((∏i,q i:ℕ):ℝ):=by
 letI:Nonempty (Fin (Y N)):=⟨⟨0,hr⟩⟩
 have hp:=Finset.prod_lt_prod_of_nonempty (s:=Finset.univ)
  (f:=fun _:Fin (Y N)=>z N) (g:=fun i=>(q i:ℝ))
  (fun _ _=>cq hN hu) (fun i _=>e3 i) Finset.univ_nonempty
 simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Nat.cast_prod] using hp
theorem mV {N:ℝ} (hN:0<N) (hu:0<u N)
  (hr:0<Y N) (q:Fin (Y N)->ℕ)
  (e3: ∀i,z N<(q i:ℝ)):
  ((Y N:ℝ)/u N)*O N<Real.log ((∏i,q i:ℕ):ℝ):=by
 have h:=Real.log_lt_log (pow_pos (cq hN hu) _)
  (gd hN hu hr q e3)
 rw [Real.log_pow,cL hN hu] at h
 convert h using 1<;>ring
theorem kp: ∀ᶠ N:ℝ in atTop, ∀(root:Fin 2->ℤ) (point:Fin (Y N)->Fin 2->ℤ) (q:Fin (Y N)->ℕ),(∀i k, |(point i k:ℝ)| ≤(radius N:ℝ))->(∀k, |(root k:ℝ)| ≤4*N)->(∀i,(q i).Prime)->Function.Injective q->(∀i,z N<(q i:ℝ))->(∀i k,(q i:ℤ)∣root k+point i k)-> ∃F:MvPolynomial (Fin 2) ℤ,F≠0/\F.totalDegree≤degree N/\MvPolynomial.eval root F=0/\aa F≤height N:=by
 filter_upwards [ao,iU,ja] with N e3 eb g1
 intro root point q f2 g2 hq hinj f1 hdiv
 have hN:0<N:=zero_lt_one.trans e3.1
 have hu:0<u N:=by unfold u;linarith [e3.2.2]
 have hr:0<Y N:=(cb e3.2.2).1
 have e4:=g1.trans (gd hN hu hr q f1)
 have hR:(1:ℝ)≤radius N:=by exact_mod_cast (fd e3.2.1).1
 have hX:(1:ℝ)≤4*N:=by linarith [e3.1]
 have h0:((degree N+2).choose 2:ℝ)*
   (((an (degree N)).factorial:ℝ)*(radius N:ℝ)^(degree N*an (degree N)))*
   (4*N)^degree N<((∏i,q i:ℕ):ℝ):=by
  simpa only [bY,bN,Y,<-bQ,Nat.cast_add,Nat.cast_one] using e4
 obtain ⟨F,hF,ea,hzero,hbound⟩:=
  fj (degree N) (ba e3.2.2).1
   (radius N:ℝ) (4*N) hR hX root point q f2 g2 hq hinj hdiv h0
 refine ⟨F,hF,ea,hzero, ?_⟩
 have hh:(aa F:ℝ)≤(height N:ℝ):=hbound.trans eb
 exact_mod_cast hh
end
end o.U
end AlgebraicCorridorScaleProduction
section AlgebraicCorridorOffsets
namespace o
noncomputable section
def c7 (p:LatticePoint):Fin 2->Nat:=Fin.cases p.x (fun _=>p.y)
def dk (base point:LatticePoint):Fin 2->Int:=
 fun k=>(c7 point k:Int)-c7 base k
def aY (base:LatticePoint):Fin 2->Int:=
 fun k=>(c7 base k:Int)
@[simp] theorem mP (p:LatticePoint):c7 p 0=p.x:=rfl
@[simp] theorem mQ (p:LatticePoint):c7 p 1=p.y:=rfl
theorem kH (base point:LatticePoint) (k:Fin 2):aY base k+dk base point k=(c7 point k:Int):=by
 unfold aY dk
 ring
theorem fE {a b B:Nat}
  (e3:Nat.dist a b≤B):
  Int.natAbs ((a:Int)-(b:Int))≤B:=by
 rcases le_total b a with e4 | hab
 ·rw [Int.natAbs_natCast_sub_natCast_of_ge e4]
  rw [Nat.dist_eq_sub_of_le_right e4] at e3
  exact e3
 ·have ea:(a:Int)-(b:Int)= -((b:Int)-(a:Int)):=by ring
  rw [ea,Int.natAbs_neg,Int.natAbs_natCast_sub_natCast_of_ge hab]
  rw [Nat.dist_eq_sub_of_le hab] at e3
  exact e3
theorem js
  {base point:LatticePoint} {B:Nat}
  (hx:Nat.dist point.x base.x≤B)
  (hy:Nat.dist point.y base.y≤B):
  ∀k, |((dk base point k:Int):ℝ)| ≤B:=by
 intro k
 fin_cases k
 ·have h:=fE hx
  have h':((point.x:Int)-(base.x:Int)).natAbs≤B:=by
   exact h
  change |(((point.x:Int)-(base.x:Int):Int):ℝ)| ≤B
  simpa only [Nat.cast_natAbs,Int.cast_abs] using (show
   ((((point.x:Int)-(base.x:Int)).natAbs:ℝ)≤B) by exact_mod_cast h')
 ·have h:=fE hy
  have h':((point.y:Int)-(base.y:Int)).natAbs≤B:=by
   exact h
  change |(((point.y:Int)-(base.y:Int):Int):ℝ)| ≤B
  simpa only [Nat.cast_natAbs,Int.cast_abs] using (show
   ((((point.y:Int)-(base.y:Int)).natAbs:ℝ)≤B) by exact_mod_cast h')
theorem l3 {base:LatticePoint} {X:Nat}
  (hx:base.x≤X) (hy:base.y≤X):
  ∀k, |(aY base k:ℝ)| ≤X:=by
 intro k
 fin_cases k<;>simp [aY,c7]
 ·exact_mod_cast hx
 ·exact_mod_cast hy
theorem jl
  {base point:LatticePoint} {q:Nat}
  (e3:q∣point.x) (e4:q∣point.y):
  ∀k,(q:Int)∣aY base k+dk base point k:=by
 intro k
 rw [kH]
 fin_cases k
 ·exact_mod_cast e3
 ·exact_mod_cast e4
theorem fw
  {N:Real} {base:LatticePoint}
  (hN:0<N)
  (h5: ∀(root:Fin 2->Int)
    (point:Fin (U.Y N)->Fin 2->Int)
    (q:Fin (U.Y N)->Nat),(∀i k, |(point i k:Real)| ≤U.radius N)->(∀k, |(root k:Real)| ≤4*N)->(∀i,(q i).Prime)->Function.Injective q->(∀i,U.z N<(q i:Real))->(∀i k,(q i:Int)∣root k+point i k)->
    ∃F:MvPolynomial (Fin 2) Int,F≠0/\F.totalDegree≤U.degree N/\MvPolynomial.eval root F=0/\aa F≤U.height N)
  (e3:Fin (U.Y N)->LatticePoint)
  (f1: ∀i,Nat.dist (e3 i).x base.x≤U.radius N/\Nat.dist (e3 i).y base.y≤U.radius N)
  (hq:Fin (U.Y N)->Nat)
  (h3: ∀i,(hq i).Prime) (h6:Function.Injective hq)
  (h0: ∀i,U.z N<(hq i:Real))
  (eb: ∀i,(hq i)∣(e3 i).x/\(hq i)∣(e3 i).y)
  (ea:base.x≤Nat.floor (4*N)/\base.y≤Nat.floor (4*N)):
  ∃F:MvPolynomial (Fin 2) Int,F≠0/\F.totalDegree≤U.degree N/\MvPolynomial.eval (aY base) F=0/\aa F≤U.height N:=by
 let e4:Fin (U.Y N)->Fin 2->Int:=
  fun i k=>dk base (e3 i) k
 have f2: ∀i k, |(e4 i k:Real)| ≤U.radius N:=by
  intro i k
  exact js (f1 i).1 (f1 i).2 k
 have g1: ∀k, |(aY base k:Real)| ≤4*N:=by
  intro k
  have hx:base.x≤Nat.floor (4*N):=ea.1
  have hy:base.y≤Nat.floor (4*N):=ea.2
  have h4:(Nat.floor (4*N):Real)≤4*N:=Nat.floor_le (by positivity)
  exact (l3 (X:=Nat.floor (4*N)) hx hy k).trans h4
 have g2: ∀i k,(hq i:Int)∣aY base k+e4 i k:=by
  intro i k
  exact jl (eb i).1 (eb i).2 k
 obtain ⟨F,hF,hd,hz,hh⟩:=h5 (aY base) e4 hq
  f2 g1 h3 h6 h0 g2
 exact ⟨F,hF,hd,hz,hh⟩
end
end o
end AlgebraicCorridorOffsets
section AlgebraicCorridorScaleThreshold
namespace o.U
noncomputable section
open Filter
def d9 (N:Real):Prop:= ∀(root:Fin 2->Int) (point:Fin (Y N)->Fin 2->Int)
  (q:Fin (Y N)->Nat),(∀i k, |(point i k:Real)| ≤radius N)->(∀k, |(root k:Real)| ≤4*N)->(∀i,(q i).Prime)->Function.Injective q->(∀i,z N<(q i:Real))->(∀i k,(q i:Int)∣root k+point i k)->
  ∃F:MvPolynomial (Fin 2) Int,F≠0/\F.totalDegree≤degree N/\MvPolynomial.eval root F=0/\aa F≤height N
theorem fL: ∀ᶠ N:Real in atTop,d9 N:=by
 simpa only [d9] using kp
theorem mv: ∃e3:Real, ∀N≥e3,d9 N:=eventually_atTop.mp fL
theorem mn
  {N e4:Real} (f2:0<N) (hN:e4≤N)
  (f1: ∀N≥e4,d9 N)
  {base:LatticePoint}
  (e3:Fin (Y N)->LatticePoint)
  (h3: ∀i,Nat.dist (e3 i).x base.x≤radius N/\Nat.dist (e3 i).y base.y≤radius N)
  (q:Fin (Y N)->Nat)
  (eb: ∀i,(q i).Prime) (h0:Function.Injective q)
  (ea: ∀i,z N<(q i:Real))
  (g2: ∀i,(q i)∣(e3 i).x/\(q i)∣(e3 i).y)
  (g1:base.x≤Nat.floor (4*N)/\base.y≤Nat.floor (4*N)):
  ∃F:MvPolynomial (Fin 2) Int,F≠0/\F.totalDegree≤degree N/\MvPolynomial.eval (aY base) F=0/\aa F≤height N:=by
 apply fw f2 (f1 N hN)
  e3 h3 q eb h0 ea g2 g1
end
end o.U
end AlgebraicCorridorScaleThreshold
section AlgebraicCorridorCrossingAlgebraic
namespace o.U
noncomputable section
theorem iR
  {N:ℝ} (hN:0<N) (hl:d9 N)
  {lower:ℕ}
  (row:Fin (Y N)->ℕ) (ht:Function.Injective row)
  (h7: ∀i,aF (z N) (row i))
  (h6: ∀i,lower≤row i/\row i<lower+ar N)
  (f2:(ar N:ℝ)<z N)
  (eb: ∀i,Composite (row i))
  (h4: ∀x:ℕ,Nat.floor (N/2)≤x-> ∃e4 e3:ℕ,e4<x/\x<e3/\e4<e3/\x≤e4+aS N/\e3≤x+aS N/\(∀y,a9 lower (ar N) {x:=e4,y:=y}->a1 {x:=e4,y:=y})/\(∀y,a9 lower (ar N) {x:=e3,y:=y}->a1 {x:=e3,y:=y}))
  {start finish:LatticePoint}
  (walk:ab.Walk start finish)
  (h5:2≤ar N)
  (h0:start.y≤lower)
  (f1:lower+ar N-1≤finish.y)
  (g1: ∀p,p∈walk.support->1<p.x/\1<p.y)
  (h3: ∀p,p∈walk.support->Nat.floor (N/2)≤p.x)
  (ho: ∀p,p∈walk.support-> am p)
  (hr: ∀p,p∈walk.support->p.x≤Nat.floor (4*N)/\p.y≤Nat.floor (4*N)):
  ∃base:LatticePoint,base∈walk.support/\ ∃F:MvPolynomial (Fin 2) ℤ,F≠0/\F.totalDegree≤degree N/\MvPolynomial.eval (aY base) F=0/\aa F≤height N:=by
 obtain ⟨base,point,q,ea,hn,hu,hqPrime,hqLarge,hqDiv,hqInj⟩:=
  fB row ht h7 h6
   f2 eb h4 walk h5 h0
   f1 g1 h3 ho
 have g2: ∀i,Nat.dist (point i).x base.x≤radius N/\
   Nat.dist (point i).y base.y≤radius N:=by
  intro i
  have hi:=hn i
  constructor<;>unfold radius<;>omega
 obtain ⟨F,hF,hd,hz,hh⟩:=
  fw hN hl point g2 q
   hqPrime hqInj hqLarge hqDiv (hr base ea)
 exact ⟨base,ea,F,hF,hd,hz,hh⟩
end
end o.U
end AlgebraicCorridorCrossingAlgebraic
section AlgebraicCorridorGeometricScale
namespace o.U
noncomputable section
open Filter
theorem kW: ∀ᶠ N:ℝ in atTop,(ar N:ℝ)<z N:=by
 filter_upwards [ao,c3 3000 2,b2.eventually_gt_atTop (10002:ℝ)] with N e3 h0 g2
 have ea:0<N:=zero_lt_one.trans e3.1
 have f2:0<O N:=zero_lt_one.trans_le e3.2.1
 have h3:0<L N:=zero_lt_one.trans_le e3.2.2
 have hu:0<u N:=by unfold u;positivity
 have h4:(ar N:ℝ)≤10000*O N^2+1:=
  (Nat.ceil_lt_add_one (by positivity:0≤10000*O N^2)).le
 have e4:(ar N:ℝ)<O N^3:=by
  nlinarith [sq_nonneg (O N-1)]
 have eb:3*L N<O N/u N:=by
  unfold u
  apply (lt_div_iff₀ (by positivity:0<1000*L N)).mpr
  nlinarith
 have g1:z N=Real.exp (O N/u N):=by
  rw [<-cL ea hu,Real.exp_log (cq ea hu)]
 have f1:O N^3=Real.exp (3*L N):=by
  calc
   O N^3=Real.exp (L N)^3:=by
    rw [bP f2]
   _=Real.exp ((3:ℝ)*L N):=(Real.exp_nat_mul (L N) 3).symm
 rw [f1] at e4
 rw [g1]
 exact e4.trans (Real.exp_lt_exp.mpr eb)
theorem jW: ∀ᶠ N:ℝ in atTop,2*z N<(Nat.floor (N/2):ℝ):=by
 filter_upwards [ao,eventually_ge_atTop (64:ℝ)] with N e3 g1
 have hN:1≤N:=e3.1.le
 have hu:0<u N:=by unfold u;nlinarith [e3.2.2]
 have e4:1/u N≤(1/2:ℝ):=by
  unfold u
  rw [div_le_iff₀ (mul_pos (by norm_num)
   (zero_lt_one.trans_le e3.2.2))]
  nlinarith [e3.2.2]
 have f1:z N≤Real.sqrt N:=by
  unfold z
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hN e4
 have f2:Real.sqrt N≤N/8:=by
  rw [Real.sqrt_le_iff]
  constructor
  ·positivity
  ·nlinarith [sq_nonneg (N-64)]
 have ea:2*z N+1≤N/2:=by
  nlinarith
 have eb:=Nat.lt_floor_add_one (N/2)
 exact lt_of_lt_of_le (by linarith:2*z N<N/2-1)
  (by linarith:N/2-1≤(Nat.floor (N/2):ℝ))
theorem l4: ∀ᶠ N:ℝ in atTop,2≤ar N:=by
 filter_upwards [ao] with N ea
 have eb:10000*O N^2≤(ar N:ℝ):=Nat.le_ceil _
 have e3:0<O N:=zero_lt_one.trans_le ea.2.1
 have e4:(2:ℝ)≤ar N:=by nlinarith [sq_pos_of_pos e3]
 exact_mod_cast e4
end
end o.U
end AlgebraicCorridorGeometricScale
section AlgebraicCorridorBadCrossingScale
namespace o.U
noncomputable section
open Filter
theorem fi: ∀ᶠ N:ℝ in atTop, ∀{lower T:ℕ}
   {start finish:LatticePoint}
   (walk:ab.Walk start finish),Nat.floor (N/2)≤lower->lower+T-1≤Nat.floor (4*N)->N^(9/10:ℝ)≤(T:ℝ)->start.y≤lower->lower+T-1≤finish.y->(∀p,p∈walk.support->1<p.x/\1<p.y)->(∀p,p∈walk.support->Nat.floor (N/2)≤p.x)->(∀p,p∈walk.support-> am p)->
   (∀p,p∈walk.support->p.x≤Nat.floor (4*N)/\p.y≤Nat.floor (4*N))->
   ∃base:LatticePoint,base∈walk.support/\ ∃F:MvPolynomial (Fin 2) ℤ,F≠0/\F.totalDegree≤degree N/\MvPolynomial.eval (aY base) F=0/\aa F≤height N:=by
 filter_upwards [ao,jW,kW,l4,kX,k1,fL,
  lU.eventually_ge_atTop (2:ℝ)] with
   N hB hA hr hl hz hh ht hN
 intro lower T start finish walk eb hK hT hu hH
  hcoordinate hwalkXLower hbad hbox
 have hv:0<N:=zero_lt_one.trans hB.1
 have hE:0<lower:=by
  have h7:(0:ℝ)<(Nat.floor (N/2):ℝ):=
   (show 0<2*z N by nlinarith).trans hA
  exact lt_of_lt_of_le (by exact_mod_cast h7) eb
 obtain ⟨e3,row,hC,f2,ho,hrowComposite,hrough⟩:=hz lower T eb hT
 have h6:1<e3:=by
  have hM:0<z N:=by linarith
  have hF:(Nat.floor (N/2):ℝ)≤lower:=by exact_mod_cast eb
  have hn:(2:ℝ)<lower:=by linarith
  have hJ:2<lower:=by exact_mod_cast hn
  omega
 have g1:e3+ar N-1≤Nat.floor (4*N):=by
  omega
 have h0: ∀x:ℕ,Nat.floor (N/2)≤x->
   ∃ea e4:ℕ,ea<x/\x<e4/\ea<e4/\x≤ea+aS N/\e4≤x+aS N/\(∀y,a9 e3 (ar N) {x:=ea,y:=y}->a1 {x:=ea,y:=y})/\(∀y,a9 e3 (ar N) {x:=e4,y:=y}->a1 {x:=e4,y:=y}):=by
  intro x hx
  obtain ⟨ea,e4,h1,h2,h3,h4,h5,hw,he⟩:=hh e3 x h6 g1 hx
  exact ⟨ea,e4,h1,h2,h3,h4,h5,fun y hy=>hw y hy.1 hy.2,
   fun y hy=>he y hy.1 hy.2⟩
 have g2:start.y≤e3:=hu.trans f2.1
 have f1:e3+ar N-1≤finish.y:=by
  omega
 exact iR hv ht row hC hrough
  ho hr hrowComposite h0 walk hl g2
  f1 hcoordinate hwalkXLower hbad hbox
end
end o.U
end AlgebraicCorridorBadCrossingScale
section AlgebraicCorridorTarget
namespace o
open Filter MeasureTheory
def aA:Set ℝ:=Set.Ioo (4/3:ℝ) (5/3:ℝ)
def d5 (α:ℝ):Prop:= ∃P:ℕ->LatticePoint,Function.Injective P/\(∀n,a1 (P n))/\(∀n,a8 (P n) (P (n+1)))/\Tendsto (fun n=>(P n).x/((P n).y:ℝ)) atTop (nhds α)
def fM:Prop:= ∀ᵐ α:ℝ ∂(volume.restrict aA),d5 α
theorem fp:0<volume aA:=by
 norm_num [aA,Real.volume_Ioo]
end o
end AlgebraicCorridorTarget
section DirectionDefs
namespace o.U
noncomputable section
def aj (j:ℕ):ℝ:=(2:ℝ)^j
def aB (N α:ℝ) (p:LatticePoint):Prop:=N/2≤(p.x:ℝ)/\(p.x:ℝ)≤4*N/\N/2≤(p.y:ℝ)/\(p.y:ℝ)≤4*N/\
 |(p.x:ℝ)/(p.y:ℝ)-α| ≤a7 N
def bL (N α:ℝ):Prop:= ∀p:LatticePoint,aB N α p-> ∀F:MvPolynomial (Fin 2) ℤ,F≠0->F.totalDegree≤degree N->aa F≤height N->MvPolynomial.eval ![(p.x:ℤ),(p.y:ℤ)] F≠0
end
end o.U
end DirectionDefs
section AlgebraicCorridorDirectionAvoidance
namespace o.U
noncomputable section
open Filter MeasureTheory
theorem gE: ∀ᶠ N:ℝ in atTop, ∀α:ℝ,bL N α-> ∀{lower T:ℕ} {start finish:LatticePoint}
    (walk:ab.Walk start finish),Nat.floor (N/2)≤lower->lower+T-1≤Nat.floor (4*N)->N^(9/10:ℝ)≤(T:ℝ)->start.y≤lower->lower+T-1≤finish.y->(∀p,p∈walk.support->aB N α p)->
    ¬(∀p,p∈walk.support-> am p):=by
 filter_upwards [fi,eventually_ge_atTop (8:ℝ)] with N eb hN
 intro α ea lower T start finish walk hl hu hT hs hf e3 f2
 have e4: ∀p,p∈walk.support->1<p.x/\1<p.y:=by
  intro p hp
  have h:=e3 p hp
  have hx:(1:ℝ)<p.x:=by linarith [h.1]
  have hy:(1:ℝ)<p.y:=by linarith [h.2.2.1]
  exact ⟨by exact_mod_cast hx,by exact_mod_cast hy⟩
 have g2: ∀p,p∈walk.support->Nat.floor (N/2)≤p.x:=by
  intro p hp
  have h:=e3 p hp
  exact_mod_cast (Nat.floor_le (by linarith:0≤N/2)).trans h.1
 have g1: ∀p,p∈walk.support->
   p.x≤Nat.floor (4*N)/\p.y≤Nat.floor (4*N):=by
  intro p hp
  have h:=e3 p hp
  exact ⟨Nat.le_floor h.2.1,Nat.le_floor h.2.2.2.1⟩
 obtain ⟨base,hb,F,hF,hd,hz,hh⟩:=eb walk hl hu hT hs hf e4 g2 f2 g1
 apply ea base (e3 base hb) F hF hd hh
 have f1:aY base= ![(base.x:ℤ),(base.y:ℤ)]:=by
  funext k
  fin_cases k<;>rfl
 rwa [f1] at hz
end
end o.U
end AlgebraicCorridorDirectionAvoidance
section AlgebraicCorridorSafeCrossing
namespace o
noncomputable section
theorem U.j8: ∀ᶠ N:ℝ in Filter.atTop, ∀(α:ℝ) (R:I),bL N α->2<R.left->1<R.bottom->R.bottom<R.top->Nat.floor (N/2)≤R.bottom->R.top≤Nat.floor (4*N)->N^(9/10:ℝ)≤((R.top-R.bottom+1:ℕ):ℝ)->(∀p,R.a6 p->aB N α p)->R.aO:=by
 filter_upwards [gE]
  with N ea
 intro α R e4 hl hb e3 f2 g2 f1 eb
 by_contra g1
 obtain ⟨a,b,ha,h0,w,hw⟩:=R.dX hl hb e3 g1
 apply ea α e4 (lower:=R.bottom)
  (T:=R.top-R.bottom+1) w f2 (by omega) f1
   (by omega) (by omega)
   (fun p hp=>eb p (hw p hp).1)
 exact fun p hp=>(hw p hp).2
end
end o
end AlgebraicCorridorSafeCrossing
section AlgebraicCorridorPolynomialTranspose
namespace o
noncomputable section
def bE:Fin 2≃Fin 2:=Equiv.swap 0 1
def b3 (F:MvPolynomial (Fin 2) ℤ):=MvPolynomial.rename bE F
theorem em (F:MvPolynomial (Fin 2) ℤ):b3 (b3 F)=F:=by
 unfold b3
 rw [MvPolynomial.rename_rename]
 have h:(bE∘bE)=id:=by
  funext i
  fin_cases i<;>simp [bE]
 rw [h,MvPolynomial.rename_id_apply]
theorem j6 {F:MvPolynomial (Fin 2) ℤ}
  (hF:F≠0):b3 F≠0:=by
 intro h
 have hh:=congrArg b3 h
 rw [em] at hh
 exact hF (by simpa [b3] using hh)
theorem iH (F:MvPolynomial (Fin 2) ℤ):(b3 F).totalDegree=F.totalDegree:=by
 apply le_antisymm (MvPolynomial.totalDegree_rename_le _ _)
 have h:=MvPolynomial.totalDegree_rename_le bE
  (b3 F)
 change (b3 (b3 F)).totalDegree≤ _ at h
 rwa [em] at h
theorem ju (F:MvPolynomial (Fin 2) ℤ) (p:LatticePoint):MvPolynomial.eval (aY p) (b3 F)=MvPolynomial.eval (aY (ag p)) F:=by
 unfold b3
 rw [MvPolynomial.eval_rename]
 have heq:aY p∘bE=aY (ag p):=by
  funext i
  fin_cases i<;>simp [bE,aY,ag,c7,Function.comp_def]<;>rfl
 rw [heq]
theorem fy (F:MvPolynomial (Fin 2) ℤ):aa (b3 F)≤aa F:=by
 unfold aa
 apply Finset.sup_le
 intro e he
 have hs:=MvPolynomial.support_rename_of_injective
  (p:=F) bE.injective
 change e∈(MvPolynomial.rename bE F).support at he
 rw [hs,Finset.mem_image] at he
 obtain ⟨d,hd,rfl⟩:=he
 rw [b3,MvPolynomial.coeff_rename_mapDomain
  bE bE.injective]
 exact Finset.le_sup (f:=fun e=>(MvPolynomial.coeff e F).natAbs) hd
theorem jj (F:MvPolynomial (Fin 2) ℤ):aa (b3 F)=aa F:=by
 apply le_antisymm (fy F)
 have h:=fy (b3 F)
 rwa [em] at h
theorem U.jo: ∀ᶠ N:ℝ in Filter.atTop, ∀(α:ℝ) (R:I),bL N α->2<R.bottom->1<R.left->R.left<R.right->Nat.floor (N/2)≤R.left->R.right≤Nat.floor (4*N)->N^(9/10:ℝ)≤((R.right-R.left+1:ℕ):ℝ)->(∀p,R.a6 p->aB N α p)->R.bm:=by
 filter_upwards [fi,Filter.eventually_ge_atTop (8:ℝ)] with N eb hN
 intro α R ea hb hl f1 g2 hr h3 g1
 by_contra h6
 have hn: ¬R.transpose.aO:=
  fun h=>h6 (R.eg h)
 obtain ⟨a,b,ha,h5,w,hw⟩:=R.transpose.dX hb hl f1 hn
 have e3: ∀p∈w.support,aB N α (ag p):=by
  intro p hp
  exact g1 _ ((R.df (ag p)).mp
   (by simpa using (hw p hp).1))
 have e4: ∀p∈w.support,1<p.x/\1<p.y:=by
  intro p hp
  have h:=e3 p hp
  have hx:(1:ℝ)<p.x:=by
   have hh:=h.2.2.1
   change N/2≤(p.x:ℝ) at hh
   linarith
  have hy:(1:ℝ)<p.y:=by
   have hh:=h.1
   change N/2≤(p.y:ℝ) at hh
   linarith
  exact ⟨by exact_mod_cast hx,by exact_mod_cast hy⟩
 have h7: ∀p∈w.support,Nat.floor (N/2)≤p.x:=by
  intro p hp
  have h:=(e3 p hp).2.2.1
  exact_mod_cast (Nat.floor_le (by linarith:0≤N/2)).trans h
 have h4: ∀p∈w.support,
   p.x≤Nat.floor (4*N)/\p.y≤Nat.floor (4*N):=by
  intro p hp
  have h:=e3 p hp
  exact ⟨Nat.le_floor h.2.2.2.1,Nat.le_floor h.2.1⟩
 obtain ⟨base,f2,F,hF,hd,hz,hh⟩:=
  eb (lower:=R.left) (T:=R.right-R.left+1) w
   g2 (by omega) h3 (by exact ha.le) (by dsimp [I.transpose] at h5;omega)
   e4 h7 (fun p hp=>(hw p hp).2) h4
 have ho:MvPolynomial.eval (aY (ag base))
   (b3 F)=0:=by
  rw [ju,eX]
  exact hz
 have h0:aY (ag base)=
   ![((ag base).x:ℤ),((ag base).y:ℤ)]:=by
  funext i
  fin_cases i<;>rfl
 apply ea _ (e3 base f2) _ (j6 hF)
  (by rwa [iH])
  (by rwa [jj])
 rwa [h0] at ho
end
end o
end AlgebraicCorridorPolynomialTranspose
section CrossingDefs
namespace o.U
noncomputable section
def bi (N α:ℝ):Prop:= ∀R:I,(∀p,R.a6 p->aB N α p)->(R.bottom<R.top->N^(9/10:ℝ)≤((R.top-R.bottom+1:ℕ):ℝ)->R.aO)/\(R.left<R.right->N^(9/10:ℝ)≤((R.right-R.left+1:ℕ):ℝ)->R.bm)
end
end o.U
end CrossingDefs
section ContainedCrossings
namespace o
noncomputable section
open U
theorem I.kf {N α:ℝ}
  (R:I) (hN:8≤N)
  (h: ∀p,R.a6 p->aB N α p):
  2<R.left/\2<R.bottom/\Nat.floor (N/2)≤R.left/\Nat.floor (N/2)≤R.bottom/\R.right≤Nat.floor (4*N)/\R.top≤Nat.floor (4*N):=by
 have e4:=h ⟨R.left,R.bottom⟩
  ⟨le_rfl,R.horizontal,le_rfl,R.vertical⟩
 have e3:=h ⟨R.right,R.top⟩
  ⟨R.horizontal,le_rfl,R.vertical,le_rfl⟩
 have hl:N/2≤(R.left:ℝ):=e4.1
 have hb:N/2≤(R.bottom:ℝ):=e4.2.2.1
 have eb:Nat.floor (N/2)≤R.left:=by
  exact_mod_cast (Nat.floor_le (by linarith:0≤N/2)).trans hl
 have ea:Nat.floor (N/2)≤R.bottom:=by
  exact_mod_cast (Nat.floor_le (by linarith:0≤N/2)).trans hb
 refine ⟨?_, ?_,eb,ea,Nat.le_floor e3.2.1,Nat.le_floor e3.2.2.2.1⟩
 ·have hr:(2:ℝ)<R.left:=by linarith
  exact_mod_cast hr
 ·have hr:(2:ℝ)<R.bottom:=by linarith
  exact_mod_cast hr
theorem U.fS: ∀ᶠ N:ℝ in Filter.atTop, ∀α:ℝ,bL N α->bi N α:=by
 filter_upwards [j8,jo,Filter.eventually_ge_atTop (8:ℝ)] with N hh hv hN
 intro α eb R e3
 obtain ⟨hl,hb,f2,f1,g1,g2⟩:=R.kf hN e3
 exact ⟨fun ea e4=>hh α R eb hl (by omega) ea f1 g2 e4 e3,
  fun ea e4=>hv α R eb hb (by omega) ea f2 g1 e4 e3⟩
end
end o
end ContainedCrossings
section E1212Glue
namespace o
theorem d6 {n:ℕ} (h1:1<n) (hp: ¬n.Prime):Composite n:=by
 refine ⟨n.minFac,n/n.minFac,(Nat.minFac_prime (by omega)).one_lt, ?_,(Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm⟩
 have e4:n.minFac<n:=(Nat.not_prime_iff_minFac_lt (by omega)).mp hp
 by_contra h
 push_neg at h
 have e3:=Nat.mul_div_cancel' (Nat.minFac_dvd n)
 have h2:n.minFac*(n/n.minFac)≤n.minFac*1:=Nat.mul_le_mul_left _ h
 omega
theorem d3 {n:ℕ} (h:Composite n): ¬n.Prime:=by
 obtain ⟨a,b,ha,hb,rfl⟩:=h
 exact Nat.not_prime_mul (by omega) (by omega)
theorem bW (p:LatticePoint):a1 p↔
  (Nat.gcd p.x p.y=1/\1< min p.x p.y/\(¬p.x.Prime\/ ¬p.y.Prime)):=by
 constructor
 ·rintro ⟨hx,hy,hv,hc⟩
  refine ⟨hv,lt_min hx hy, ?_⟩
  rcases hc with hc | hc
  ·exact Or.inl (d3 hc)
  ·exact Or.inr (d3 hc)
 ·rintro ⟨hv,hm,hc⟩
  have hx:1<p.x:=(lt_min_iff.mp hm).1
  have hy:1<p.y:=(lt_min_iff.mp hm).2
  refine ⟨hx,hy,hv, ?_⟩
  rcases hc with hc | hc
  ·exact Or.inl (d6 hx hc)
  ·exact Or.inr (d6 hy hc)
def G4:SimpleGraph (ℕ×ℕ):=SimpleGraph.fromRel fun p q:ℕ×ℕ=>
 (p.1=q.1/\(p.2+1=q.2\/q.2+1=p.2))\/(p.2=q.2/\(p.1+1=q.1\/q.1+1=p.1))
def b8:ac→g G4 where
 toFun p:=(p.x,p.y)
 map_rel':=by
  intro p q h
  change a8 p q at h
  unfold a8 at h
  simp only [G4,SimpleGraph.fromRel_adj,ne_eq,Prod.mk.injEq]
  omega
def b7:G4→g ac where
 toFun p:=⟨p.1,p.2⟩
 map_rel':=by
  intro p q h
  simp only [G4,SimpleGraph.fromRel_adj,ne_eq,Prod.ext_iff] at h
  change a8 _ _
  unfold a8
  dsimp only
  omega
@[simp] theorem lR (p:LatticePoint):b8 p=(p.x,p.y):=rfl
@[simp] theorem lP (p:ℕ×ℕ):b7 p=⟨p.1,p.2⟩:=rfl
theorem dc {a b:LatticePoint} (w:ac.Walk a b) (p:ℕ×ℕ)
  (hp:p∈(w.map b8).support): ∃q∈w.support,(q.x,q.y)=p:=by
 rw [SimpleGraph.Walk.support_map,List.mem_map] at hp
 exact hp
theorem db {a b:ℕ×ℕ} (w:G4.Walk a b) (p:LatticePoint)
  (hp:p∈(w.map b7).support): ∃q∈w.support,(⟨q.1,q.2⟩:LatticePoint)=p:=by
 rw [SimpleGraph.Walk.support_map,List.mem_map] at hp
 exact hp
theorem gn (R:I) (h:R.aO): ∃(u v:ℕ×ℕ) (w:G4.Walk u v),u.1=R.left/\v.1=R.right/\ ∀p∈w.support,(R.left≤p.1/\p.1≤R.right/\R.bottom≤p.2/\p.2≤R.top)/\(Nat.gcd p.1 p.2=1/\1< min p.1 p.2/\(¬p.1.Prime\/ ¬p.2.Prime)):=by
 obtain ⟨a,c,ha,hc,w,hw⟩:=h
 refine ⟨b8 a,b8 c,w.map b8,ha,hc, ?_⟩
 intro p hp
 obtain ⟨q,hq,rfl⟩:=dc w p hp
 obtain ⟨hr,hs⟩:=hw q hq
 exact ⟨hr,(bW q).mp hs⟩
theorem gm (R:I)
  (h: ∃(u v:ℕ×ℕ) (w:G4.Walk u v),u.1=R.left/\v.1=R.right/\ ∀p∈w.support,(R.left≤p.1/\p.1≤R.right/\R.bottom≤p.2/\p.2≤R.top)/\(Nat.gcd p.1 p.2=1/\1< min p.1 p.2/\(¬p.1.Prime\/ ¬p.2.Prime))):
  R.aO:=by
 obtain ⟨u,v,w,hu,hv,hw⟩:=h
 refine ⟨b7 u,b7 v,hu,hv,w.map b7, ?_⟩
 intro p hp
 obtain ⟨q,hq,rfl⟩:=db w p hp
 obtain ⟨hr,hg⟩:=hw q hq
 exact ⟨hr,(bW _).mpr hg⟩
end o
end E1212Glue
section E1212GlueV
namespace o
theorem gs (R:I) (h:R.bm): ∃(u v:ℕ×ℕ) (w:G4.Walk u v),u.2=R.bottom/\v.2=R.top/\ ∀p∈w.support,(R.left≤p.1/\p.1≤R.right/\R.bottom≤p.2/\p.2≤R.top)/\(Nat.gcd p.1 p.2=1/\1< min p.1 p.2/\(¬p.1.Prime\/ ¬p.2.Prime)):=by
 obtain ⟨a,c,ha,hc,w,hw⟩:=h
 refine ⟨b8 a,b8 c,w.map b8,ha,hc, ?_⟩
 intro p hp
 obtain ⟨q,hq,rfl⟩:=dc w p hp
 obtain ⟨hr,hs⟩:=hw q hq
 exact ⟨hr,(bW q).mp hs⟩
theorem gr (R:I)
  (h: ∃(u v:ℕ×ℕ) (w:G4.Walk u v),u.2=R.bottom/\v.2=R.top/\ ∀p∈w.support,(R.left≤p.1/\p.1≤R.right/\R.bottom≤p.2/\p.2≤R.top)/\(Nat.gcd p.1 p.2=1/\1< min p.1 p.2/\(¬p.1.Prime\/ ¬p.2.Prime))):
  R.bm:=by
 obtain ⟨u,v,w,hu,hv,hw⟩:=h
 refine ⟨b7 u,b7 v,hu,hv,w.map b7, ?_⟩
 intro p hp
 obtain ⟨q,hq,rfl⟩:=db w p hp
 obtain ⟨hr,hg⟩:=hw q hq
 exact ⟨hr,(bW _).mpr hg⟩
end o
end E1212GlueV
section E1212ProofCross
namespace o
open Filter U
theorem gp:Tendsto (fun j:ℕ=>(2:ℝ)^j) atTop atTop:=
 tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
theorem lV:OMA.bs.H1:=by
 filter_upwards [gp.eventually fS] with j hj
 intro α f1 l r b t f2 hC e3 ea
 have eb:bL ((2:ℝ)^j) α:=by
  intro p hp F hF hd hh
  exact f1 p.x p.y hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 F hF hd hh
 let R:I:=⟨l,r,b,t,f2,e3.le⟩
 have e4: ∀p,R.a6 p->aB ((2:ℝ)^j) α p:=by
  intro p hp
  exact hC p.x p.y hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
 exact gn R ((hj α eb R e4).1 e3 ea)
theorem lW:OMA.bs.H2:=by
 filter_upwards [gp.eventually fS] with j hj
 intro α f1 l r b t f2 hC e3 ea
 have eb:bL ((2:ℝ)^j) α:=by
  intro p hp F hF hd hh
  exact f1 p.x p.y hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 F hF hd hh
 let R:I:=⟨l,r,b,t,e3.le,f2⟩
 have e4: ∀p,R.a6 p->aB ((2:ℝ)^j) α p:=by
  intro p hp
  exact hC p.x p.y hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
 exact gs R ((hj α eb R e4).2 e3 ea)
end o
end E1212ProofCross
theorem lt:OMA.bs.H1:=o.lV
end
section
section Target
namespace o
end o
end Target
section AlgebraicCorridorSupport
namespace o
noncomputable section
end
end o
end AlgebraicCorridorSupport
section PathExtraction
namespace o
end o
end PathExtraction
section E1212Star
namespace o
end o
end E1212Star
section AlgebraicCorridorLocalizedCrossing
namespace o
noncomputable section
end
end o
end AlgebraicCorridorLocalizedCrossing
section FinitePrefixCertificate
namespace o
instance:Fintype a3:=⟨{.east, .west, .north, .south},fun d=>by cases d<;>simp⟩
end o
end FinitePrefixCertificate
section FiniteReachability
namespace o
end o
end FiniteReachability
section AlgebraicCorridorRectangleReachability
namespace o
noncomputable section
end
end o
end AlgebraicCorridorRectangleReachability
section ConcreteSafeGraph
namespace o
end o
end ConcreteSafeGraph
section ConcreteComponentBoundary
namespace o
end o
end ConcreteComponentBoundary
section FiniteComponentBoundaryTrace
namespace o
end o
end FiniteComponentBoundaryTrace
section AlgebraicCorridorRectangleBoundary
namespace o
noncomputable section
end
end o
end AlgebraicCorridorRectangleBoundary
section AlgebraicCorridorAuxiliarySide
namespace o
noncomputable section
end
end o
end AlgebraicCorridorAuxiliarySide
section AlgebraicCorridorAugmentedBoundary
namespace o
noncomputable section
end
end o
end AlgebraicCorridorAugmentedBoundary
section AlgebraicCorridorWestBoundary
namespace o
noncomputable section
end
end o
end AlgebraicCorridorWestBoundary
section AlgebraicCorridorReturnOrbit
namespace o
noncomputable section
end
end o
end AlgebraicCorridorReturnOrbit
section AlgebraicCorridorBoundaryCorners
namespace o
noncomputable section
end
end o
end AlgebraicCorridorBoundaryCorners
section AlgebraicCorridorBoundaryLocation
namespace o
noncomputable section
end
end o
end AlgebraicCorridorBoundaryLocation
section AlgebraicCorridorReturnAvoidsWest
namespace o
noncomputable section
end
end o
end AlgebraicCorridorReturnAvoidsWest
section AlgebraicCorridorOrbitWalk
namespace o
noncomputable section
end
end o
end AlgebraicCorridorOrbitWalk
section AlgebraicCorridorRoughBand
namespace o
end o
end AlgebraicCorridorRoughBand
section AlgebraicCorridorLocalizedWitness
namespace o
noncomputable section
end
end o
end AlgebraicCorridorLocalizedWitness
section AlgebraicCorridorWalkInterval
namespace o
noncomputable section
end
end o
end AlgebraicCorridorWalkInterval
section AlgebraicCorridorBandRestriction
namespace o
noncomputable section
end
end o
end AlgebraicCorridorBandRestriction
section TransposeDefs
namespace o
noncomputable section
end
end o
end TransposeDefs
section AlgebraicCorridorTranspose
namespace o
noncomputable section
end
end o
end AlgebraicCorridorTranspose
section RosserTruncatedAlternating
namespace o
noncomputable section
open scoped BigOperators
end
end o
end RosserTruncatedAlternating
section RosserRestrictedPairing
namespace o
noncomputable section
open scoped BigOperators
variable {α:Type*} [DecidableEq α]
end
end o
end RosserRestrictedPairing
section E1212Base
namespace o
open scoped BigOperators
open Filter Topology
section DistinctNNActivity
variable {α:Type*} [DecidableEq α]
end DistinctNNActivity
noncomputable section
end
end o
end E1212Base
section AlgebraicCorridorBonferroni
namespace o
noncomputable section
open scoped BigOperators
end
end o
end AlgebraicCorridorBonferroni
section AlgebraicCorridorBonferroniTail
namespace o
noncomputable section
open scoped BigOperators NNReal
end
end o
end AlgebraicCorridorBonferroniTail
section AlgebraicCorridorBonferroniCard
namespace o
noncomputable section
open scoped BigOperators
end
end o
end AlgebraicCorridorBonferroniCard
section E1212Sieve
namespace o
noncomputable section
open scoped BigOperators
end
end o
end E1212Sieve
section AlgebraicCorridorBandState
namespace o
noncomputable section
end
end o
end AlgebraicCorridorBandState
section E1212Window
namespace o
noncomputable section
open scoped BigOperators
end
end o
end E1212Window
section AlgebraicCorridorMonomials
namespace o
noncomputable section
open scoped BigOperators
end
end o
end AlgebraicCorridorMonomials
section AlgebraicCorridorScales
namespace o.U
noncomputable section
open Filter
end
end o.U
end AlgebraicCorridorScales
section DBMertensSecond
open Finset Real Nat
namespace bj.dR
end bj.dR
end DBMertensSecond
section DBMertensThirdLower
namespace bj.dJ
open Real Finset
end bj.dJ
end DBMertensThirdLower
section DBPrimeReciprocalLower
open Finset Real Nat
namespace bj.dG
end bj.dG
end DBPrimeReciprocalLower
section E1212SupportScale
namespace o.U
noncomputable section
open Filter Real
end
end o.U
end E1212SupportScale
section E1212Support
namespace o.U
noncomputable section
open Filter Real
end
end o.U
end E1212Support
section AlgebraicCorridorBlockSelection
namespace o
noncomputable section
end
end o
end AlgebraicCorridorBlockSelection
section E1212Rows
namespace o.U
noncomputable section
open Filter Real
end
end o.U
end E1212Rows
section AlgebraicCorridorScaleLogBounds
namespace o.U
noncomputable section
end
end o.U
end AlgebraicCorridorScaleLogBounds
section AlgebraicCorridorCofactors
namespace o
noncomputable section
open scoped BigOperators
end
end o
end AlgebraicCorridorCofactors
section AlgebraicCorridorMaximalMinor
namespace o
noncomputable section
open scoped BigOperators
end
end o
end AlgebraicCorridorMaximalMinor
section AlgebraicCorridorSparsePolynomial
namespace o
noncomputable section
open scoped BigOperators
end
end o
end AlgebraicCorridorSparsePolynomial
section AlgebraicCorridorEvaluation
namespace o
open scoped BigOperators
end o
end AlgebraicCorridorEvaluation
section AlgebraicCorridorInterpolation
namespace o
noncomputable section
open scoped BigOperators
end
end o
end AlgebraicCorridorInterpolation
section AlgebraicCorridorNegation
namespace o
noncomputable section
open scoped BigOperators
end
end o
end AlgebraicCorridorNegation
section AlgebraicCorridorValueBound
namespace o
noncomputable section
open scoped BigOperators
end
end o
end AlgebraicCorridorValueBound
section AlgebraicCorridorScaleProduction
namespace o.U
noncomputable section
open Filter
open scoped BigOperators
end
end o.U
end AlgebraicCorridorScaleProduction
section AlgebraicCorridorOffsets
namespace o
noncomputable section
end
end o
end AlgebraicCorridorOffsets
section AlgebraicCorridorScaleThreshold
namespace o.U
noncomputable section
open Filter
end
end o.U
end AlgebraicCorridorScaleThreshold
section AlgebraicCorridorCrossingAlgebraic
namespace o.U
noncomputable section
end
end o.U
end AlgebraicCorridorCrossingAlgebraic
section AlgebraicCorridorGeometricScale
namespace o.U
noncomputable section
open Filter
end
end o.U
end AlgebraicCorridorGeometricScale
section AlgebraicCorridorBadCrossingScale
namespace o.U
noncomputable section
open Filter
end
end o.U
end AlgebraicCorridorBadCrossingScale
section AlgebraicCorridorTarget
namespace o
open Filter MeasureTheory
end o
end AlgebraicCorridorTarget
section DirectionDefs
namespace o.U
noncomputable section
end
end o.U
end DirectionDefs
section AlgebraicCorridorDirectionAvoidance
namespace o.U
noncomputable section
open Filter MeasureTheory
end
end o.U
end AlgebraicCorridorDirectionAvoidance
section AlgebraicCorridorSafeCrossing
namespace o
noncomputable section
end
end o
end AlgebraicCorridorSafeCrossing
section AlgebraicCorridorPolynomialTranspose
namespace o
noncomputable section
end
end o
end AlgebraicCorridorPolynomialTranspose
section CrossingDefs
namespace o.U
noncomputable section
end
end o.U
end CrossingDefs
section ContainedCrossings
namespace o
noncomputable section
open U
end
end o
end ContainedCrossings
section E1212Glue
namespace o
end o
end E1212Glue
section E1212GlueV
namespace o
end o
end E1212GlueV
section E1212ProofCross
namespace o
open Filter U
end o
end E1212ProofCross
theorem lu:OMA.bs.H2:=o.lW
end
section
section Target
namespace a4
structure LatticePoint where
 x:Nat
 y:Nat
deriving DecidableEq,Repr
def Composite (n:Nat):Prop:= ∃a b:Nat,1<a/\1<b/\n=a*b
def bu (p:LatticePoint):Prop:=Nat.gcd p.x p.y=1
def a1 (p:LatticePoint):Prop:=1<p.x/\1<p.y/\bu p/\(Composite p.x\/Composite p.y)
def a8 (p q:LatticePoint):Prop:=(q.x=p.x+1/\q.y=p.y)\/(p.x=q.x+1/\q.y=p.y)\/(q.y=p.y+1/\q.x=p.x)\/(p.y=q.y+1/\q.x=p.x)
def co (P:Nat->LatticePoint):Prop:= ∀B:Nat, ∃t:Nat,B≤(P t).x\/B≤(P t).y
def di (P:Nat->LatticePoint):Prop:=(∀t:Nat,a1 (P t))/\(∀t:Nat,a8 (P t) (P (t+1)))/\co P
def Erdos1212FullClose:Prop:= ∃P:Nat->LatticePoint,di P
end a4
end Target
section AlgebraicCorridorSupport
namespace a4
noncomputable section
theorem eE {v y:Nat}
  (hv:1<v) (hy:1<y) (hcomp:Composite v)
  (e3:Nat.Coprime v y):
  a1 {x:=v,y:=y}:=by
 exact ⟨hv,hy,e3,Or.inl hcomp⟩
theorem es
  {Q:Finset Nat} {v y:Nat}
  (e3: ∀q∈Q, ¬q∣v)
  (e4: ∀p,p.Prime->p∣y->p∈Q):
  Nat.Coprime v y:=by
 rw [<-not_not (a:=v.Coprime y),Nat.Prime.not_coprime_iff_dvd]
 push Not
 intro p hp ea eb
 exact e3 p (e4 p hp eb) ea
theorem ec
  {Q:Finset Nat} {v lower B y:Nat}
  (hv:1<v) (hcomp:Composite v)
  (e3: ∀q∈Q, ¬q∣v)
  (ea:1<lower)
  (eb:lower≤y/\y<lower+B)
  (e4: ∀p,p.Prime->p∣y->p∈Q):
  a1 {x:=v,y:=y}:=by
 apply eE hv (by omega) hcomp
 exact es e3 e4
theorem iB
  {Q:Finset Nat} {v lower B length:Nat}
  (hv:1<v) (hcomp:Composite v)
  (ea: ∀q∈Q, ¬q∣v)
  (eb:1<lower)
  (f1: ∀y,lower≤y->y<lower+B-> ∀p,p.Prime->p∣y->p∈Q)
  (e4:length<B):
  ∀i,i≤length->a1 {x:=v,y:=lower+i}:=by
 intro i hi
 have e3:i<B:=lt_of_le_of_lt hi e4
 apply ec hv hcomp ea eb
 ·have e3:i<B:=lt_of_le_of_lt hi e4
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left e3 _⟩
 ·exact f1 (lower+i) (Nat.le_add_right _ _) (Nat.add_lt_add_left e3 _)
end
end a4
end AlgebraicCorridorSupport
section PathExtraction
namespace a4
theorem LatticePoint.ext {p q:LatticePoint}
  (hx:p.x=q.x) (hy:p.y=q.y):p=q:=by
 cases p
 cases q
 simp_all
theorem LatticePoint.ext_iff {p q:LatticePoint}:p=q↔p.x=q.x/\p.y=q.y:=⟨fun h=>h▸⟨rfl,rfl⟩,fun h=>LatticePoint.ext h.1 h.2⟩
theorem e0
  {Prefix:Nat->Type*}
  [Finite (Prefix 0)] [forall n,Nonempty (Prefix n)]
  (project:{i j:Nat}->i<=j->Prefix j->Prefix i)
  (hv:forall {i} (e3:Prefix i),project (Nat.le_refl i) e3=e3)
  (hu:forall {i j k} (hij:i<=j) (ea:j<=k)
   (e3:Prefix k),project hij (project ea e3)=project (hij.trans ea) e3)
  (ho:forall i (e3:Prefix i),Set.Finite {g1:Prefix (i+1) |
    project (Nat.le_add_right i 1) g1=e3})
  (point:forall n,Prefix n->Nat->LatticePoint)
  (ht:forall {i j} (hij:i<=j) (e3:Prefix j)
   (t:Nat),t<=i->point i (project hij e3) t=point j e3 t)
  (safe:forall n (e3:Prefix n) (t:Nat),t<=n->a1 (point n e3 t))
  (hE:forall n (e3:Prefix n) (t:Nat),t<n->a8 (point n e3 t) (point n e3 (t+1)))
  (simple:forall n (e3:Prefix n) (s t:Nat),s<=n->t<=n->s≠t->point n e3 s≠point n e3 t):
  Erdos1212FullClose:=by
 let projection:{i j:Nat}->i<=j->Prefix j->Prefix i:=
  fun hij e3=>project hij e3
 have hl:forall {i} (e3:Prefix i),
   projection (by rfl) e3=e3:=by
  intro i e3
  simpa [projection] using hv e3
 have hh:forall {i j k} (hij:i<=j) (ea:j<=k)
   (e3:Prefix k),
   projection hij (projection ea e3)=projection (hij.trans ea) e3:=by
  intro i j k hij ea e3
  simpa [projection] using hu hij ea e3
 have h7:forall i (e3:Prefix i),
   Set.Finite {g1:Prefix (i+1) |
    projection (Nat.le_add_right i 1) g1=e3}:=by
  intro i e3
  simpa [projection] using ho i e3
 have hB:exists e4:(i:Nat)->Prefix i,
   forall {i j} (hij:i<=j),projection hij (e4 j)=e4 i:=by
  apply exists_seq_forall_proj_of_forall_finite projection
  ·intro i e3
   exact hl e3
  ·intro i j k hij ea e3
   exact hh hij ea e3
  ·intro i e3
   exact h7 i e3
 obtain ⟨e4,hF⟩:=hB
 let path:Nat->LatticePoint:=fun t=>point t (e4 t) t
 have eb (i j:Nat) (hij:i<=j):
   path i=point j (e4 j) i:=by
  have h3:=ht hij (e4 j) i (Nat.le_refl i)
  have hA:project hij (e4 j)=e4 i:=by
   simpa [projection] using hF hij
  rw [hA] at h3
  simpa [path] using h3
 have hC:forall t,a1 (path t):=by
  intro t
  exact safe t (e4 t) t (Nat.le_refl t)
 have hr:forall t,a8 (path t) (path (t+1)):=by
  intro t
  have hJ:=hE (t+1) (e4 (t+1)) t (by omega)
  rw [eb t (t+1) (by omega)]
  simpa [path] using hJ
 have hn:Function.Injective path:=by
  intro i j hij
  by_contra g2
  rcases Nat.lt_or_gt_of_ne g2 with h5 | h4
  ·have f1:=simple j (e4 j) i j
    (Nat.le_of_lt h5) (Nat.le_refl j) g2
   exact f1<|by
    rw [<-eb i j (Nat.le_of_lt h5)]
    simpa [path] using hij
  ·have hK:j≠i:=fun h=>g2 h.symm
   have f1:=simple i (e4 i) j i
    (Nat.le_of_lt h4) (Nat.le_refl i) hK
   exact f1<|by
    rw [<-eb j i (Nat.le_of_lt h4)]
    simpa [path] using hij.symm
 have hz:co path:=by
  intro bound
  by_contra f2
  push Not at f2
  let h0:Fin (bound*bound+1)->Fin bound×Fin bound:=
   fun t=>
    (⟨(path t.val).x,(f2 t.val).1⟩,⟨(path t.val).y,(f2 t.val).2⟩)
  have h6:Function.Injective h0:=by
   intro left right heq
   apply Fin.ext
   apply hn
   exact LatticePoint.ext
    (congr_arg (fun value=>value.1.val) heq)
    (congr_arg (fun value=>value.2.val) heq)
  have hH:=Fintype.card_le_of_injective h0 h6
  simp only [Fintype.card_fin,Fintype.card_prod] at hH
  omega
 exact ⟨path,hC,hr,hz⟩
end a4
end PathExtraction
section E1212Star
namespace a4
def aq (left right:LatticePoint):Prop:=left≠right/\left.x≤right.x+1/\right.x≤left.x+1/\left.y≤right.y+1/\right.y≤left.y+1
theorem cn {left right:LatticePoint}:aq left right->aq right left:=by
 rintro ⟨e3,e4,ea,eb,f1⟩
 exact ⟨e3.symm,ea,e4,f1,eb⟩
theorem f5 (point:LatticePoint): ¬aq point point:=by
 intro h
 exact h.1 rfl
abbrev ab:SimpleGraph LatticePoint where
 Adj:=aq
 symm:=⟨fun _ _ h↦cn h⟩
 loopless:=⟨f5⟩
@[simp] theorem l0 {p q:LatticePoint}:ab.Adj p q↔aq p q:=Iff.rfl
theorem d8 {left right:LatticePoint}
  (e3:aq left right):right.x≤left.x+1:=e3.2.2.1
theorem bC {left right:LatticePoint}
  (e3:aq left right):right.y≤left.y+1:=e3.2.2.2.2
theorem et
  {start finish:LatticePoint}
  (walk:ab.Walk start finish)
  {width:Nat}
  (h5:start.x<width)
  (g1:width≤finish.x):
  ∃index≤walk.length,(walk.getVert index).x=width:=by
 have e3: ∃index,index≤walk.length/\width≤(walk.getVert index).x:=
  ⟨walk.length,Nat.le_refl _,by simpa using g1⟩
 let first:=Nat.find e3
 have e4:=Nat.find_spec e3
 have eb:0<first:=by
  by_contra hnot
  have hzero:first=0:=by omega
  have hle:width≤ start.x:=by
   simpa [first,hzero] using e4.2
  omega
 have h3: ¬width≤(walk.getVert (first-1)).x:=by
  intro f2
  exact (Nat.find_min e3 (by simpa [first] using eb))
   ⟨by omega,f2⟩
 have f1:
   aq (walk.getVert (first-1)) (walk.getVert first):=by
  have g2:first-1<walk.length:=by omega
  have ea:=walk.adj_getVert_succ g2
  have h0:first-1+1=first:=by omega
  rw [h0] at ea
  exact ea
 refine ⟨first,e4.1, ?_⟩
 have h4:width≤(walk.getVert first).x:=by
  simpa [first] using e4.2
 have ea:=d8 f1
 omega
theorem eu
  {start finish:LatticePoint}
  (walk:ab.Walk start finish)
  {width:Nat}
  (h5:width<start.x)
  (g1:finish.x≤width):
  ∃index≤walk.length,(walk.getVert index).x=width:=by
 have e3: ∃index,index≤walk.length/\(walk.getVert index).x≤width:=
  ⟨walk.length,Nat.le_refl _,by simpa using g1⟩
 let first:=Nat.find e3
 have e4:=Nat.find_spec e3
 have eb:0<first:=by
  by_contra hnot
  have hzero:first=0:=by omega
  have hle:start.x≤width:=by
   simpa [first,hzero] using e4.2
  omega
 have h3: ¬(walk.getVert (first-1)).x≤width:=by
  intro f2
  exact (Nat.find_min e3 (by simpa [first] using eb))
   ⟨by omega,f2⟩
 have f1:
   aq (walk.getVert (first-1)) (walk.getVert first):=by
  have g2:first-1<walk.length:=by omega
  have ea:=walk.adj_getVert_succ g2
  have h0:first-1+1=first:=by omega
  rw [h0] at ea
  exact ea
 refine ⟨first,e4.1, ?_⟩
 have h4:(walk.getVert first).x≤width:=by
  simpa [first] using e4.2
 have ea:=d8 (cn f1)
 omega
theorem cW
  {start finish:LatticePoint}
  (walk:ab.Walk start finish)
  {height:Nat}
  (h5:start.y<height)
  (g1:height≤finish.y):
  ∃index≤walk.length,(walk.getVert index).y=height:=by
 have e3: ∃index,index≤walk.length/\height≤(walk.getVert index).y:=
  ⟨walk.length,Nat.le_refl _,by simpa using g1⟩
 let first:=Nat.find e3
 have e4:=Nat.find_spec e3
 have eb:0<first:=by
  by_contra hnot
  have hzero:first=0:=by omega
  have hle:height≤ start.y:=by
   simpa [first,hzero] using e4.2
  omega
 have h3: ¬height≤(walk.getVert (first-1)).y:=by
  intro f2
  exact (Nat.find_min e3 (by simpa [first] using eb))
   ⟨by omega,f2⟩
 have f1:
   aq (walk.getVert (first-1)) (walk.getVert first):=by
  have g2:first-1<walk.length:=by omega
  have ea:=walk.adj_getVert_succ g2
  have h0:first-1+1=first:=by omega
  rw [h0] at ea
  exact ea
 refine ⟨first,e4.1, ?_⟩
 have h4:height≤(walk.getVert first).y:=by
  simpa [first] using e4.2
 have ea:=bC f1
 omega
theorem jC
  {start finish:LatticePoint}
  (walk:ab.Walk start finish)
  {height:Nat}
  (h5:height<start.y)
  (g1:finish.y≤height):
  ∃index≤walk.length,(walk.getVert index).y=height:=by
 have e3: ∃index,index≤walk.length/\(walk.getVert index).y≤height:=
  ⟨walk.length,Nat.le_refl _,by simpa using g1⟩
 let first:=Nat.find e3
 have e4:=Nat.find_spec e3
 have eb:0<first:=by
  by_contra hnot
  have hzero:first=0:=by omega
  have hle:start.y≤height:=by
   simpa [first,hzero] using e4.2
  omega
 have h3: ¬(walk.getVert (first-1)).y≤height:=by
  intro f2
  exact (Nat.find_min e3 (by simpa [first] using eb))
   ⟨by omega,f2⟩
 have f1:
   aq (walk.getVert (first-1)) (walk.getVert first):=by
  have g2:first-1<walk.length:=by omega
  have ea:=walk.adj_getVert_succ g2
  have h0:first-1+1=first:=by omega
  rw [h0] at ea
  exact ea
 refine ⟨first,e4.1, ?_⟩
 have h4:(walk.getVert first).y≤height:=by
  simpa [first] using e4.2
 have ea:=bC (cn f1)
 omega
end a4
end E1212Star
section AlgebraicCorridorLocalizedCrossing
namespace a4
noncomputable section
def am (p:LatticePoint):Prop:= ¬a1 p
def a9 (lower B:Nat) (p:LatticePoint):Prop:=lower≤p.y/\p.y<lower+B
theorem dZ
  {lower B e3:Nat}
  (f2: ∀y,a9 lower B {x:=e3,y:=y}->a1 {x:=e3,y:=y})
  {start finish:LatticePoint} (walk:ab.Walk start finish)
  (g2:e3<start.x) (g1:finish.x≤e3)
  (h0: ∀p,p∈walk.support-> a9 lower B p)
  (h4: ∀p,p∈walk.support-> am p):False:=by
 obtain ⟨index,h5,e4⟩:=eu walk g2 g1
 have f1:=walk.getVert_mem_support index
 have ea:=h0 _ f1
 have h3:=f2 (walk.getVert index).y (by
  exact ⟨e4▸ea.1,e4▸ea.2⟩)
 have eb:=h4 _ f1
 have heq:walk.getVert index={x:=e3,y:=(walk.getVert index).y}:=LatticePoint.ext e4 rfl
 rw [heq] at eb
 exact eb h3
theorem dY
  {lower B e3:Nat}
  (f2: ∀y,a9 lower B {x:=e3,y:=y}->a1 {x:=e3,y:=y})
  {start finish:LatticePoint} (walk:ab.Walk start finish)
  (g2:start.x<e3) (g1:e3≤finish.x)
  (h0: ∀p,p∈walk.support-> a9 lower B p)
  (h4: ∀p,p∈walk.support-> am p):False:=by
 obtain ⟨index,h5,e4⟩:=et walk g2 g1
 have f1:=walk.getVert_mem_support index
 have ea:=h0 _ f1
 have h3:=f2 (walk.getVert index).y (by
  exact ⟨e4▸ea.1,e4▸ea.2⟩)
 have eb:=h4 _ f1
 have heq:walk.getVert index={x:=e3,y:=(walk.getVert index).y}:=LatticePoint.ext e4 rfl
 rw [heq] at eb
 exact eb h3
theorem cU
  {lower B ea e4:Nat}
  (h0: ∀y,a9 lower B {x:=ea,y:=y}->a1 {x:=ea,y:=y})
  (g2: ∀y,a9 lower B {x:=e4,y:=y}->a1 {x:=e4,y:=y})
  {start finish:LatticePoint} (walk:ab.Walk start finish)
  (g1:ea<start.x) (f2:start.x<e4)
  (h4:ea<e4)
  (eb: ∀p,p∈walk.support-> a9 lower B p)
  (f1: ∀p,p∈walk.support-> am p):
  ∀i,i≤walk.length->ea<(walk.getVert i).x/\(walk.getVert i).x<e4:=by
 intro i hi
 have e3:=walk.getVert_mem_support i
 constructor
 ·by_contra hnot
  have hle:(walk.getVert i).x≤ea:=by omega
  have e3:=walk.getVert_mem_support i
  exact dZ h0
   (walk.takeUntil (walk.getVert i) e3) g1 hle
   (fun p hp=>eb p ((walk.support_takeUntil_subset e3) hp))
   (fun p hp=>f1 p ((walk.support_takeUntil_subset e3) hp))
 ·by_contra hnot
  have h3:e4≤(walk.getVert i).x:=by omega
  have e3:=walk.getVert_mem_support i
  exact dY g2
   (walk.takeUntil (walk.getVert i) e3) f2 h3
   (fun p hp=>eb p ((walk.support_takeUntil_subset e3) hp))
   (fun p hp=>f1 p ((walk.support_takeUntil_subset e3) hp))
theorem e8
  {lower eb e4 e3 ea:Nat}
  (h0: ∀y,a9 lower eb {x:=e4,y:=y}->a1 {x:=e4,y:=y})
  (g2: ∀y,a9 lower eb {x:=e3,y:=y}->a1 {x:=e3,y:=y})
  {start finish:LatticePoint} (walk:ab.Walk start finish)
  (f2:e4<start.x) (f1:start.x<e3)
  (g1:e4<e3)
  (h3: ∀p,p∈walk.support-> a9 lower eb p)
  (h4: ∀p,p∈walk.support-> am p)
  (h7:start.x≤e4+ea)
  (h6:e3≤ start.x+ea):
  ∀i,i≤walk.length->Nat.dist (walk.getVert i).x start.x≤2*ea:=by
 intro i hi
 obtain ⟨hl,hh⟩:=cU
  h0 g2 walk f2 f1 g1 h3 h4 i hi
 rcases le_total (walk.getVert i).x start.x with hle | h5
 ·rw [Nat.dist_eq_sub_of_le hle]
  have:(walk.getVert i).x≥e4+1:=by omega
  omega
 ·rw [Nat.dist_eq_sub_of_le_right h5]
  have:(walk.getVert i).x≤e3-1:=by omega
  omega
theorem jP
  {lower B e4 e3:Nat}
  (g1: ∀y,a9 lower B {x:=e4,y:=y}->a1 {x:=e4,y:=y})
  (f2: ∀y,a9 lower B {x:=e3,y:=y}->a1 {x:=e3,y:=y})
  {start finish:LatticePoint} (walk:ab.Walk start finish)
  (eb:e4<start.x) (ea:start.x<e3)
  (f1:e4<e3)
  (g2: ∀p,p∈walk.support-> a9 lower B p)
  (h0: ∀p,p∈walk.support-> am p)
  (h5:start.x≤e4+B) (h4:e3≤ start.x+B):
  ∀i,i≤walk.length->Nat.dist (walk.getVert i).x start.x≤2*B:=by
 intro i hi
 obtain ⟨h7,h6⟩:=cU
  g1 f2 walk eb ea f1 g2 h0 i hi
 rcases le_total (walk.getVert i).x start.x with hle | h3
 ·rw [Nat.dist_eq_sub_of_le hle]
  have:(walk.getVert i).x≥e4+1:=by omega
  omega
 ·rw [Nat.dist_eq_sub_of_le_right h3]
  have:(walk.getVert i).x≤e3-1:=by omega
  omega
theorem e9
  {lower eb e4 e3 ea:Nat}
  (h5: ∀y,a9 lower eb {x:=e4,y:=y}->a1 {x:=e4,y:=y})
  (h4: ∀y,a9 lower eb {x:=e3,y:=y}->a1 {x:=e3,y:=y})
  {start finish:LatticePoint} (walk:ab.Walk start finish)
  (g1:e4<start.x) (f2:start.x<e3)
  (h0:e4<e3)
  (h6: ∀p,p∈walk.support-> a9 lower eb p)
  (h7: ∀p,p∈walk.support-> am p)
  (h3:start.x≤e4+ea)
  (g2:e3≤ start.x+ea):
  ∀p,p∈walk.support->Nat.dist p.x start.x≤2*ea:=by
 intro p hp
 obtain ⟨k,hk,hn⟩:=List.mem_iff_getElem.mp hp
 have f1:k≤walk.length:=by
  have hl:k<walk.support.length:=hk
  simpa [SimpleGraph.Walk.length_support] using hl
 have hh:walk.getVert k=p:=by
  rw [walk.getVert_eq_support_getElem f1]
  exact hn
 rw [<-hh]
 exact e8 h5 h4 walk g1
  f2 h0 h6 h7 h3 g2 k f1
theorem e6
  {lower B:Nat} {start finish p:LatticePoint}
  (walk:ab.Walk start finish)
  (e3: ∀q,q∈walk.support-> a9 lower B q)
  (hp:p∈walk.support):
  Nat.dist p.y start.y≤B:=by
 have ea:=e3 p hp
 have e4:=e3 start (by simp)
 rcases ea with ⟨g1,g2⟩
 rcases e4 with ⟨f1,f2⟩
 rcases le_total p.y start.y with hle | eb
 ·rw [Nat.dist_eq_sub_of_le hle]
  omega
 ·rw [Nat.dist_eq_sub_of_le_right eb]
  omega
theorem eB
  {lower ea e4 e3 eb:Nat}
  (h5: ∀y,a9 lower ea {x:=e4,y:=y}->a1 {x:=e4,y:=y})
  (h4: ∀y,a9 lower ea {x:=e3,y:=y}->a1 {x:=e3,y:=y})
  {start finish:LatticePoint} (walk:ab.Walk start finish)
  (g1:e4<start.x) (f2:start.x<e3)
  (h0:e4<e3)
  (f1: ∀p,p∈walk.support-> a9 lower ea p)
  (h6: ∀p,p∈walk.support-> am p)
  (h3:start.x≤e4+eb)
  (g2:e3≤ start.x+eb)
  {p:LatticePoint} (hp:p∈walk.support):
  Nat.dist p.x start.x≤2*eb/\Nat.dist p.y start.y≤ea:=by
 constructor
 ·exact e9 h5 h4 walk
   g1 f2 h0 f1 h6 h3 g2 p hp
 ·exact e6 walk f1 hp
end
end a4
end AlgebraicCorridorLocalizedCrossing
section FinitePrefixCertificate
namespace a4
inductive a3 where
 | east
 | west
 | north
 | south
deriving DecidableEq
instance:Fintype a3:=⟨{.east, .west, .north, .south},fun d=>by cases d<;>simp⟩
def a2 (p:LatticePoint):a3->LatticePoint
 | .east=>⟨p.x+1,p.y⟩
 | .west=>⟨p.x-1,p.y⟩
 | .north=>⟨p.x,p.y+1⟩
 | .south=>⟨p.x,p.y-1⟩
theorem dg (p:LatticePoint) (direction:a3)
  (hp:a1 p):a8 p (a2 p direction):=by
 rcases hp with ⟨hx,hy, _⟩
 cases direction<;>simp [a2,a8]<;>omega
def ak (start:LatticePoint) {n:Nat}
  (code:Fin n->a3):Nat->LatticePoint
 | 0=>start
 | t+1=>
   if h:t<n then
    a2 (ak start code t) (code ⟨t,h⟩)
   else
    ak start code t
theorem bn (start:LatticePoint) {n:Nat}
  (code:Fin n->a3) {t:Nat} (ht:t<n):
  ak start code (t+1)=a2 (ak start code t) (code ⟨t,ht⟩):=by
 simp [ak,ht]
def bX {i j:Nat} (hij:i<=j)
  (code:Fin j->a3):Fin i->a3:=
 fun t=>code ⟨t.val,lt_of_lt_of_le t.isLt hij⟩
theorem bT (start:LatticePoint) {i j:Nat}
  (hij:i<=j) (code:Fin j->a3) (t:Nat)
  (ht:t<=i):
  ak start (bX hij code) t=ak start code t:=by
 induction t with
 | zero=>rfl
 | succ t ih=>
   have e3:t< i:=by omega
   have e4:t<j:=lt_of_lt_of_le e3 hij
   rw [bn _ _ e3,bn _ _ e4,ih (by omega)]
   rfl
theorem f8 (start:LatticePoint) {n:Nat}
  (code:Fin n->a3) (t:Nat):
  (ak start code t).x<=start.x+t:=by
 induction t with
 | zero=>simp [ak]
 | succ t ih=>
   by_cases ht:t<n
   ·rw [bn start code ht]
    cases code ⟨t,ht⟩<;>simp [a2]<;>omega
   ·simp [ak,ht]
    omega
theorem f9 (start:LatticePoint) {n:Nat}
  (code:Fin n->a3) (t:Nat):
  (ak start code t).y<=start.y+t:=by
 induction t with
 | zero=>simp [ak]
 | succ t ih=>
   by_cases ht:t<n
   ·rw [bn start code ht]
    cases code ⟨t,ht⟩<;>simp [a2]<;>omega
   ·simp [ak,ht]
    omega
def bG (start:LatticePoint) {n:Nat}
  (code:Fin n->a3):Prop:=(forall t,t<=n->a1 (ak start code t))/\
 (forall s t,s<=n->t<=n->s≠t->ak start code s≠ak start code t)
theorem d4 (start:LatticePoint) {i j:Nat}
  (hij:i<=j) (code:Fin j->a3)
  (e3:bG start code):
  bG start (bX hij code):=by
 constructor
 ·intro t ht
  rw [bT start hij code t ht]
  exact e3.1 t (le_trans ht hij)
 ·intro s t hs ht e4 heq
  apply e3.2 s t (le_trans hs hij) (le_trans ht hij) e4
  rw [<-bT start hij code s hs,<-bT start hij code t ht]
  exact heq
def bF (start:LatticePoint) (n:Nat):={code:Fin n->a3//bG start code}
def bB (start:LatticePoint) {i j:Nat}
  (hij:i<=j) (e3:bF start j):bF start i:=
 ⟨bX hij e3.val,d4 start hij e3.val e3.property⟩
theorem eQ (start:LatticePoint) {i:Nat}
  (e3:bF start i):
  bB start (Nat.le_refl i) e3=e3:=by
 apply Subtype.ext
 funext t
 rfl
theorem eK (start:LatticePoint)
  {i j k:Nat} (hij:i<=j) (e3:j<=k)
  (e4:bF start k):
  bB start hij
    (bB start e3 e4)=
   bB start (hij.trans e3) e4:=by
 apply Subtype.ext
 funext t
 rfl
theorem dV
  (start:LatticePoint)
  (e4:forall n,exists code:Fin n->a3,bG start code):
  Erdos1212FullClose:=by
 classical
 let Prefix:Nat->Type:=bF start
 letI f1:forall n,Nonempty (Prefix n):=fun n=>
  ⟨⟨(e4 n).choose,(e4 n).choose_spec⟩⟩
 letI f2:forall n,Finite (Prefix n):=fun n=>
  Finite.of_injective Subtype.val Subtype.val_injective
 apply e0
  (Prefix:=Prefix)
  (project:=fun hij e3=>bB start hij e3)
  (point:=fun _ e3 t=>ak start e3.val t)
 ·intro i e3
  exact eQ start e3
 ·intro i j k hij ea e3
  exact eK start hij ea e3
 ·intro i e3
  exact Set.toFinite _
 ·intro i j hij e3 t ht
  exact bT start hij e3.val t ht
 ·intro n e3 t ht
  exact e3.property.1 t ht
 ·intro n e3 t ht
  rw [bn start e3.val ht]
  exact dg (ak start e3.val t) (e3.val ⟨t,ht⟩)
   (e3.property.1 t (Nat.le_of_lt ht))
 ·intro n e3 s t hs ht eb
  exact e3.property.2 s t hs ht eb
theorem dW
  (start:LatticePoint)
  (e4:forall bound,exists n,exists code:Fin n->a3,bG start code/\(bound<=(ak start code n).x\/bound<=(ak start code n).y)):
  Erdos1212FullClose:=by
 apply dV start
 intro depth
 obtain ⟨n,code,f1,f2⟩:=e4 (max start.x start.y+depth)
 have e3:depth<=n:=by
  rcases f2 with hx | hy
  ·have eb:=f8 start code n
   have ea:start.x<=max start.x start.y:=le_max_left _ _
   omega
  ·have eb:=f9 start code n
   have ea:start.y<=max start.x start.y:=le_max_right _ _
   omega
 exact ⟨bX e3 code,d4 start e3 code f1⟩
end a4
end FinitePrefixCertificate
section FiniteReachability
namespace a4
theorem fb {p q:LatticePoint}:a8 p q->a8 q p:=by
 intro h
 rcases h with h | h | h | h
 ·exact Or.inr (Or.inl ⟨h.1,h.2.symm⟩)
 ·exact Or.inl ⟨h.1,h.2.symm⟩
 ·exact Or.inr (Or.inr (Or.inr ⟨h.1,h.2.symm⟩))
 ·exact Or.inr (Or.inr (Or.inl ⟨h.1,h.2.symm⟩))
theorem f7 (p:LatticePoint): ¬a8 p p:=by
 intro h
 rcases h with h | h | h | h<;>omega
abbrev ac:SimpleGraph LatticePoint where
 Adj:=a8
 symm:=⟨fun _ _ h=>fb h⟩
 loopless:={ irrefl:=fun p=>f7 p}
@[simp] theorem ll {p q:LatticePoint}:ac.Adj p q↔a8 p q:=Iff.rfl
theorem cu {p q:LatticePoint}
  (h:a8 p q):exists direction,a2 p direction=q:=by
 rcases h with h | h | h | h
 ·refine ⟨.east, ?_⟩
  exact LatticePoint.ext (by simpa [a2] using h.1.symm)
   (by simpa [a2] using h.2.symm)
 ·refine ⟨.west, ?_⟩
  apply LatticePoint.ext
  ·simp [a2]
   omega
  ·simpa [a2] using h.2.symm
 ·refine ⟨.north, ?_⟩
  exact LatticePoint.ext (by simpa [a2] using h.2.symm)
   (by simpa [a2] using h.1.symm)
 ·refine ⟨.south, ?_⟩
  apply LatticePoint.ext
  ·simpa [a2] using h.2.symm
  ·simp [a2]
   omega
noncomputable def d2 {p q:LatticePoint}
  (h:a8 p q):a3:=(cu h).choose
theorem eO {p q:LatticePoint}
  (h:a8 p q):a2 p (d2 h)=q:=(cu h).choose_spec
noncomputable def cp {start finish:LatticePoint}
  (walk:ac.Walk start finish):Fin walk.length->a3:=
 fun t=>d2 (walk.adj_getVert_succ t.isLt)
theorem bU {start finish:LatticePoint}
  (walk:ac.Walk start finish) (t:Nat)
  (ht:t<=walk.length):
  ak start (cp walk) t=walk.getVert t:=by
 induction t with
 | zero=>simp [ak]
 | succ t ih=>
   have e3:t<walk.length:=by omega
   rw [bn start (cp walk) e3,ih (by omega)]
   exact eO (walk.adj_getVert_succ e3)
def aI (start:LatticePoint):Prop:=forall bound,exists finish:LatticePoint,(bound<=finish.x\/bound<=finish.y)/\
  exists walk:ac.Walk start finish,forall p,p∈walk.support->a1 p
theorem fo
  (start:LatticePoint) (eb:aI start):
  Erdos1212FullClose:=by
 apply dW start
 intro bound
 obtain ⟨finish,f1,walk,ea⟩:=eb bound
 let path:ac.Walk start finish:=walk.toPath
 have e4:path.IsPath:=by
  exact walk.toPath.property
 have e3:path.support⊆walk.support:=by
  exact walk.support_toPath_subset
 let code:Fin path.length->a3:=cp path
 refine ⟨path.length,code, ?_, ?_⟩
 ·constructor
  ·intro t ht
   rw [show ak start code t=path.getVert t by
    exact bU path t ht]
   exact ea _ (e3 (path.getVert_mem_support t))
  ·intro s t hs ht f2 heq
   apply f2
   apply e4.getVert_injOn hs ht
   rw [<-bU path s hs,<-bU path t ht]
   exact heq
 ·simpa [code,path,bU path path.length (Nat.le_refl _)]
   using f1
end a4
end FiniteReachability
section AlgebraicCorridorRectangleReachability
namespace a4
noncomputable section
structure I where
 left:ℕ
 right:ℕ
 bottom:ℕ
 top:ℕ
 horizontal:left≤right
 vertical:bottom≤top
def I.a6 (R:I) (p:LatticePoint):Prop:=R.left≤p.x/\p.x≤R.right/\R.bottom≤p.y/\p.y≤R.top
def I.aX (R:I) (p:LatticePoint):Prop:= ∃a:LatticePoint,a.x=R.left/\ ∃w:ac.Walk a p, ∀v∈w.support,R.a6 v/\a1 v
theorem I.bM {R:I} {p:LatticePoint}
  (hp:R.aX p):R.a6 p/\a1 p:=by
 obtain ⟨a,ha,w,hw⟩:=hp
 exact hw p (by simpa using w.getVert_mem_support w.length)
theorem I.eZ {R:I} {p:LatticePoint}
  (hp:R.a6 p) (hs:a1 p) (hl:p.x=R.left):
  R.aX p:=by
 refine ⟨p,hl, .nil, ?_⟩
 intro v hv
 have heq:v=p:=by simpa using hv
 subst v
 exact ⟨hp,hs⟩
theorem I.dI {R:I} {p q:LatticePoint}
  (hp:R.aX p) (hpq:a8 p q)
  (hq:R.a6 q) (hs:a1 q):R.aX q:=by
 obtain ⟨a,ha,w,hw⟩:=hp
 refine ⟨a,ha,w.concat hpq, ?_⟩
 intro v hv
 rw [SimpleGraph.Walk.support_concat,List.mem_append] at hv
 rcases hv with hv | hv
 ·exact hw v hv
 ·have heq:v=q:=by simpa using hv
  subst v
  exact ⟨hq,hs⟩
theorem I.lG {R:I} {p q:LatticePoint}
  (hp:R.aX p) (hpq:a8 p q)
  (hq:R.a6 q) (hnot: ¬R.aX q):am q:=by
 intro hs
 exact hnot (R.dI hp hpq hq hs)
def I.aO (R:I):Prop:= ∃a b:LatticePoint,a.x=R.left/\b.x=R.right/\ ∃w:ac.Walk a b, ∀v∈w.support,R.a6 v/\a1 v
theorem I.fZ (R:I):R.aO↔ ∃b:LatticePoint,b.x=R.right/\R.aX b:=by
 constructor
 ·rintro ⟨a,b,ha,hb,w,hw⟩
  exact ⟨b,hb,a,ha,w,hw⟩
 ·rintro ⟨b,hb,a,ha,w,hw⟩
  exact ⟨a,b,ha,hb,w,hw⟩
theorem I.f3 (R:I):{p:LatticePoint | R.aX p}.Finite:=by
 have e3:{p:LatticePoint | R.a6 p}.Finite:=by
  let f:LatticePoint->ℕ×ℕ:=fun p=>(p.x,p.y)
  have hinj:Function.Injective f:=by
   intro p q h
   exact LatticePoint.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  apply Set.Finite.of_finite_image (f:=f) ?_ hinj.injOn
  apply (Set.toFinite (Set.Icc R.left R.right×ˢ Set.Icc R.bottom R.top)).subset
  rintro v ⟨p,hp,rfl⟩
  exact ⟨⟨hp.1,hp.2.1⟩,⟨hp.2.2.1,hp.2.2.2⟩⟩
 exact e3.subset (fun p hp=>(R.bM hp).1)
end
end a4
end AlgebraicCorridorRectangleReachability
section TransposeDefs
namespace a4
noncomputable section
theorem cm {V W:Type*} {G:SimpleGraph V} {H:SimpleGraph W}
  (f:G→g H) {a b:V} (w:G.Walk a b) {p:W} (hp:p∈(w.map f).support):
  ∃q∈w.support,f q=p:=by
 rw [SimpleGraph.Walk.support_map,List.mem_map] at hp
 exact hp
def ag (p:LatticePoint):LatticePoint:=⟨p.y,p.x⟩
@[simp] theorem eX (p:LatticePoint):ag (ag p)=p:=by cases p;rfl
theorem dF (p:LatticePoint):a1 (ag p)↔a1 p:=by
 simp only [a1,bu,ag,Nat.gcd_comm]
 tauto
theorem eS (p q:LatticePoint):a8 (ag p) (ag q)↔a8 p q:=by
 simp only [a8,ag]
 tauto
theorem ez (p q:LatticePoint):aq (ag p) (ag q)↔aq p q:=by
 simp [aq,ag,LatticePoint.ext_iff]
 tauto
def I.transpose (R:I):I:=⟨R.bottom,R.top,R.left,R.right,R.vertical,R.horizontal⟩
@[simp] theorem I.df (R:I) (p:LatticePoint):R.transpose.a6 (ag p)↔R.a6 p:=by
 simp only [I.a6,I.transpose,ag]
 tauto
def bq:ac→g ac where
 toFun:=ag
 map_rel':=fun {p q} h=>(eS p q).mpr h
def cZ:ab→g ab where
 toFun:=ag
 map_rel':=fun {p q} h=>(ez p q).mpr h
@[simp] theorem cv (p:LatticePoint):bq p=ag p:=rfl
@[simp] theorem fF (p:LatticePoint):cZ p=ag p:=rfl
def I.bm (R:I):Prop:= ∃a b:LatticePoint,a.y=R.bottom/\b.y=R.top/\ ∃w:ac.Walk a b, ∀v∈w.support,R.a6 v/\a1 v
theorem I.eg (R:I)
  (h:R.transpose.aO):R.bm:=by
 obtain ⟨a,b,ha,hb,w,hw⟩:=h
 refine ⟨ag a,ag b,ha,hb,w.map bq, ?_⟩
 intro v hv
 obtain ⟨p,hp,e3⟩:=cm bq w hv
 rw [cv] at e3
 subst e3
 have hs:=hw p hp
 constructor
 ·have h:=(R.df (ag p)).mp
   (by simpa using hs.1)
  exact h
 ·exact (dF p).mpr hs.2
end
end a4
end TransposeDefs
section AlgebraicCorridorScaleGluing
namespace a4
noncomputable section
structure ap (start finish:LatticePoint) where
 walk:ac.Walk start finish
 safe: ∀p,p∈walk.support->a1 p
def cH
  (e3:ℕ->LatticePoint)
  (segment: ∀n,ap (e3 n) (e3 (n+1))): ∀n,ac.Walk (e3 0) (e3 n)
 | 0=>SimpleGraph.Walk.nil
 | n+1=>(cH e3 segment n).append (segment n).walk
theorem kK
  (e3:ℕ->LatticePoint)
  (segment: ∀n,ap (e3 n) (e3 (n+1)))
  (e4:a1 (e3 0)):
  ∀n p,p∈(cH e3 segment n).support->a1 p:=by
 intro n
 induction n with
 | zero=>
   intro p hp
   have ea:p=e3 0:=by
    simpa [cH] using hp
   rw [ea]
   exact e4
 | succ n ih=>
   intro p hp
   rw [show cH e3 segment (n+1)=
    (cH e3 segment n).append (segment n).walk by
    rfl,SimpleGraph.Walk.mem_support_append_iff] at hp
   rcases hp with hp | hp
   ·exact ih p hp
   ·exact (segment n).safe p hp
theorem gT
  (root:LatticePoint)
  (e3:ℕ->LatticePoint)
  (hzero:e3 0=root)
  (segment: ∀n,ap (e3 n) (e3 (n+1)))
  (e4:a1 root)
  (ea: ∀bound:ℕ, ∃n,bound≤(e3 n).x\/bound≤(e3 n).y):
  Erdos1212FullClose:=by
 subst root
 apply fo (e3 0)
 intro bound
 obtain ⟨n,hn⟩:=ea bound
 exact ⟨e3 n,hn,cH e3 segment n,kK e3 segment e4 n⟩
end
end a4
end AlgebraicCorridorScaleGluing
section AlgebraicCorridorMonomials
namespace a4
noncomputable section
open scoped BigOperators
def aN (d:ℕ):Finset (Fin 2→₀ ℕ):=(Finset.range (d+1)).biUnion fun n=>(Finset.univ:Finset (Fin 2)).finsuppAntidiag n
theorem cz {d:ℕ} {e:Fin 2→₀ ℕ}:e∈aN d↔e.sum (fun _ n=>n)≤d:=by
 simp only [aN,Finset.mem_biUnion,Finset.mem_range,Finset.mem_finsuppAntidiag',Finset.subset_univ,and_true]
 constructor
 ·rintro ⟨n,hn,he⟩
  omega
 ·intro he
  exact ⟨e.sum (fun _ n=>n),by omega,rfl⟩
theorem cw (d:ℕ):(aN d).card=(d+2).choose 2:=by
 have e3:(Finset.range (d+1):Set ℕ).PairwiseDisjoint
   (fun n=>(Finset.univ:Finset (Fin 2)).finsuppAntidiag n):=by
  intro a _ b _ hab
  apply Finset.disjoint_left.mpr
  intro e e4 ea
  exact hab ((Finset.mem_finsuppAntidiag.mp e4).1.symm.trans
   (Finset.mem_finsuppAntidiag.mp ea).1)
 calc
  (aN d).card= ∑n∈Finset.range (d+1),((Finset.univ:Finset (Fin 2)).finsuppAntidiag n).card:=Finset.card_biUnion e3
  _= ∑n∈Finset.range (d+1),(2:ℕ).multichoose n:=by
   apply Finset.sum_congr rfl
   intro n _
   simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_finsuppAntidiag_nat_eq_multichoose (s:=(Finset.univ:Finset (Fin 2))) n
  _=(d+2).choose 2:=Nat.sum_range_multichoose d 2
def an (d:ℕ):ℕ:=(d+2).choose 2-1
theorem bQ (d:ℕ):an d+1=(d+2).choose 2:=by
 have e3:0<(d+2).choose 2:=Nat.choose_pos (by omega)
 unfold an
 omega
theorem cy {d:ℕ} {R:ℝ}
  (x:Fin 2->ℤ) (e:Fin 2→₀ ℕ)
  (hR:1≤R) (hx: ∀i, |(x i:ℝ)| ≤R)
  (he:e.sum (fun _ n=>n)≤d):
  |(MvPolynomial.eval x (MvPolynomial.monomial e (1:ℤ)):ℝ)| ≤R^d:=by
 rw [MvPolynomial.eval_monomial,one_mul]
 simp only [Finsupp.prod,Int.cast_prod,Int.cast_pow,Finset.abs_prod,abs_pow]
 calc
  (∏i∈e.support, |(x i:ℝ)| ^e i)≤ ∏i∈e.support,R^e i:=by
   apply Finset.prod_le_prod
   ·intro i _
    exact pow_nonneg (abs_nonneg _) _
   ·intro i _
    exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
  _=R^e.sum (fun _ n=>n):=by
   rw [Finset.prod_pow_eq_pow_sum]
   rfl
  _≤R^d:=pow_le_pow_right₀ hR he
end
end a4
end AlgebraicCorridorMonomials
section AlgebraicCorridorSparsePolynomial
namespace a4
noncomputable section
open scoped BigOperators
def aa (H:MvPolynomial (Fin 2) ℤ):ℕ:=H.support.sup fun e=>(MvPolynomial.coeff e H).natAbs
theorem cP
  (H:MvPolynomial (Fin 2) ℤ) {B:ℝ} (hB:0≤B)
  (e3: ∀e, |((MvPolynomial.coeff e H:ℤ):ℝ)| ≤B):
  (aa H:ℝ)≤B:=by
 have e4 (s:Finset (Fin 2→₀ ℕ)):
   ((s.sup (fun e=>(MvPolynomial.coeff e H).natAbs):ℕ):ℝ)≤B:=by
  induction s using Finset.induction_on with
  | empty=>simpa using hB
  | @insert a s ha ih=>
   rw [Finset.sup_insert,Nat.cast_max]
   apply max_le
   ·simpa only [Nat.cast_natAbs,Int.cast_abs] using e3 a
   ·exact ih
 exact e4 H.support
def aC {ι:Type*} [Fintype ι]
  (monomial:ι->(Fin 2→₀ ℕ)) (weight:ι->ℤ):MvPolynomial (Fin 2) ℤ:= ∑i,MvPolynomial.monomial (monomial i) (weight i)
theorem c0 {ι:Type*} [Fintype ι]
  (monomial:ι->(Fin 2→₀ ℕ)) (weight:ι->ℤ)
  (hinj:Function.Injective monomial) (i:ι):
  MvPolynomial.coeff (monomial i) (aC monomial weight)=weight i:=by
 classical
 simp [aC,MvPolynomial.coeff_sum,hinj.eq_iff]
theorem cT {ι:Type*} [Fintype ι]
  (monomial:ι->(Fin 2→₀ ℕ)) (weight:ι->ℤ) (e:Fin 2→₀ ℕ)
  (e3:e∉Set.range monomial):
  MvPolynomial.coeff e (aC monomial weight)=0:=by
 classical
 simp only [aC,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
 apply Finset.sum_eq_zero
 intro i _
 exact if_neg (fun heq=>e3 ⟨i,heq⟩)
theorem dv {ι:Type*} [Fintype ι]
  (monomial:ι->(Fin 2→₀ ℕ)) (weight:ι->ℤ)
  (hinj:Function.Injective monomial) (e3:weight≠0):
  aC monomial weight≠0:=by
 intro hzero
 apply e3
 funext i
 have hi:=(c0 monomial weight hinj i).symm
 rw [hzero,MvPolynomial.coeff_zero] at hi
 exact hi
theorem dq {ι:Type*} [Fintype ι]
  (monomial:ι->(Fin 2→₀ ℕ)) (weight:ι->ℤ) {d:ℕ}
  (e3: ∀i,(monomial i).sum (fun _ n=>n)≤d):
  (aC monomial weight).totalDegree≤d:=by
 apply MvPolynomial.totalDegree_finsetSum_le
 intro i _
 exact (MvPolynomial.totalDegree_monomial_le (monomial i) (weight i)).trans (e3 i)
theorem dr {ι:Type*} [Fintype ι]
  (monomial:ι->(Fin 2→₀ ℕ)) (weight:ι->ℤ)
  (hinj:Function.Injective monomial) {B:ℝ} (hB:0≤B)
  (e3: ∀i, |(weight i:ℝ)| ≤B) (e:Fin 2→₀ ℕ):
  |((MvPolynomial.coeff e (aC monomial weight):ℤ):ℝ)| ≤B:=by
 by_cases he:e∈Set.range monomial
 ·obtain ⟨i,rfl⟩:=he
  rw [c0 monomial weight hinj]
  exact e3 i
 ·rw [cT monomial weight e he]
  simpa using hB
theorem dy {ι:Type*} [Fintype ι]
  (monomial:ι->(Fin 2→₀ ℕ)) (weight:ι->ℤ) (x:Fin 2->ℤ):
  MvPolynomial.eval x (aC monomial weight)= ∑i,weight i*MvPolynomial.eval x (MvPolynomial.monomial (monomial i) 1):=by
 simp only [aC,map_sum,MvPolynomial.eval_monomial,one_mul]
end
end a4
end AlgebraicCorridorSparsePolynomial
section AlgebraicCorridorScales
namespace a4.U
noncomputable section
open Filter
def O (N:ℝ):ℝ:=Real.log N
def L (N:ℝ):ℝ:=Real.log (O N)
def u (N:ℝ):ℝ:=1000*L N
def z (N:ℝ):ℝ:=N^(1/u N)
def degree (N:ℝ):ℕ:=Nat.ceil (4*u N)
def Y (N:ℝ):ℕ:=an (degree N)
def ar (N:ℝ):ℕ:=Nat.ceil (10000*O N^2)
def aS (N:ℝ):ℕ:=Nat.ceil (Real.exp (L N^2))
def radius (N:ℝ):ℕ:=2*aS N+ar N
def height (N:ℝ):ℕ:=Nat.ceil (Real.exp (L N^6))
def a7 (N:ℝ):ℝ:=Real.exp (-O N/(20000*L N))
def bN (N:ℝ):ℝ:=((Y N).factorial:ℝ)*(radius N:ℝ)^(degree N*Y N)
def bY (N:ℝ):ℝ:=((Y N:ℝ)+1)*bN N*(4*N)^degree N
theorem b2:Tendsto O atTop atTop:=Real.tendsto_log_atTop
theorem bt:Tendsto L atTop atTop:=Real.tendsto_log_atTop.comp b2
theorem ao: ∀ᶠ N:ℝ in atTop,1<N/\1≤O N/\1≤L N:=by
 filter_upwards [eventually_gt_atTop (1:ℝ),b2.eventually_ge_atTop 1,bt.eventually_ge_atTop 1] with N hN e3 hL
 exact ⟨hN,e3,hL⟩
theorem bZ {N:ℝ} (hN:0<N):Real.exp (O N)=N:=Real.exp_log hN
theorem bP {N:ℝ} (e3:0<O N):Real.exp (L N)=O N:=Real.exp_log e3
theorem cq {N:ℝ} (hN:0<N) (_hu:0<u N):0<z N:=Real.rpow_pos_of_pos hN _
theorem cL {N:ℝ} (hN:0<N) (_hu:0<u N):Real.log (z N)=O N/u N:=by
 rw [z,Real.log_rpow hN]
 simp only [O,div_eq_mul_inv,one_mul,mul_comm]
theorem dl (N:ℝ):4*u N≤(degree N:ℝ):=Nat.le_ceil _
theorem dm {N:ℝ} (hu:0≤u N):(degree N:ℝ)≤4*u N+1:=(Nat.ceil_lt_add_one (mul_nonneg (by norm_num:(0:ℝ)≤4) hu)).le
theorem ba {N:ℝ} (hL:1≤L N):1≤degree N/\(degree N:ℝ)≤5000*L N:=by
 have hu:0<u N:=by unfold u;linarith
 have e4:1≤degree N:=Nat.one_le_ceil_iff.mpr (mul_pos (by norm_num) hu)
 have e3:=dm hu.le
 unfold u at e3
 exact ⟨e4,by linarith⟩
theorem ca (N:ℝ):2*(Y N:ℝ)=(degree N:ℝ)^2+3*(degree N:ℝ):=by
 have hc:=congrArg (fun n:ℕ=>(n:ℝ)) (bQ (degree N))
 simp only [Nat.cast_add,Nat.cast_one,Nat.cast_choose_two,Nat.cast_ofNat] at hc
 unfold Y
 nlinarith
theorem cb {N:ℝ} (hL:1≤L N):1≤Y N/\(Y N:ℝ)≤20000000*L N^2:=by
 obtain ⟨hd,e3⟩:=ba hL
 have eb:(1:ℝ)≤degree N:=by exact_mod_cast hd
 have ea:=ca N
 have f2:=pow_le_pow_left₀ (Nat.cast_nonneg (degree N)) e3 2
 have f1:L N≤L N^2:=by nlinarith
 have e4:(1:ℝ)≤Y N:=by nlinarith [sq_nonneg ((degree N:ℝ)-1)]
 refine ⟨by exact_mod_cast e4, ?_⟩
 nlinarith
theorem eU {N:ℝ} (hu:0<u N):2*(degree N:ℝ)≤(Y N:ℝ)/u N:=by
 apply (le_div_iff₀ hu).mpr
 have eb:=ca N
 have e3:=dl N
 have e4:(0:ℝ)≤degree N:=Nat.cast_nonneg _
 have ea:=mul_nonneg e4 (sub_nonneg.mpr e3)
 nlinarith
theorem c3 (C:ℝ) (k:ℕ): ∀ᶠ N:ℝ in atTop,C*L N^k<O N:=by
 have ht:=(Real.tendsto_exp_div_pow_atTop k).comp bt
 filter_upwards [ht.eventually_gt_atTop C,ao] with N h e3
 change C<Real.exp (L N)/L N^k at h
 rw [bP (zero_lt_one.trans_le e3.2.1)] at h
 exact (lt_div_iff₀ (pow_pos (zero_lt_one.trans_le e3.2.2) k)).mp h
theorem eJ (C:ℝ) (k:ℕ): ∀ᶠ N:ℝ in atTop,C*O N^k<N:=by
 have ht:=(Real.tendsto_exp_div_pow_atTop k).comp b2
 filter_upwards [ht.eventually_gt_atTop C,ao] with N h e3
 change C<Real.exp (O N)/O N^k at h
 rw [bZ (zero_lt_one.trans e3.1)] at h
 exact (lt_div_iff₀ (pow_pos (zero_lt_one.trans_le e3.2.1) k)).mp h
end
end a4.U
end AlgebraicCorridorScales
section AlgebraicCorridorTarget
namespace a4
open Filter MeasureTheory
def aA:Set ℝ:=Set.Ioo (4/3:ℝ) (5/3:ℝ)
def d5 (α:ℝ):Prop:= ∃P:ℕ->LatticePoint,Function.Injective P/\(∀n,a1 (P n))/\(∀n,a8 (P n) (P (n+1)))/\Tendsto (fun n=>(P n).x/((P n).y:ℝ)) atTop (nhds α)
def fM:Prop:= ∀ᵐ α:ℝ ∂(volume.restrict aA),d5 α
theorem fp:0<volume aA:=by
 norm_num [aA,Real.volume_Ioo]
end a4
end AlgebraicCorridorTarget
section DirectionDefs
namespace a4.U
noncomputable section
def aj (j:ℕ):ℝ:=(2:ℝ)^j
def aB (N α:ℝ) (p:LatticePoint):Prop:=N/2≤(p.x:ℝ)/\(p.x:ℝ)≤4*N/\N/2≤(p.y:ℝ)/\(p.y:ℝ)≤4*N/\
 |(p.x:ℝ)/(p.y:ℝ)-α| ≤a7 N
def bL (N α:ℝ):Prop:= ∀p:LatticePoint,aB N α p-> ∀F:MvPolynomial (Fin 2) ℤ,F≠0->F.totalDegree≤degree N->aa F≤height N->MvPolynomial.eval ![(p.x:ℤ),(p.y:ℤ)] F≠0
end
end a4.U
end DirectionDefs
section AlgebraicCorridorBridgeWalk
namespace a4
noncomputable section
theorem fR
  {G:SimpleGraph LatticePoint} {a b p q:LatticePoint}
  (w:G.Walk a b) (hp:p∈w.support) (hq:q∈w.support):
  ∃v:G.Walk p q,v.support⊆w.support:=by
 classical
 let u:=w.takeUntil p hp
 let v:=w.takeUntil q hq
 refine ⟨u.reverse.append v, ?_⟩
 intro z hz
 rw [SimpleGraph.Walk.mem_support_append_iff] at hz
 rcases hz with hz | hz
 ·have e3:z∈u.support:=by simpa using hz
  exact (w.isSubwalk_takeUntil hp).support_subset e3
 ·exact (w.isSubwalk_takeUntil hq).support_subset hz
theorem ko
  {a b c d e f p q:LatticePoint}
  (left:ac.Walk a b) (e3:ac.Walk c d)
  (right:ac.Walk e f)
  (e4:p∈left.support) (ea:p∈e3.support)
  (eb:q∈e3.support) (f2:q∈right.support):
  ∃joined:ac.Walk a f, ∀z∈joined.support,z∈left.support\/z∈e3.support\/z∈right.support:=by
 classical
 obtain ⟨middle,f1⟩:=fR e3 ea eb
 obtain ⟨last,hlast⟩:=fR right f2 right.end_mem_support
 let first:=left.takeUntil p e4
 refine ⟨(first.append middle).append last, ?_⟩
 intro z hz
 rw [SimpleGraph.Walk.mem_support_append_iff] at hz
 rcases hz with hz | hz
 ·rw [SimpleGraph.Walk.mem_support_append_iff] at hz
  rcases hz with hz | hz
  ·exact Or.inl ((left.isSubwalk_takeUntil e4).support_subset hz)
  ·exact Or.inr (Or.inl (f1 hz))
 ·exact Or.inr (Or.inr (hlast hz))
theorem ex
  {a b c d e f p q:LatticePoint}
  (left:ap a b) (e3:ap c d)
  (right:ap e f)
  (f1:p∈left.walk.support) (e4:p∈e3.walk.support)
  (ea:q∈e3.walk.support) (eb:q∈right.walk.support):
  ∃joined:ap a f, ∀z∈joined.walk.support,z∈left.walk.support\/z∈e3.walk.support\/z∈right.walk.support:=by
 obtain ⟨w,hw⟩:=ko left.walk e3.walk right.walk
  f1 e4 ea eb
 have f2: ∀z∈w.support,a1 z:=by
  intro z hz
  rcases hw z hz with hz | hz | hz
  ·exact left.safe z hz
  ·exact e3.safe z hz
  ·exact right.safe z hz
 exact ⟨⟨w,f2⟩,hw⟩
theorem mw
  {a b c d e f p q:LatticePoint} (P:LatticePoint->Prop)
  (left:ap a b) (e3:ap c d)
  (right:ap e f)
  (f2:p∈left.walk.support) (e4:p∈e3.walk.support)
  (ea:q∈e3.walk.support) (f1:q∈right.walk.support)
  (g2: ∀z∈left.walk.support,P z)
  (eb: ∀z∈e3.walk.support,P z)
  (g1: ∀z∈right.walk.support,P z):
  ∃joined:ap a f, ∀z∈joined.walk.support,P z:=by
 obtain ⟨joined,hj⟩:=ex left e3 right
  f2 e4 ea f1
 refine ⟨joined, ?_⟩
 intro z hz
 rcases hj z hz with hz | hz | hz
 ·exact g2 z hz
 ·exact eb z hz
 ·exact g1 z hz
end
end a4
end AlgebraicCorridorBridgeWalk
section AlgebraicCorridorCrossingFlux
namespace a4
def cI (p a b:LatticePoint):ℤ:=((if p.y<a.y then 1 else 0)-(if p.y<b.y then 1 else 0))*(if p.x<a.x then 1 else 0)
def cF (p q a:LatticePoint):ℤ:=((if p.y<a.y then 1 else 0)-(if q.y<a.y then 1 else 0))*(if p.x<a.x then 1 else 0)
theorem kQ
  {p q a b:LatticePoint} (hpq:a8 p q) (hab:a8 a b)
  (e3:p≠a) (e4:p≠b) (ea:q≠a) (eb:q≠b):
  cI p a b-cI q a b=cF p q a-cF p q b:=by
 have f1:p.x≠a.x\/p.y≠a.y:=by
  by_contra h
  push Not at h
  exact e3 (LatticePoint.ext h.1 h.2)
 have f2:p.x≠b.x\/p.y≠b.y:=by
  by_contra h
  push Not at h
  exact e4 (LatticePoint.ext h.1 h.2)
 have g1:q.x≠a.x\/q.y≠a.y:=by
  by_contra h
  push Not at h
  exact ea (LatticePoint.ext h.1 h.2)
 have g2:q.x≠b.x\/q.y≠b.y:=by
  by_contra h
  push Not at h
  exact eb (LatticePoint.ext h.1 h.2)
 rcases hpq with hpq | hpq | hpq | hpq<;>
  rcases hab with hab | hab | hab | hab<;>
  unfold cI cF<;>
  simp only [hpq.1,hpq.2,hab.1,hab.2,sub_self,zero_mul,sub_zero]<;>split_ifs<;>omega
def bO (p:LatticePoint) {a b:LatticePoint}:ac.Walk a b->ℤ
 | .nil=>0
 | @SimpleGraph.Walk.cons _ _ a c b h w=>
   cI p a c+bO p w
theorem kR {p q a b:LatticePoint}
  (hpq:a8 p q) (w:ac.Walk a b)
  (hp:p∉w.support) (hq:q∉w.support):
  bO p w-bO q w=cF p q a-cF p q b:=by
 induction w with
 | nil=>simp [bO]
 | @cons a c b h w ih=>
  have ea:p≠a:=by intro heq;subst p;exact hp (by simp)
  have f1:q≠a:=by intro heq;subst q;exact hq (by simp)
  have e3:p∉w.support:=fun hh=>hp (by simp [hh])
  have e4:q∉w.support:=fun hh=>hq (by simp [hh])
  have eb:p≠c:=by
   intro heq
   subst p
   exact e3 w.start_mem_support
  have f2:q≠c:=by
   intro heq
   subst q
   exact e4 w.start_mem_support
  have g1:=kQ hpq h ea eb f1 f2
  have g2:=ih e3 e4
  simp only [bO]
  omega
end a4
end AlgebraicCorridorCrossingFlux
section AlgebraicCorridorPathSeparation
namespace a4
def ck {a b:LatticePoint} (w:ac.Walk a b)
  (p:LatticePoint):ℤ:=bO p w+(if p.y<b.y then 1 else 0)
theorem k7 {a b p q:LatticePoint}
  (w:ac.Walk a b) (e4:a8 p q)
  (hp:p∉w.support) (hq:q∉w.support)
  (ea:a.x≤p.x) (e3:p.x<b.x):
  ck w p=ck w q:=by
 have h:=kR e4 w hp hq
 have hl: ¬p.x<a.x:=by omega
 simp only [cF,if_neg hl,if_pos e3,mul_zero,mul_one] at h
 unfold ck
 omega
theorem jf {a b c d:LatticePoint}
  (w:ac.Walk a b) (v:ac.Walk c d)
  (e3: ∀p∈v.support,p∉w.support)
  (hx: ∀p∈v.support,a.x≤p.x/\p.x<b.x):
  ck w c=ck w d:=by
 induction v with
 | nil=>rfl
 | @cons c e d h v ih=>
  have e4:=hx c (by simp)
  have ea:=k7 w h
   (e3 c (by simp))
   (e3 e (by simp [v.start_mem_support])) e4.1 e4.2
  exact ea.trans (ih (fun p hp=>e3 p (by simp [hp]))
   (fun p hp=>hx p (by simp [hp])))
theorem kj {a b:LatticePoint} (w:ac.Walk a b)
  (p:LatticePoint) (hy: ∀v∈w.support,p.y<v.y):bO p w=0:=by
 induction w with
 | nil=>rfl
 | @cons a c b h w ih=>
  have ha:=hy a (by simp)
  have hc:=hy c (by simp [w.start_mem_support])
  simp only [bO,cI,if_pos ha,if_pos hc,sub_self,zero_mul,zero_add]
  exact ih (fun v hv=>hy v (by simp [hv]))
theorem ki {a b:LatticePoint} (w:ac.Walk a b)
  (p:LatticePoint) (hy: ∀v∈w.support,v.y≤p.y):bO p w=0:=by
 induction w with
 | nil=>rfl
 | @cons a c b h w ih=>
  have ha: ¬p.y<a.y:=not_lt.mpr (hy a (by simp))
  have hc: ¬p.y<c.y:=not_lt.mpr (hy c (by simp [w.start_mem_support]))
  simp only [bO,cI,if_neg ha,if_neg hc,sub_self,zero_mul,zero_add]
  exact ih (fun v hv=>hy v (by simp [hv]))
theorem jm {a b c d:LatticePoint}
  (w:ac.Walk a b) (v:ac.Walk c d)
  (hx: ∀p∈v.support,a.x≤p.x/\p.x<b.x)
  (e3: ∀p∈w.support,c.y<p.y)
  (e4: ∀p∈w.support,p.y≤d.y):
  ∃p,p∈w.support/\p∈v.support:=by
 by_contra hnot
 have ea: ∀p∈v.support,p∉w.support:=by
  intro p hp hw
  exact hnot ⟨p,hw,hp⟩
 have h:=jf w v ea hx
 have hc:=e3 b w.end_mem_support
 have hd: ¬d.y<b.y:=not_lt.mpr (e4 b w.end_mem_support)
 rw [ck,ck,kj w c e3,ki w d e4,if_pos hc,if_neg hd] at h
 norm_num at h
theorem I.jb
  (R:I) (hb:0<R.bottom)
  {a b c d:LatticePoint} (w:ac.Walk a b) (v:ac.Walk c d)
  (ha:a.x=R.left) (eb:b.x=R.right)
  (hc:c.y=R.bottom) (hd:d.y=R.top)
  (hw: ∀p∈w.support,R.a6 p)
  (hv: ∀p∈v.support,R.a6 p):
  ∃p,p∈w.support/\p∈v.support:=by
 let b':LatticePoint:=⟨b.x+1,b.y⟩
 let c':LatticePoint:=⟨c.x,c.y-1⟩
 have h4:a8 b b':=Or.inl ⟨rfl,rfl⟩
 have h5:a8 c' c:=by
  apply Or.inr∘Or.inr∘Or.inl
  exact ⟨by dsimp [c'];omega,rfl⟩
 let w':=w.concat h4
 let v':=SimpleGraph.Walk.cons h5 v
 have e3: ∀p∈w'.support,p∈w.support\/p=b':=by
  intro p hp
  simpa [w',SimpleGraph.Walk.support_concat] using hp
 have ea: ∀p∈v'.support,p=c'\/p∈v.support:=by
  intro p hp
  simpa [v'] using hp
 have f2:=hv c v.start_mem_support
 have f1:=hw b w.end_mem_support
 have hx: ∀p∈v'.support,a.x≤p.x/\p.x<b'.x:=by
  intro p hp
  rcases ea p hp with rfl | hp
  ·dsimp [c',b']
   rw [ha,eb]
   exact ⟨f2.1,by have h:=f2.2.1;omega⟩
  ·have h:=hv p hp
   dsimp [b']
   rw [ha,eb]
   exact ⟨h.1,by have hh:=h.2.1;omega⟩
 have g1: ∀p∈w'.support,c'.y<p.y:=by
  intro p hp
  rcases e3 p hp with hp | rfl
  ·have h:=(hw p hp).2.2.1
   dsimp [c']
   omega
  ·dsimp [c',b']
   have h:=f1.2.2.1
   omega
 have h6: ∀p∈w'.support,p.y≤d.y:=by
  intro p hp
  rw [hd]
  rcases e3 p hp with hp | rfl
  ·exact (hw p hp).2.2.2
  ·exact f1.2.2.2
 obtain ⟨p,g2,h7⟩:=jm w' v' hx g1 h6
 have h3:p≠c':=by
  intro h
  have hh:=g1 p g2
  rw [h] at hh
  omega
 have e4:p∈v.support:=(ea p h7).resolve_left h3
 have h0:p≠b':=by
  intro h
  have hh:=(hv p e4).2.1
  rw [h] at hh
  dsimp [b'] at hh
  omega
 exact ⟨p,(e3 p g2).resolve_right h0,e4⟩
end a4
end AlgebraicCorridorPathSeparation
section AlgebraicCorridorAngularScales
namespace a4.U
noncomputable section
open Filter
theorem eY:Tendsto (fun N:ℝ=>O N/(20000*L N)) atTop atTop:=by
 apply tendsto_atTop.mpr
 intro C
 filter_upwards [ao,c3 (C*20000) 1] with N e3 hbound
 have hL:0<L N:=zero_lt_one.trans_le e3.2.2
 apply (le_div_iff₀ (mul_pos (by norm_num) hL)).mpr
 simpa only [pow_one,mul_assoc] using hbound.le
theorem dO:Tendsto a7 atTop (nhds 0):=by
 have h:=Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp eY)
 change Tendsto (fun N:ℝ=>Real.exp (-O N/(20000*L N))) atTop (nhds 0)
 simpa only [Function.comp_def,neg_div] using h
theorem fO: ∀ᶠ N:ℝ in atTop,N^((-1:ℝ)/(2*(degree N:ℝ)))≤a7 N^2:=by
 filter_upwards [ao] with N e3
 have hN:0<N:=zero_lt_one.trans e3.1
 have hL:0<L N:=zero_lt_one.trans_le e3.2.2
 have hd:0<(degree N:ℝ):=by
  exact_mod_cast (show 0<degree N from (ba e3.2.2).1)
 have ea:2*(degree N:ℝ)≤10000*L N:=by
  linarith [(ba e3.2.2).2]
 have e4:O N/(10000*L N)≤O N/(2*(degree N:ℝ)):=
  div_le_div_of_nonneg_left (zero_le_one.trans e3.2.1)
   (mul_pos (by norm_num) hd) ea
 rw [Real.rpow_def_of_pos hN,a7,pow_two,<-Real.exp_add]
 apply Real.exp_le_exp.mpr
 change O N*((-1:ℝ)/(2*(degree N:ℝ)))≤
  -O N/(20000*L N)+ -O N/(20000*L N)
 have e1:O N*((-1:ℝ)/(2*(degree N:ℝ)))= -(O N/(2*(degree N:ℝ))):=by
  ring
 have e2: -O N/(20000*L N)+ -O N/(20000*L N)= -(O N/(10000*L N)):=by
  ring
 rw [e1,e2]
 exact neg_le_neg e4
end
end a4.U
end AlgebraicCorridorAngularScales
section AlgebraicCorridorSquareScale
namespace a4.U
noncomputable section
open Filter
def a0 (N:ℝ):ℕ:=⌊N*a7 N/100⌋₊
def aH (N:ℝ):ℕ:=a0 N/10
theorem jw: ∀ᶠ N:ℝ in atTop,Real.exp (19*O N/20)≤N*a7 N:=by
 filter_upwards [ao] with N e3
 have hN:0<N:=zero_lt_one.trans e3.1
 have hL:0<L N:=zero_lt_one.trans_le e3.2.2
 have e4:0≤O N:=zero_le_one.trans e3.2.1
 have ea:O N/(20000*L N)≤O N/20:=by
  apply div_le_div_of_nonneg_left e4 (by norm_num)
  linarith [e3.2.2]
 change Real.exp (19*O N/20)≤N*Real.exp (-O N/(20000*L N))
 conv_rhs=>lhs;rw [<-bZ hN]
 rw [<-Real.exp_add]
 apply Real.exp_le_exp.mpr
 rw [neg_div]
 linarith
theorem j0 (C:ℝ): ∀ᶠ N:ℝ in atTop,C*N^(9/10:ℝ)<N*a7 N:=by
 have ht:Tendsto (fun N:ℝ=>Real.exp (O N/20)) atTop atTop:=by
  apply Real.tendsto_exp_atTop.comp
  simpa [div_eq_mul_inv,mul_comm] using
   b2.const_mul_atTop (by norm_num:(0:ℝ)<1/20)
 filter_upwards [ao,jw,ht.eventually_gt_atTop C] with N e4 e3 hC
 have hN:0<N:=zero_lt_one.trans e4.1
 have hpow:0<N^(9/10:ℝ):=Real.rpow_pos_of_pos hN _
 calc
  C*N^(9/10:ℝ)<Real.exp (O N/20)*N^(9/10:ℝ):=mul_lt_mul_of_pos_right hC hpow
  _=Real.exp (19*O N/20):=by
   rw [Real.rpow_def_of_pos hN,<-Real.exp_add]
   congr 1
   unfold O
   ring
  _≤N*a7 N:=e3
theorem cr (C:ℝ): ∀ᶠ N:ℝ in atTop,C*N^(9/10:ℝ)<(a0 N:ℝ):=by
 filter_upwards [ao,j0 (100*(C+1))]
  with N e4 hw
 have hpow:(1:ℝ)≤N^(9/10:ℝ):=
  Real.one_le_rpow e4.1.le (by norm_num)
 have e3:=Nat.lt_floor_add_one (N*a7 N/100)
 change N*a7 N/100<(a0 N:ℝ)+1 at e3
 nlinarith
theorem iW:Tendsto (fun N:ℝ=>(a0 N:ℝ)/N^(9/10:ℝ))
   atTop atTop:=by
 apply tendsto_atTop.mpr
 intro C
 filter_upwards [ao,cr C] with N e3 h
 apply (le_div_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans e3.1) _)).mpr
 exact h.le
theorem c2: ∀ᶠ N:ℝ in atTop,10≤ a0 N/\(a0 N:ℝ)≤N/100/\0<aH N:=by
 have e3:=dO.eventually
  (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))
 filter_upwards [ao,e3,cr 10] with N e4 e3 f2
 have hN:0<N:=zero_lt_one.trans e4.1
 have hpow:(1:ℝ)≤N^(9/10:ℝ):=
  Real.one_le_rpow e4.1.le (by norm_num)
 have ea:10≤ a0 N:=by
  have eb:(10:ℝ)≤ a0 N:=by nlinarith
  exact_mod_cast eb
 have g1:0<a7 N:=Real.exp_pos _
 have f1:(a0 N:ℝ)≤N*a7 N/100:=
  Nat.floor_le (by positivity)
 refine ⟨ea, ?_,Nat.div_pos ea (by norm_num)⟩
 have hmul:=mul_le_mul_of_nonneg_left e3.le hN.le
 nlinarith
theorem mo:Tendsto (fun j:ℕ=>(a0 (aj j):ℝ)/(aj j)^(9/10:ℝ)) atTop atTop:=
 iW.comp
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:ℝ)<2))
end
end a4.U
end AlgebraicCorridorSquareScale
section AlgebraicCorridorSquareGeometry
namespace a4.U
noncomputable section
def al (α:ℝ) (t:ℕ):ℕ:=⌊α*t⌋₊
def Z (N α:ℝ) (t:ℕ):I where
 left:=al α t-a0 N
 right:=al α t+a0 N
 bottom:=t-a0 N
 top:=t+a0 N
 horizontal:=by omega
 vertical:=by omega
theorem f4 {α:ℝ} (ea:0≤α) (t:ℕ):
  |(al α t:ℝ)-α*t| ≤1:=by
 have e3:=Nat.floor_le (show 0≤α*t by positivity)
 have e4:=Nat.lt_floor_add_one (α*t)
 change (al α t:ℝ)≤α*t at e3
 change α*t<(al α t:ℝ)+1 at e4
 rw [abs_le]
 constructor<;>linarith
theorem fK {N α:ℝ} {t:ℕ} {p:LatticePoint}
  (hp:(Z N α t).a6 p):
  |(p.x:ℝ)-(al α t:ℝ)| ≤ a0 N/\
   |(p.y:ℝ)-(t:ℝ)| ≤ a0 N:=by
 have ea:al α t≤p.x+a0 N:=by
  have h:=hp.1
  change al α t-a0 N≤p.x at h
  omega
 have eb:t≤p.y+a0 N:=by
  have h:=hp.2.2.1
  change t-a0 N≤p.y at h
  omega
 have e3:p.x≤ al α t+a0 N:=hp.2.1
 have e4:p.y≤t+a0 N:=hp.2.2.2
 have f1:(al α t:ℝ)≤(p.x:ℝ)+a0 N:=by exact_mod_cast ea
 have g1:(t:ℝ)≤(p.y:ℝ)+a0 N:=by exact_mod_cast eb
 have f2:(p.x:ℝ)≤(al α t:ℝ)+a0 N:=by exact_mod_cast e3
 have g2:(p.y:ℝ)≤(t:ℝ)+a0 N:=by exact_mod_cast e4
 constructor<;>rw [abs_le]<;>constructor<;>linarith
theorem kh {N α:ℝ} (e3:0≤α) {t:ℕ} {p:LatticePoint}
  (hp:(Z N α t).a6 p):
  |(p.x:ℝ)-α*p.y| ≤1+(1+α)*(a0 N:ℝ):=by
 obtain ⟨hx,hy⟩:=fK hp
 have hc:=f4 e3 t
 have eb:=abs_add_le ((p.x:ℝ)-al α t)
  ((al α t:ℝ)-α*t)
 have e4:=abs_add_le
  (((p.x:ℝ)-al α t)+((al α t:ℝ)-α*t))
  (α*((t:ℝ)-p.y))
 have ea: |α*((t:ℝ)-p.y)| ≤α*(a0 N:ℝ):=by
  rw [abs_mul,abs_of_nonneg e3,abs_sub_comm]
  exact mul_le_mul_of_nonneg_left hy e3
 have heq:((p.x:ℝ)-al α t)+((al α t:ℝ)-α*t)+α*((t:ℝ)-p.y)=
   (p.x:ℝ)-α*p.y:=by ring
 rw [heq] at e4
 nlinarith
theorem ct: ∀ᶠ N:ℝ in Filter.atTop, ∀α∈aA, ∀t:ℕ,N≤(t:ℝ)->(t:ℝ)≤2*N-> ∀p:LatticePoint,(Z N α t).a6 p->aB N α p/\
    |(p.x:ℝ)/(p.y:ℝ)-α| ≤a7 N/10:=by
 filter_upwards [ao,c2]
  with N h7 eb
 intro α g1 t ht hB p hp
 have h3:(4/3:ℝ)<α:=g1.1
 have h6:α<(5/3:ℝ):=g1.2
 have ea:0≤α:=by linarith
 have hN:0<N:=zero_lt_one.trans h7.1
 have hr:0<a7 N:=Real.exp_pos _
 have hz:(10:ℝ)≤ a0 N:=by exact_mod_cast eb.1
 have hA:=eb.2.1
 have hn:(a0 N:ℝ)≤N*a7 N/100:=
  Nat.floor_le (by positivity)
 obtain ⟨hx,hy⟩:=fK hp
 have hc:=f4 ea t
 rw [abs_le] at hx hy hc
 have f2:(0:ℝ)≤t:=by positivity
 have hh:=mul_le_mul_of_nonneg_right h3.le f2
 have hl:=mul_le_mul_of_nonneg_right h6.le f2
 have h0:N/2≤(p.x:ℝ):=by linarith
 have h4:(p.x:ℝ)≤4*N:=by linarith
 have e3:N/2≤(p.y:ℝ):=by linarith
 have h5:(p.y:ℝ)≤4*N:=by linarith
 have f1:(0:ℝ)<p.y:=by linarith
 have ho:=kh ea hp
 have hu: |(p.x:ℝ)-α*p.y| ≤3*(a0 N:ℝ):=by
  nlinarith
 have e4: |(p.x:ℝ)/(p.y:ℝ)-α| ≤a7 N/10:=by
  rw [show (p.x:ℝ)/(p.y:ℝ)-α=
   ((p.x:ℝ)-α*p.y)/p.y by field_simp,abs_div,abs_of_pos f1]
  apply (div_le_iff₀ f1).mpr
  have g2:N/2≤(p.y:ℝ):=e3
  have hv:=mul_le_mul_of_nonneg_left g2 hr.le
  nlinarith
 exact ⟨⟨h0,h4,e3,h5,e4.trans (by linarith)⟩,e4⟩
end
end a4.U
end AlgebraicCorridorSquareGeometry
section AlgebraicCorridorSquareOverlap
namespace a4.U
noncomputable section
theorem dL {α:ℝ} (e4:0≤α) {t u:ℕ} (e3:t≤u):al α t≤ al α u:=by
 apply Nat.floor_mono
 exact mul_le_mul_of_nonneg_left (by exact_mod_cast e3) e4
theorem jd {N α:ℝ}
  (e4:α∈aA) {t u:ℕ}
  (e3:t≤u) (f1:u-t≤ aH N) (hh:12≤ a0 N):
  ((al α u-al α t:ℕ):ℝ)≤
   (a0 N:ℝ)/4:=by
 have g1:0≤α:=by have h:=e4.1;change 4/3<α at h;linarith
 have f2:α≤5/3:=e4.2.le
 have eb:=dL g1 e3
 have h3:(al α u:ℝ)≤α*u:=
  Nat.floor_le (by positivity)
 have h0:α*t<(al α t:ℝ)+1:=Nat.lt_floor_add_one _
 have ea:10*aH N≤ a0 N:=by
  exact Nat.mul_div_le _ _
 have h4:(u:ℝ)-t≤(a0 N:ℝ)/10:=by
  have hn:10*(u-t)≤ a0 N:=(Nat.mul_le_mul_left 10 f1).trans ea
  have hr:10*((u:ℝ)-t)≤(a0 N:ℝ):=by
   exact_mod_cast hn
  linarith
 have g2:(t:ℝ)≤u:=by exact_mod_cast e3
 have h5:(12:ℝ)≤ a0 N:=by exact_mod_cast hh
 have hmul:=mul_le_mul_of_nonneg_right f2 (sub_nonneg.mpr g2)
 rw [Nat.cast_sub eb]
 nlinarith
theorem fH {N α:ℝ}
  (ea:α∈aA) {t u:ℕ}
  (e4:t≤u) (g1:u-t≤ aH N) (hh:12≤ a0 N)
  (eb:a0 N≤ al α t):
  (Z N α u).left≤(Z N α t).right/\7*(a0 N:ℝ)/4≤
    ((Z N α t).right:ℝ)-(Z N α u).left:=by
 have h0:0≤α:=by have h:=ea.1;change 4/3<α at h;linarith
 have e3:=dL h0 e4
 have f1:a0 N≤ al α u:=eb.trans e3
 have f2:=jd ea e4 g1 hh
 rw [Nat.cast_sub e3] at f2
 have g2:7*(a0 N:ℝ)/4≤
   ((Z N α t).right:ℝ)-(Z N α u).left:=by
  change 7*(a0 N:ℝ)/4≤
   ((al α t+a0 N:ℕ):ℝ)-((al α u-a0 N:ℕ):ℝ)
  rw [Nat.cast_add,Nat.cast_sub f1]
  linarith
 refine ⟨?_,g2⟩
 have h3:(0:ℝ)≤ a0 N:=by positivity
 have hr:((Z N α u).left:ℝ)≤(Z N α t).right:=by
  linarith
 exact_mod_cast hr
def bb (N α:ℝ) (t u:ℕ)
  (e4:t≤u)
  (e3:(Z N α u).left≤(Z N α t).right):
  I where
 left:=(Z N α u).left
 right:=(Z N α t).right
 bottom:=(Z N α t).bottom
 top:=(Z N α u).top
 horizontal:=e3
 vertical:=by dsimp [Z];omega
theorem mz {N α:ℝ} {t u:ℕ}
  (e4:t≤u)
  (e3:(Z N α u).left≤(Z N α t).right)
  (eb:u-t≤ aH N) (ht:a0 N≤t):
  ((bb N α t u e4 e3).top:ℝ)-(bb N α t u e4 e3).bottom≤
   21*(a0 N:ℝ)/10:=by
 have ea:10*aH N≤ a0 N:=Nat.mul_div_le _ _
 have hn:10*(u-t)≤ a0 N:=(Nat.mul_le_mul_left 10 eb).trans ea
 have hr:10*((u:ℝ)-t)≤(a0 N:ℝ):=by exact_mod_cast hn
 change ((u+a0 N:ℕ):ℝ)-((t-a0 N:ℕ):ℝ)≤ _
 rw [Nat.cast_add,Nat.cast_sub ht]
 linarith
end
end a4.U
end AlgebraicCorridorSquareOverlap
section AlgebraicCorridorBridgeGeometry
namespace a4.U
noncomputable section
theorem kd {N α:ℝ} (h0:0≤α) {t u:ℕ}
  (e3:t≤u)
  (e4:(Z N α u).left≤(Z N α t).right)
  (eb:u-t≤ aH N) {p:LatticePoint}
  (hp:(bb N α t u e3 e4).a6 p):
  |(p.x:ℝ)-(al α t:ℝ)| ≤5*(a0 N:ℝ)/4/\
   |(p.y:ℝ)-(t:ℝ)| ≤5*(a0 N:ℝ)/4:=by
 have hm:=dL h0 e3
 have h6:al α u-a0 N≤p.x:=hp.1
 have f2:p.x≤ al α t+a0 N:=hp.2.1
 have hl:t-a0 N≤p.y:=hp.2.2.1
 have g2:p.y≤u+a0 N:=hp.2.2.2
 have ea:10*(u-t)≤ a0 N:=(Nat.mul_le_mul_left 10 eb).trans (Nat.mul_div_le _ _)
 have f1:al α t≤p.x+a0 N:=by omega
 have g1:t≤p.y+a0 N:=by omega
 have h7:(al α t:ℝ)≤(p.x:ℝ)+a0 N:=by exact_mod_cast f1
 have hn:(t:ℝ)≤(p.y:ℝ)+a0 N:=by exact_mod_cast g1
 have h3:(p.x:ℝ)≤(al α t:ℝ)+a0 N:=by exact_mod_cast f2
 have h4:(p.y:ℝ)≤(u:ℝ)+a0 N:=by exact_mod_cast g2
 have h5:10*((u:ℝ)-t)≤(a0 N:ℝ):=by exact_mod_cast ea
 have hh:(0:ℝ)≤ a0 N:=by positivity
 constructor<;>rw [abs_le]<;>constructor<;>linarith
theorem ia: ∀ᶠ N:ℝ in Filter.atTop, ∀α∈aA, ∀t:ℕ,N≤(t:ℝ)->(t:ℝ)≤2*N-> ∀p:LatticePoint,
    |(p.x:ℝ)-(al α t:ℝ)| ≤5*(a0 N:ℝ)/4->
    |(p.y:ℝ)-(t:ℝ)| ≤5*(a0 N:ℝ)/4->
    aB N α p:=by
 filter_upwards [ao,c2]
  with N h5 ea
 intro α f2 t ht hv p hx hy
 have g2:(4/3:ℝ)<α:=f2.1
 have h4:α<(5/3:ℝ):=f2.2
 have e3:0≤α:=by linarith
 have hN:0<N:=zero_lt_one.trans h5.1
 have hr:0<a7 N:=Real.exp_pos _
 have hh:(10:ℝ)≤ a0 N:=by exact_mod_cast ea.1
 have ho:=ea.2.1
 have h6:(a0 N:ℝ)≤N*a7 N/100:=Nat.floor_le (by positivity)
 have hc:=f4 e3 t
 have f1:(0:ℝ)≤t:=by positivity
 have hl:=mul_le_mul_of_nonneg_right g2.le f1
 have hu:=mul_le_mul_of_nonneg_right h4.le f1
 have hz:=abs_le.mp hx
 have hA:=abs_le.mp hy
 have hn:=abs_le.mp hc
 have g1:N/2≤(p.x:ℝ):=by linarith
 have h0:(p.x:ℝ)≤4*N:=by linarith
 have e4:N/2≤(p.y:ℝ):=by linarith
 have h3:(p.y:ℝ)≤4*N:=by linarith
 have eb:(0:ℝ)<p.y:=by linarith
 have h7: |(p.x:ℝ)-α*p.y| ≤4*(a0 N:ℝ):=by
  have ha:=abs_add_le ((p.x:ℝ)-al α t) ((al α t:ℝ)-α*t)
  have hb:=abs_add_le (((p.x:ℝ)-al α t)+((al α t:ℝ)-α*t))
   (α*((t:ℝ)-p.y))
  have hs: |α*((t:ℝ)-p.y)| ≤α*(5*(a0 N:ℝ)/4):=by
   rw [abs_mul,abs_of_nonneg e3,abs_sub_comm]
   exact mul_le_mul_of_nonneg_left hy e3
  rw [show ((p.x:ℝ)-al α t)+((al α t:ℝ)-α*t)+
   α*((t:ℝ)-p.y)=(p.x:ℝ)-α*p.y by ring] at hb
  nlinarith
 refine ⟨g1,h0,e4,h3, ?_⟩
 rw [show (p.x:ℝ)/(p.y:ℝ)-α=((p.x:ℝ)-α*p.y)/p.y by field_simp,abs_div,abs_of_pos eb]
 apply (div_le_iff₀ eb).mpr
 have hs:=mul_le_mul_of_nonneg_left e4 hr.le
 nlinarith
theorem fq: ∀ᶠ N:ℝ in Filter.atTop, ∀α∈aA, ∀t u:ℕ,N≤(t:ℝ)->(t:ℝ)≤2*N-> ∀e4:t≤u, ∀e3:(Z N α u).left≤(Z N α t).right,u-t≤ aH N-> ∀p,(bb N α t u e4 e3).a6 p->aB N α p:=by
 filter_upwards [ia] with N h
 intro α ea t u ht eb e4 e3 f1 p hp
 have f2:0≤α:=by have hh:=ea.1;change 4/3<α at hh;linarith
 obtain ⟨hx,hy⟩:=kd f2 e4 e3 f1 hp
 exact h α ea t ht eb p hx hy
end
end a4.U
end AlgebraicCorridorBridgeGeometry
section CrossingDefs
namespace a4.U
noncomputable section
def bi (N α:ℝ):Prop:= ∀R:I,(∀p,R.a6 p->aB N α p)->(R.bottom<R.top->N^(9/10:ℝ)≤((R.top-R.bottom+1:ℕ):ℝ)->R.aO)/\(R.left<R.right->N^(9/10:ℝ)≤((R.right-R.left+1:ℕ):ℝ)->R.bm)
end
end a4.U
end CrossingDefs
section AlgebraicCorridorCrossingProduction
namespace a4
noncomputable section
open U
namespace U
theorem iv: ∀ᶠ N:ℝ in Filter.atTop, ∀α∈aA,bi N α-> ∀t:ℕ,N≤(t:ℝ)->(t:ℝ)≤2*N->(Z N α t).aO:=by
 filter_upwards [ct,c2,cr 1] with N e4 ea f2
 intro α f1 e3 t ht eb
 apply (e3 (Z N α t)
  (fun p hp=>(e4 α f1 t ht eb p hp).1)).1
 ·dsimp [Z]
  have hh:=ea.1
  omega
 ·have hn:a0 N≤
    (Z N α t).top-(Z N α t).bottom+1:=by
   dsimp [Z]
   omega
  have hr:(a0 N:ℝ)≤
    (((Z N α t).top-(Z N α t).bottom+1:ℕ):ℝ):=
   by exact_mod_cast hn
  linarith
theorem hY: ∀ᶠ N:ℝ in Filter.atTop, ∀α∈aA,bi N α-> ∀t u:ℕ,N≤(t:ℝ)->(t:ℝ)≤2*N-> ∀e4:t≤u, ∀e3:(Z N α u).left≤(Z N α t).right,u-t≤ aH N->a0 N≤ al α t->(bb N α t u e4 e3).bm:=by
 filter_upwards [fq,ao,cr 12] with N h0 h3 h6
 intro α eb g1 t u ht h4 e4 e3 ea f1
 have hpow:(1:ℝ)≤N^(9/10:ℝ):=
  Real.one_le_rpow h3.1.le (by norm_num)
 have h5:(12:ℝ)≤ a0 N:=by nlinarith
 have hh:12≤ a0 N:=by exact_mod_cast h5
 have h7:=(fH eb e4 ea hh f1).2
 have f2:((Z N α u).left:ℝ)<
   (Z N α t).right:=by linarith
 have g2:(Z N α u).left<(Z N α t).right:=
  by exact_mod_cast f2
 apply (g1 (bb N α t u e4 e3)
  (h0 α eb t u ht h4 e4 e3 ea)).2 g2
 change N^(9/10:ℝ)≤
  (((Z N α t).right-(Z N α u).left+1:ℕ):ℝ)
 rw [Nat.cast_add,Nat.cast_sub e3,Nat.cast_one]
 nlinarith
end U
end
end a4
end AlgebraicCorridorCrossingProduction
section AlgebraicCorridorRoughBand
namespace a4
def aF (z:ℝ) (n:ℕ):Prop:= ∀p:ℕ,p.Prime->p∣n->z<(p:ℝ)
theorem er {z:ℝ} {a b:ℕ}
  (ha:aF z a) (hab:a≠b)
  (f1:(Nat.dist a b:ℝ)<z):a.Coprime b:=by
 by_contra ea
 obtain ⟨p,hp,e3,e4⟩:=Nat.Prime.not_coprime_iff_dvd.mp ea
 have f2:p∣Nat.dist a b:=by
  unfold Nat.dist
  exact dvd_add (Nat.dvd_sub e3 e4) (Nat.dvd_sub e4 e3)
 have eb:(p:ℝ)≤(Nat.dist a b:ℝ):=by
  exact_mod_cast Nat.le_of_dvd (Nat.dist_pos_of_ne hab) f2
 exact (not_lt_of_ge (eb.trans f1.le)) (ha p hp e3)
theorem ek {z:ℝ} {lower B a b:ℕ}
  (ha:aF z a) (hab:a≠b)
  (eb:lower≤a) (f1:a<lower+B)
  (f2:lower≤b) (g1:b<lower+B)
  (hB:(B:ℝ)<z):a.Coprime b:=by
 apply er ha hab
 have e3:Nat.dist a b<B:=by
  rcases le_total a b with e4 | ea
  ·rw [Nat.dist_eq_sub_of_le e4]
   omega
  ·rw [Nat.dist_eq_sub_of_le_right ea]
   omega
 exact (by exact_mod_cast e3:(Nat.dist a b:ℝ)<(B:ℝ)).trans hB
theorem ej {ι:Type*} {z:ℝ} {lower B:ℕ}
  (row:ι->ℕ) (ea:Function.Injective row)
  (e4: ∀i,aF z (row i))
  (e3: ∀i,lower≤row i/\row i<lower+B)
  (hB:(B:ℝ)<z):Pairwise (fun i j=>(row i).Coprime (row j)):=by
 intro i j hij
 exact ek (e4 i)
  (fun heq=>hij (ea heq)) (e3 i).1 (e3 i).2
  (e3 j).1 (e3 j).2 hB
theorem cR {ι:Type*} {z:ℝ} {lower B:ℕ}
  (row prime:ι->ℕ) (f1:Function.Injective row)
  (ea: ∀i,aF z (row i))
  (eb: ∀i,lower≤row i/\row i<lower+B)
  (hB:(B:ℝ)<z)
  (e4: ∀i,(prime i).Prime) (hdiv: ∀i,prime i∣row i):
  Function.Injective prime:=by
 intro i j heq
 by_contra hij
 have e3:=ej row f1 ea eb hB hij
 have f2:prime i∣row j:=by simpa only [heq] using hdiv j
 exact (Nat.Prime.not_coprime_iff_dvd.mpr
  ⟨prime i,e4 i,hdiv i,f2⟩) e3
end a4
end AlgebraicCorridorRoughBand
section AlgebraicCorridorLocalizedWitness
namespace a4
noncomputable section
theorem cO
  {z:ℝ} {x y:Nat} (hx:1<x) (hy:1<y)
  (ea:Composite y) (eb:aF z y)
  (f1:am {x:=x,y:=y}):
  ∃q:Nat,q.Prime/\z<(q:ℝ)/\q∣x/\q∣y:=by
 have e3: ¬bu {x:=x,y:=y}:=by
  intro f2
  apply f1
  exact ⟨hx,hy,f2,Or.inr ea⟩
 rw [bu] at e3
 obtain ⟨q,hq,g1,e4⟩:=Nat.Prime.not_coprime_iff_dvd.mp e3
 exact ⟨q,hq,eb q hq e4,g1,e4⟩
theorem jE
  {ι:Type*} {z:ℝ} {lower B:Nat}
  (row:ι->Nat) (hn:Function.Injective row)
  (eb: ∀i,aF z (row i))
  (hh: ∀i,lower≤row i/\row i<lower+B)
  (hB:(B:ℝ)<z)
  (g1: ∀i,Composite (row i))
  {start finish:LatticePoint} (walk:ab.Walk start finish)
  (h0: ∀i,start.y<row i)
  (g2: ∀i,row i≤finish.y)
  (e4: ∀p,p∈walk.support->1<p.x/\1<p.y)
  (hl: ∀p,p∈walk.support-> am p):
  ∃point:ι->LatticePoint, ∃q:ι->Nat,(∀i,point i∈walk.support)/\(∀i,(point i).y=row i)/\(∀i,(q i).Prime)/\(∀i,z<(q i:ℝ))/\(∀i,(q i)∣(point i).x/\(q i)∣(point i).y)/\Function.Injective q:=by
 classical
 choose index hr e3 using fun i=>
  cW walk (h0 i) (g2 i)
 choose q ea h7 ho f2 using fun i=>
  let f1:=e3 i
  have hcomp:Composite (walk.getVert (index i)).y:=by
   simpa [f1] using g1 i
  have h4:aF z (walk.getVert (index i)).y:=by
   simpa [f1] using eb i
  cO
   (e4 _ (walk.getVert_mem_support (index i))).1
   (e4 _ (walk.getVert_mem_support (index i))).2
   hcomp h4
   (hl _ (walk.getVert_mem_support (index i)))
 let point:ι->LatticePoint:=fun i=>walk.getVert (index i)
 have h5: ∀i,point i∈walk.support:=by
  intro i
  exact walk.getVert_mem_support (index i)
 have h6: ∀i,(point i).y=row i:=by
  intro i
  exact e3 i
 have h3:Function.Injective q:=by
  exact cR row q hn eb hh hB
   ea (fun i=>by simpa only [point,e3 i] using f2 i)
 refine ⟨point,q,h5,h6,ea,h7, ?_,h3⟩
 intro i
 exact ⟨ho i,f2 i⟩
theorem cS
  {ι:Type*} {z:ℝ} {lower B:Nat}
  (row:ι->Nat) (ho:Function.Injective row)
  (eb: ∀i,aF z (row i))
  (hl: ∀i,lower≤row i/\row i<lower+B)
  (hB:(B:ℝ)<z)
  (g1: ∀i,Composite (row i))
  {start finish:LatticePoint} (walk:ab.Walk start finish)
  (h3: ∀i,start.y≤row i)
  (h0: ∀i,row i≤finish.y)
  (e4: ∀p,p∈walk.support->1<p.x/\1<p.y)
  (hn: ∀p,p∈walk.support-> am p):
  ∃point:ι->LatticePoint, ∃q:ι->Nat,(∀i,point i∈walk.support)/\(∀i,(point i).y=row i)/\(∀i,(q i).Prime)/\(∀i,z<(q i:ℝ))/\(∀i,(q i)∣(point i).x/\(q i)∣(point i).y)/\Function.Injective q:=by
 classical
 have g2: ∀i, ∃index≤walk.length,
   (walk.getVert index).y=row i:=by
  intro i
  rcases eq_or_lt_of_le (h3 i) with heq | hr
  ·exact ⟨0,Nat.zero_le _,by simpa [heq]⟩
  ·exact cW walk hr (h0 i)
 choose index hu e3 using g2
 choose q ea hh ht f2 using fun i=>
  let f1:=e3 i
  have hcomp:Composite (walk.getVert (index i)).y:=by
   simpa [f1] using g1 i
  have h5:aF z (walk.getVert (index i)).y:=by
   simpa [f1] using eb i
  cO
   (e4 _ (walk.getVert_mem_support (index i))).1
   (e4 _ (walk.getVert_mem_support (index i))).2
   hcomp h5
   (hn _ (walk.getVert_mem_support (index i)))
 let point:ι->LatticePoint:=fun i=>walk.getVert (index i)
 have h6: ∀i,point i∈walk.support:=by
  intro i
  exact walk.getVert_mem_support (index i)
 have h7: ∀i,(point i).y=row i:=by
  intro i
  exact e3 i
 have h4:Function.Injective q:=by
  exact cR row q ho eb hl hB
   ea (fun i=>by simpa only [point,e3 i] using f2 i)
 refine ⟨point,q,h6,h7,ea,hh, ?_,h4⟩
 intro i
 exact ⟨ht i,f2 i⟩
end
end a4
end AlgebraicCorridorLocalizedWitness
section AlgebraicCorridorWalkInterval
namespace a4
noncomputable section
def b0
  {V:Type*} {G:SimpleGraph V} {start finish:V}
  (walk:G.Walk start finish) (i j:ℕ) (hij:i≤j):G.Walk (walk.getVert i) (walk.getVert j):=
 ((walk.drop i).take (j-i)).copy rfl (by
  rw [SimpleGraph.Walk.drop_getVert]
  congr
  omega)
theorem eA
  {V:Type*} {G:SimpleGraph V} {start finish:V}
  (walk:G.Walk start finish) (i j:ℕ) (hij:i≤j):
  (b0 walk i j hij).IsSubwalk walk:=by
 have e4:((walk.drop i).take (j-i)).IsSubwalk (walk.drop i):=SimpleGraph.Walk.isSubwalk_take _ _
 have e3:(walk.drop i).IsSubwalk walk:=SimpleGraph.Walk.isSubwalk_drop _ _
 have ea:=e4.trans e3
 unfold b0
 exact ea.copy rfl (by
  rw [SimpleGraph.Walk.drop_getVert]
  congr
  omega) rfl rfl
theorem bw
  {V:Type*} {G:SimpleGraph V} {start finish:V}
  (walk:G.Walk start finish) (i j:ℕ) (hij:i≤j):(b0 walk i j hij).support⊆walk.support:=(eA walk i j hij).support_subset
theorem eT
  {start finish:LatticePoint}
  (walk:ab.Walk start finish)
  {i j lower B:ℕ} (hij:i≤j)
  (f2: ∀k,i≤k->k≤j->a9 lower B (walk.getVert k))
  (eb: ∀p,p∈walk.support->1<p.x/\1<p.y)
  (g1: ∀p,p∈walk.support-> am p):
  ∃e3:ab.Walk (walk.getVert i) (walk.getVert j),(∀p,p∈e3.support-> a9 lower B p)/\(∀p,p∈e3.support->1<p.x/\1<p.y)/\(∀p,p∈e3.support-> am p):=by
 let e3:=b0 walk i j hij
 refine ⟨e3, ?_, ?_, ?_⟩
 ·intro p hp
  have h6:p∈walk.support:=bw walk i j hij hp
  obtain ⟨k,hk,h5⟩:=List.mem_iff_getElem.mp hp
  have e4:k≤ e3.length:=by
   have h0:k<e3.support.length:=hk
   simpa [SimpleGraph.Walk.length_support] using h0
  have h3:i≤ i+k:=Nat.le_add_right _ _
  have h4:i+k≤j:=by
   dsimp [e3,b0] at e4
   simp only [SimpleGraph.Walk.length_copy,SimpleGraph.Walk.take_length,SimpleGraph.Walk.drop_length] at e4
   omega
  have f1:e3.getVert k=p:=by
   rw [e3.getVert_eq_support_getElem e4]
   exact h5
  have ea:e3.getVert k=walk.getVert (i+k):=by
   dsimp [e3,b0]
   rw [SimpleGraph.Walk.getVert_copy,SimpleGraph.Walk.take_getVert,SimpleGraph.Walk.drop_getVert]
   congr
   omega
  have g2:p=walk.getVert (i+k):=f1.symm.trans ea
  rw [g2]
  exact f2 (i+k) h3 h4
 ·intro p hp
  exact eb p (bw walk i j hij hp)
 ·intro p hp
  exact g1 p (bw walk i j hij hp)
theorem cV
  {start finish:LatticePoint}
  (walk:ab.Walk start finish)
  {lower B:ℕ} (hB:2≤B)
  (hl:start.y≤lower)
  (h7:lower+B-1≤finish.y)
  (hh: ∀p,p∈walk.support->1<p.x/\1<p.y)
  (hM: ∀p,p∈walk.support-> am p):
  ∃f2 h4:LatticePoint, ∃e4:ab.Walk f2 h4,f2.y=lower/\h4.y=lower+B-1/\f2∈walk.support/\(∀p,p∈e4.support-> a9 lower B p)/\(∀p,p∈e4.support->1<p.x/\1<p.y)/\(∀p,p∈e4.support-> am p):=by
 let upper:=lower+B-1
 have hR:lower<upper:=by
  dsimp [upper]
  omega
 have f1:
   ∃k,k≤walk.length/\upper≤(walk.getVert k).y:=by
  refine ⟨walk.length,Nat.le_refl _, ?_⟩
  simpa [upper] using h7
 let j:=Nat.find f1
 have hj:=Nat.find_spec f1
 have hT:0<j:=by
  by_contra hnot
  have hz:j=0:=by omega
  have hS:upper≤ start.y:=by
   simpa [j,hz] using hj.2
  omega
 have h3: ∀k,k<j->(walk.getVert k).y<upper:=by
  intro k ea
  have hJ:k≤walk.length:=le_trans (Nat.le_of_lt ea) hj.1
  have hnot:=Nat.find_min f1 ea
  push Not at hnot
  exact hnot hJ
 have hr:
   aq (walk.getVert (j-1)) (walk.getVert j):=by
  have h0:j-1<walk.length:=by omega
  have eb:=walk.adj_getVert_succ h0
  have hK:j-1+1=j:=by omega
  rw [hK] at eb
  exact eb
 have g2:(walk.getVert j).y=upper:=by
  have hV:=h3 (j-1) (by omega)
  have eb:=bC hr
  have hX:upper≤(walk.getVert j).y:=by
   simpa [j] using hj.2
  omega
 let e3:ℕ->Prop:=fun k=>(walk.getVert k).y≤lower
 let i:=Nat.findGreatest e3 j
 have hn:e3 0:=by
  dsimp [e3]
  simpa using hl
 have g1:e3 i:=Nat.findGreatest_spec (P:=e3) (Nat.zero_le j) hn
 have hij:i≤j:=Nat.findGreatest_le j
 have hF:i<j:=by
  by_contra hnot
  have hC:i=j:=by omega
  dsimp [e3] at g1
  rw [hC,g2] at g1
  omega
 have ho:
   aq (walk.getVert i) (walk.getVert (i+1)):=by
  have h0:i<walk.length:=lt_of_lt_of_le hF hj.1
  exact walk.adj_getVert_succ h0
 have hQ:lower<(walk.getVert (i+1)).y:=by
  have hnot:=Nat.findGreatest_is_greatest (P:=e3)
   (show i< i+1 by omega) (show i+1≤j by omega)
  dsimp [e3] at hnot
  omega
 have h5:(walk.getVert i).y=lower:=by
  dsimp [e3] at g1
  have eb:=bC ho
  omega
 have hA: ∀k,i≤k->k≤j->
   a9 lower B (walk.getVert k):=by
  intro k hN ea
  constructor
  ·rcases eq_or_lt_of_le hN with rfl | hE
   ·exact h5.ge
   ·have hnot:=Nat.findGreatest_is_greatest (P:=e3) hE ea
    dsimp [e3] at hnot
    omega
  ·rcases eq_or_lt_of_le ea with rfl | hH
   ·rw [g2]
    dsimp [upper]
    omega
   ·have hu:=h3 k hH
    dsimp [upper] at hu
    omega
 obtain ⟨e4,ht,h6,hv⟩:=eT walk hij hA hh hM
 exact ⟨walk.getVert i,walk.getVert j,e4,
  h5,by simpa [upper] using g2,walk.getVert_mem_support i,ht,h6,hv⟩
theorem j7
  {ι:Type*} {z:ℝ} {lower B:ℕ}
  (row:ι->ℕ) (hr:Function.Injective row)
  (hh: ∀i,aF z (row i))
  (eb: ∀i,lower≤row i/\row i<lower+B)
  (ht:(B:ℝ)<z)
  (f1: ∀i,Composite (row i))
  {start finish:LatticePoint}
  (walk:ab.Walk start finish)
  (hB:2≤B)
  (h3:start.y≤lower)
  (f2:lower+B-1≤finish.y)
  (g1: ∀p,p∈walk.support->1<p.x/\1<p.y)
  (ho: ∀p,p∈walk.support-> am p):
  ∃e3 e4:LatticePoint, ∃ea:ab.Walk e3 e4,e3.y=lower/\e4.y=lower+B-1/\e3∈walk.support/\ ∃point:ι->LatticePoint, ∃q:ι->ℕ,(∀i,point i∈ea.support)/\(∀i,(point i).y=row i)/\(∀i,(q i).Prime)/\(∀i,z<(q i:ℝ))/\(∀i,(q i)∣(point i).x/\(q i)∣(point i).y)/\Function.Injective q:=by
 obtain ⟨e3,e4,ea,hstartRow,hfinishRow,hstartMem,hsubBand,hsubCoordinate,hsubBad⟩:=
  cV walk hB h3 f2
   g1 ho
 have h0: ∀i,e3.y≤row i:=by
  intro i
  rw [hstartRow]
  exact (eb i).1
 have g2: ∀i,row i≤e4.y:=by
  intro i
  rw [hfinishRow]
  have hu:=(eb i).2
  omega
 obtain ⟨point,q,h4,h5,h7,h6,hl,hn⟩:=
  cS row hr hh eb ht
   f1 ea h0 g2 hsubCoordinate hsubBad
 exact ⟨e3,e4,ea,hstartRow,hfinishRow,hstartMem,point,q,h4,h5,h7,h6,hl,hn⟩
theorem fB
  {ι:Type*} {z:ℝ} {lower B D f1:ℕ}
  (row:ι->ℕ) (hF:Function.Injective row)
  (ht: ∀i,aF z (row i))
  (ea: ∀i,lower≤row i/\row i<lower+B)
  (hH:(B:ℝ)<z)
  (f2: ∀i,Composite (row i))
  (hl: ∀x:ℕ,f1≤x-> ∃e4 e3:ℕ,e4<x/\x<e3/\e4<e3/\x≤e4+D/\e3≤x+D/\(∀y,a9 lower B {x:=e4,y:=y}->a1 {x:=e4,y:=y})/\(∀y,a9 lower B {x:=e3,y:=y}->a1 {x:=e3,y:=y}))
  {start finish:LatticePoint}
  (walk:ab.Walk start finish)
  (hB:2≤B)
  (h4:start.y≤lower)
  (g1:lower+B-1≤finish.y)
  (g2: ∀p,p∈walk.support->1<p.x/\1<p.y)
  (h5: ∀p,p∈walk.support->f1≤p.x)
  (hE: ∀p,p∈walk.support-> am p):
  ∃base:LatticePoint, ∃point:ι->LatticePoint, ∃q:ι->ℕ,base∈walk.support/\(∀i,Nat.dist (point i).x base.x≤2*D/\Nat.dist (point i).y base.y≤B)/\(∀i,(point i).y=row i)/\(∀i,(q i).Prime)/\(∀i,z<(q i:ℝ))/\(∀i,(q i)∣(point i).x/\(q i)∣(point i).y)/\Function.Injective q:=by
 obtain ⟨base,h6,eb,hbaseRow,hfinishRow,hbaseMem,hsubBand,hsubCoordinate,hsubBad⟩:=
  cV walk hB h4 g1
   g2 hE
 obtain ⟨e4,e3,hC,hu,hn,hwestNear,heastNear,safeWest,safeEast⟩:=hl base.x (h5 base hbaseMem)
 have h3: ∀i,base.y≤row i:=by
  intro i
  rw [hbaseRow]
  exact (ea i).1
 have h0: ∀i,row i≤h6.y:=by
  intro i
  rw [hfinishRow]
  have hJ:=(ea i).2
  omega
 obtain ⟨point,q,h7,hh,hr,ho,hv,hz⟩:=
  cS row hF ht ea hH
   f2 eb h3 h0 hsubCoordinate hsubBad
 have hA: ∀i,Nat.dist (point i).x base.x≤2*D/\
   Nat.dist (point i).y base.y≤B:=by
  intro i
  exact eB safeWest safeEast eb hC
   hu hn hsubBand hsubBad hwestNear heastNear (h7 i)
 exact ⟨base,point,q,hbaseMem,hA,hh,hr,ho,hv,hz⟩
end
end a4
end AlgebraicCorridorWalkInterval
section AlgebraicCorridorCrossingRestriction
namespace a4
noncomputable section
theorem ga {p q:LatticePoint} (h:a8 p q):q.y≤p.y+1:=by
 rcases h with h | h | h | h<;>omega
theorem jR
  {start finish:LatticePoint}
  (walk:ac.Walk start finish)
  {i j lower B:ℕ} (hij:i≤j)
  (f1: ∀k,i≤k->k≤j->a9 lower B (walk.getVert k)):
  ∃e3:ac.Walk (walk.getVert i) (walk.getVert j),(∀p,p∈e3.support-> a9 lower B p)/\e3.support⊆walk.support:=by
 let e3:=b0 walk i j hij
 refine ⟨e3, ?_,bw walk i j hij⟩
 ·intro p hp
  have h4:p∈walk.support:=bw walk i j hij hp
  obtain ⟨k,hk,h3⟩:=List.mem_iff_getElem.mp hp
  have e4:k≤ e3.length:=by
   have g1:k<e3.support.length:=hk
   simpa [SimpleGraph.Walk.length_support] using g1
  have g2:i≤ i+k:=Nat.le_add_right _ _
  have h0:i+k≤j:=by
   dsimp [e3,b0] at e4
   simp only [SimpleGraph.Walk.length_copy,SimpleGraph.Walk.take_length,SimpleGraph.Walk.drop_length] at e4
   omega
  have eb:e3.getVert k=p:=by
   rw [e3.getVert_eq_support_getElem e4]
   exact h3
  have ea:e3.getVert k=walk.getVert (i+k):=by
   dsimp [e3,b0]
   rw [SimpleGraph.Walk.getVert_copy,SimpleGraph.Walk.take_getVert,SimpleGraph.Walk.drop_getVert]
   congr
   omega
  have f2:p=walk.getVert (i+k):=eb.symm.trans ea
  rw [f2]
  exact f1 (i+k) g2 h0
theorem jG
  {start finish:LatticePoint}
  (walk:ac.Walk start finish)
  {lower B:ℕ} (hB:2≤B)
  (h7:start.y≤lower)
  (h6:lower+B-1≤finish.y):
  ∃f2 h4:LatticePoint, ∃ea:ac.Walk f2 h4,f2.y=lower/\h4.y=lower+B-1/\f2∈walk.support/\(∀p,p∈ea.support-> a9 lower B p)/\ea.support⊆walk.support:=by
 let upper:=lower+B-1
 have hM:lower<upper:=by
  dsimp [upper]
  omega
 have f1:
   ∃k,k≤walk.length/\upper≤(walk.getVert k).y:=by
  refine ⟨walk.length,Nat.le_refl _, ?_⟩
  simpa [upper] using h6
 let j:=Nat.find f1
 have hj:=Nat.find_spec f1
 have hQ:0<j:=by
  by_contra hnot
  have hu:j=0:=by omega
  have hN:upper≤ start.y:=by
   simpa [j,hu] using hj.2
  omega
 have h3: ∀k,k<j->(walk.getVert k).y<upper:=by
  intro k e4
  have hF:k≤walk.length:=le_trans (Nat.le_of_lt e4) hj.1
  have hnot:=Nat.find_min f1 e4
  push Not at hnot
  exact hnot hF
 have ho:
   a8 (walk.getVert (j-1)) (walk.getVert j):=by
  have h0:j-1<walk.length:=by omega
  have eb:=walk.adj_getVert_succ h0
  have hH:j-1+1=j:=by omega
  rw [hH] at eb
  exact eb
 have g2:(walk.getVert j).y=upper:=by
  have hR:=h3 (j-1) (by omega)
  have eb:=ga ho
  have hS:upper≤(walk.getVert j).y:=by
   simpa [j] using hj.2
  omega
 let e3:ℕ->Prop:=fun k=>(walk.getVert k).y≤lower
 let i:=Nat.findGreatest e3 j
 have hl:e3 0:=by
  dsimp [e3]
  simpa using h7
 have g1:e3 i:=Nat.findGreatest_spec (P:=e3) (Nat.zero_le j) hl
 have hij:i≤j:=Nat.findGreatest_le j
 have hC:i<j:=by
  by_contra hnot
  have hz:i=j:=by omega
  dsimp [e3] at g1
  rw [hz,g2] at g1
  omega
 have hn:
   a8 (walk.getVert i) (walk.getVert (i+1)):=by
  have h0:i<walk.length:=lt_of_lt_of_le hC hj.1
  exact walk.adj_getVert_succ h0
 have hK:lower<(walk.getVert (i+1)).y:=by
  have hnot:=Nat.findGreatest_is_greatest (P:=e3)
   (show i< i+1 by omega) (show i+1≤j by omega)
  dsimp [e3] at hnot
  omega
 have h5:(walk.getVert i).y=lower:=by
  dsimp [e3] at g1
  have eb:=ga hn
  omega
 have hv: ∀k,i≤k->k≤j->
   a9 lower B (walk.getVert k):=by
  intro k hJ e4
  constructor
  ·rcases eq_or_lt_of_le hJ with rfl | hA
   ·exact h5.ge
   ·have hnot:=Nat.findGreatest_is_greatest (P:=e3) hA e4
    dsimp [e3] at hnot
    omega
  ·rcases eq_or_lt_of_le e4 with rfl | hE
   ·rw [g2]
    dsimp [upper]
    omega
   ·have ht:=h3 k hE
    dsimp [upper] at ht
    omega
 obtain ⟨ea,hr,hh⟩:=jR walk hij hv
 exact ⟨walk.getVert i,walk.getVert j,ea,
  h5,by simpa [upper] using g2,walk.getVert_mem_support i,hr,hh⟩
theorem g6 {a b:LatticePoint}
  (w:ac.Walk a b) {lo hi:ℕ}
  (eb:lo<hi) (ha:a.y≤lo) (hb:hi≤b.y):
  ∃c d, ∃v:ac.Walk c d,c.y=lo/\d.y=hi/\(∀p∈v.support,lo≤p.y/\p.y≤hi)/\v.support⊆w.support:=by
 obtain ⟨c,d,v,hc,hd, _,hv,e3⟩:=
  jG w (lower:=lo) (B:=hi-lo+1)
   (by omega) ha (by omega)
 refine ⟨c,d,v,hc,by omega, ?_,e3⟩
 intro p hp
 have h:=hv p hp
 rcases h with ⟨e4,ea⟩
 exact ⟨e4,by omega⟩
theorem kL {a b:LatticePoint}
  (w:ac.Walk a b) {lo hi:ℕ}
  (ea:lo<hi) (ha:a.x≤lo) (hb:hi≤b.x):
  ∃c d, ∃v:ac.Walk c d,c.x=lo/\d.x=hi/\(∀p∈v.support,lo≤p.x/\p.x≤hi)/\v.support⊆w.support:=by
 obtain ⟨c,d,v,hc,hd,hv,e4⟩:=g6 (w.map bq) ea ha hb
 refine ⟨ag c,ag d,v.map bq,hc,hd, ?_, ?_⟩
 ·intro p hp
  obtain ⟨q,hq,e3⟩:=cm bq v hp
  rw [cv] at e3
  subst e3
  exact hv q hq
 ·intro p hp
  obtain ⟨q,hq,e3⟩:=cm bq v hp
  rw [cv] at e3
  subst e3
  have h:=e4 hq
  obtain ⟨r,hr,heq⟩:=cm bq w h
  rw [cv] at heq
  rw [<-heq,eX]
  exact hr
end
end a4
end AlgebraicCorridorCrossingRestriction
section AlgebraicCorridorBridgeIntersection
namespace a4
noncomputable section
theorem I.dA (Q T:I)
  (f1:0<Q.bottom) (f2:Q.bottom<Q.top)
  (g1:T.left<T.right)
  (hn:Q.left≤T.left) (hh:T.right≤Q.right)
  (ho:T.bottom≤Q.bottom) (hl:Q.top≤T.top)
  {a b c d:LatticePoint} (w:ac.Walk a b)
  (v:ac.Walk c d)
  (ha:a.x=Q.left) (hb:b.x=Q.right)
  (hc:c.y=T.bottom) (hd:d.y=T.top)
  (hw: ∀p∈w.support,Q.a6 p)
  (hv: ∀p∈v.support,T.a6 p):
  ∃p,p∈w.support/\p∈v.support:=by
 obtain ⟨a',b',w',g2,h0,eb,e4⟩:=
  kL w g1 (by omega) (by omega)
 obtain ⟨c',d',v',hc',h3,ea,e3⟩:=
  g6 v f2 (by omega) (by omega)
 let R:I:=⟨T.left,T.right,Q.bottom,Q.top,T.horizontal,Q.vertical⟩
 have h7: ∀p∈w'.support,R.a6 p:=by
  intro p hp
  exact ⟨(eb p hp).1,(eb p hp).2,(hw p (e4 hp)).2.2.1,(hw p (e4 hp)).2.2.2⟩
 have h6: ∀p∈v'.support,R.a6 p:=by
  intro p hp
  exact ⟨(hv p (e3 hp)).1,(hv p (e3 hp)).2.1,(ea p hp).1,(ea p hp).2⟩
 obtain ⟨p,h5,h4⟩:=R.jb
  f1 w' v' g2 h0 hc' h3 h7 h6
 exact ⟨p,e4 h5,e3 h4⟩
end
end a4
end AlgebraicCorridorBridgeIntersection
section AlgebraicCorridorAdjacentConnection
namespace a4.U
noncomputable section
theorem jZ {N α:ℝ} (h0:0≤α) {t u:ℕ}
  (e3:t≤u)
  (e4:(Z N α u).left≤(Z N α t).right)
  (eb:(Z N α u).left<(Z N α t).right)
  (hh:0<a0 N) (ht:a0 N<t)
  {a b c d e f:LatticePoint}
  (left:ap a b) (ea:ap c d)
  (right:ap e f)
  (ha:a.x=(Z N α t).left)
  (hb:b.x=(Z N α t).right)
  (he:e.x=(Z N α u).left)
  (hf:f.x=(Z N α u).right)
  (hc:c.y=(bb N α t u e3 e4).bottom)
  (hd:d.y=(bb N α t u e3 e4).top)
  (hl: ∀p∈left.walk.support,(Z N α t).a6 p)
  (hm: ∀p∈ea.walk.support,(bb N α t u e3 e4).a6 p)
  (hr: ∀p∈right.walk.support,(Z N α u).a6 p):
  ∃joined:ap a f, ∀p∈joined.walk.support,p∈left.walk.support\/p∈ea.walk.support\/p∈right.walk.support:=by
 have h3:=dL h0 e3
 obtain ⟨p,f1,f2⟩:=(Z N α t).dA
  (bb N α t u e3 e4)
  (by dsimp [Z];omega)
  (by dsimp [Z];omega) eb
  (by dsimp [Z,bb];omega) (by rfl)
  (by rfl) (by dsimp [Z,bb];omega)
  left.walk ea.walk ha hb hc hd hl hm
 obtain ⟨q,g2,g1⟩:=(Z N α u).dA
  (bb N α t u e3 e4)
  (by dsimp [Z];omega)
  (by dsimp [Z];omega) eb
  (by rfl) (by dsimp [Z,bb];omega)
  (by dsimp [Z,bb];omega) (by rfl)
  right.walk ea.walk he hf hc hd hr hm
 exact ex left ea right f1 f2 g1 g2
end
end a4.U
end AlgebraicCorridorAdjacentConnection
section AlgebraicCorridorAdjacentProduction
namespace a4.U
noncomputable section
theorem en: ∀ᶠ N:ℝ in Filter.atTop,12≤ a0 N/\ ∀α∈aA, ∀t:ℕ,N≤(t:ℝ)->a0 N<t/\a0 N≤ al α t:=by
 filter_upwards [ao,c2,cr 12] with N e3 eb g2
 have hpow:(1:ℝ)≤N^(9/10:ℝ):=
  Real.one_le_rpow e3.1.le (by norm_num)
 have hh:12≤ a0 N:=by
  have hr:(12:ℝ)≤ a0 N:=by nlinarith
  exact_mod_cast hr
 refine ⟨hh, ?_⟩
 intro α g1 t ht
 have f1:(a0 N:ℝ)<t:=by
  have h:=eb.2.1
  linarith [e3.1]
 have e4:a0 N<t:=by exact_mod_cast f1
 have ea:(1:ℝ)≤α:=by
  have h:(4/3:ℝ)<α:=g1.1
  linarith
 have f2:t≤ al α t:=Nat.le_floor (by
  have h:=mul_le_mul_of_nonneg_right ea (show (0:ℝ)≤t by positivity)
  simpa using h)
 exact ⟨e4,e4.le.trans f2⟩
theorem iI: ∀ᶠ N:ℝ in Filter.atTop, ∀α∈aA,bi N α-> ∀t u:ℕ,N≤(t:ℝ)->(u:ℝ)≤2*N->t≤u->u-t≤ aH N-> ∀{a b e f:LatticePoint} (left:ap a b)
    (right:ap e f),a.x=(Z N α t).left->b.x=(Z N α t).right->e.x=(Z N α u).left->f.x=(Z N α u).right->(∀p∈left.walk.support,(Z N α t).a6 p)->(∀p∈right.walk.support,(Z N α u).a6 p)->
   ∃joined:ap a f, ∀p∈joined.walk.support,aB N α p:=by
 filter_upwards [en,hY,ct,fq] with N eb hh g2 h3
 intro α e3 h5 t u ht hu e4 f1 a b e f left right ha hb he hf hl hr
 have h0:(t:ℝ)≤u:=by exact_mod_cast e4
 have f2:(t:ℝ)≤2*N:=h0.trans hu
 have h7:N≤(u:ℝ):=ht.trans h0
 obtain ⟨ho,g1⟩:=eb.2 α e3 t ht
 obtain ⟨ea,hv⟩:=fH e3 e4 f1 eb.1 g1
 have hz:(12:ℝ)≤ a0 N:=by exact_mod_cast eb.1
 have h6:(Z N α u).left<(Z N α t).right:=by
  have hR:((Z N α u).left:ℝ)<
    (Z N α t).right:=by linarith
  exact_mod_cast hR
 obtain ⟨c,d,hc,hd,w,hw⟩:=hh α e3 h5 t u ht f2 e4 ea f1 g1
 let h4:ap c d:=⟨w,fun p hp=>(hw p hp).2⟩
 have hn:0≤α:=by
  have h:(4/3:ℝ)<α:=e3.1
  linarith
 obtain ⟨joined,hj⟩:=jZ hn e4 ea h6
  (by omega) ho left h4 right ha hb he hf hc hd hl
   (fun p hp=>(hw p hp).1) hr
 refine ⟨joined, ?_⟩
 intro p hp
 rcases hj p hp with hp | hp | hp
 ·exact (g2 α e3 t ht f2 p (hl p hp)).1
 ·exact h3 α e3 t u ht f2 e4 ea f1 p (hw p hp).1
 ·exact (g2 α e3 u h7 hu p (hr p hp)).1
end
end a4.U
end AlgebraicCorridorAdjacentProduction
section AlgebraicCorridorHeightGrid
namespace a4.U
def cK (N s:ℕ):ℕ:=N/s+if N%s=0 then 0 else 1
def aL (N s i:ℕ):ℕ:=min (N+i*s) (2*N)
theorem dK (N s i:ℕ):N≤aL N s i/\aL N s i≤2*N:=by
 dsimp [aL]
 omega
@[simp] theorem mX (N s:ℕ):aL N s 0=N:=by
 simp [aL]
 omega
theorem ls (N s i:ℕ):aL N s i≤aL N s (i+1)/\aL N s (i+1)-aL N s i≤ s:=by
 simp only [aL,Nat.add_mul,Nat.one_mul]
 omega
theorem lr (N s:ℕ) (hs:0<s):aL N s (cK N s)=2*N:=by
 have e4:=Nat.mod_lt N hs
 have hdiv:=Nat.mod_add_div N s
 have e3:N≤cK N s*s:=by
  unfold cK
  split_ifs with h
  ·simp only [Nat.add_zero]
   nlinarith
  ·simp only [Nat.add_mul,Nat.one_mul]
   nlinarith
 dsimp [aL]
 omega
theorem mM (N s i:ℕ) (hi:i<cK N s):aL N s i=N+i*s/\N+i*s<2*N:=by
 have hdiv:=Nat.mod_add_div N s
 have e4:i*s<N:=by
  unfold cK at hi
  split_ifs at hi with h
  ·have e3:i+1≤N/s:=by omega
   have hmul:=Nat.mul_le_mul_right s e3
   have hs:0<s:=by
    by_contra hn
    have hz:s=0:=by omega
    simp [hz] at hi
   simp only [Nat.add_mul,Nat.one_mul] at hmul
   nlinarith
  ·have e3:i≤N/s:=by omega
   have hmul:=Nat.mul_le_mul_right s e3
   have ea:0<N%s:=by omega
   nlinarith
 constructor
 ·exact min_eq_left (by omega)
 ·omega
end a4.U
end AlgebraicCorridorHeightGrid
section AlgebraicCorridorFiniteChain
namespace a4
noncomputable section
theorem jQ (P:LatticePoint->Prop)
  (a b:ℕ->LatticePoint) (e3: ∀i,ap (a i) (b i))
  (hc: ∀i p,p∈(e3 i).walk.support->P p)
  (e4: ∀i, ∃v:ap (a i) (b (i+1)), ∀p∈v.walk.support,P p):
  ∀n, ∃v:ap (b 0) (b n), ∀p∈v.walk.support,P p:=by
 intro n
 induction n with
 | zero=>
   refine ⟨⟨SimpleGraph.Walk.nil, ?_⟩, ?_⟩
   ·intro p hp
    have he:p=b 0:=by simpa using hp
    subst p
    exact (e3 0).safe _ (e3 0).walk.end_mem_support
   ·intro p hp
    have he:p=b 0:=by simpa using hp
    subst p
    exact hc 0 _ (e3 0).walk.end_mem_support
 | succ n ih=>
   obtain ⟨v,hv⟩:=ih
   obtain ⟨link,e4⟩:=e4 n
   let w:=(v.walk.append (e3 n).walk.reverse).append link.walk
   have ea: ∀p∈w.support,
     p∈v.walk.support\/p∈(e3 n).walk.support\/p∈link.walk.support:=by
    intro p hp
    simp only [w,SimpleGraph.Walk.mem_support_append_iff,SimpleGraph.Walk.support_reverse,List.mem_reverse] at hp
    tauto
   have eb: ∀p∈w.support,a1 p:=by
    intro p hp
    rcases ea p hp with hp | hp | hp
    ·exact v.safe p hp
    ·exact (e3 n).safe p hp
    ·exact link.safe p hp
   refine ⟨⟨w,eb⟩, ?_⟩
   intro p hp
   rcases ea p hp with hp | hp | hp
   ·exact hv p hp
   ·exact hc n p hp
   ·exact e4 p hp
namespace U
theorem iy: ∀ᶠ N:ℝ in Filter.atTop, ∀α∈aA,bi N α-> ∀M:ℕ,(M:ℝ)=N-> ∀(a b:ℕ->LatticePoint) (e3: ∀i,ap (a i) (b i)),(∀i,(a i).x=(Z N α (aL M (aH N) i)).left)->(∀i,(b i).x=(Z N α (aL M (aH N) i)).right)->(∀i p,p∈(e3 i).walk.support->(Z N α (aL M (aH N) i)).a6 p)-> ∀n, ∃v:ap (b 0) (b n), ∀p∈v.walk.support,aB N α p:=by
 filter_upwards [iI,ct] with N f1 g1
 intro α eb f2 M hM a b e3 ha hb hc
 have ea (i:ℕ):N≤(aL M (aH N) i:ℝ):=by
  conv_lhs=>rw [<-hM]
  exact_mod_cast (dK M (aH N) i).1
 have e4 (i:ℕ):(aL M (aH N) i:ℝ)≤2*N:=by
  conv_rhs=>rw [<-hM]
  exact_mod_cast (dK M (aH N) i).2
 apply jQ (aB N α) a b e3
 ·intro i p hp
  exact (g1 α eb _ (ea i) (e4 i) p (hc i p hp)).1
 ·intro i
  obtain ⟨g2,h0⟩:=ls M (aH N) i
  exact f1 α eb f2 _ _ (ea i) (e4 (i+1)) g2 h0
   (e3 i) (e3 (i+1)) (ha i) (hb i) (ha (i+1)) (hb (i+1))
   (hc i) (hc (i+1))
theorem jx: ∀ᶠ N:ℝ in Filter.atTop, ∀α∈aA,bi N α-> ∀M:ℕ,(M:ℝ)=N-> ∃(a b:ℕ->LatticePoint) (e3: ∀i,ap (a i) (b i)),(∀i,(a i).x=(Z N α (aL M (aH N) i)).left)/\(∀i,(b i).x=(Z N α (aL M (aH N) i)).right)/\(∀i p,p∈(e3 i).walk.support->(Z N α (aL M (aH N) i)).a6 p)/\ ∀n, ∃v:ap (b 0) (b n), ∀p∈v.walk.support,aB N α p:=by
 filter_upwards [iy,iv] with N eb f1
 intro α ea e4 M hM
 have hex (i:ℕ):
   (Z N α (aL M (aH N) i)).aO:=by
  apply f1 α ea e4
  ·conv_lhs=>rw [<-hM]
   exact_mod_cast (dK M (aH N) i).1
  ·conv_rhs=>rw [<-hM]
   exact_mod_cast (dK M (aH N) i).2
 choose a b ha hb w hw using hex
 let e3 (i:ℕ):ap (a i) (b i):=
  ⟨w i,fun p hp=>(hw i p hp).2⟩
 have hc: ∀i p,p∈(e3 i).walk.support->(Z N α (aL M (aH N) i)).a6 p:=
  fun i p hp=>(hw i p hp).1
 exact ⟨a,b,e3,ha,hb,hc,eb α ea e4 M hM a b e3 ha hb hc⟩
end U
end
end a4
end AlgebraicCorridorFiniteChain
section AlgebraicCorridorDyadicComparison
namespace a4.U
noncomputable section
open Filter Set
def bD (t:ℝ):ℝ:=t/(20000*Real.log t)
theorem k0 {t:ℝ} (ht:0<t)
  (e3:0<Real.log t):
  HasDerivAt bD
   ((Real.log t-1)/(20000*(Real.log t)^2)) t:=by
 have h:=(hasDerivAt_id t).div ((Real.hasDerivAt_log ht.ne').const_mul 20000)
  (show 20000*Real.log t≠0 by positivity)
 have hf:bD=(id/fun y=>20000*Real.log y):=by
  funext y
  simp [bD]
 rw [hf]
 refine h.congr_deriv ?_
 have ea:t≠0:=ht.ne'
 have e4:Real.log t≠0:=e3.ne'
 simp only [id]
 field_simp
theorem iZ {t:ℝ} (e4:2≤Real.log t):0<(Real.log t-1)/(20000*(Real.log t)^2)/\(Real.log t-1)/(20000*(Real.log t)^2)<1/2:=by
 have e3:0<20000*(Real.log t)^2:=by positivity
 constructor
 ·exact div_pos (by linarith) e3
 ·apply (div_lt_iff₀ e3).mpr
  nlinarith [sq_nonneg (Real.log t-1)]
theorem k6 {a b:ℝ}
  (ha:Real.exp 2≤a) (hab:a<b):
  0<bD b-bD a/\bD b-bD a<(b-a)/2:=by
 have e3 (x:ℝ) (hx:a≤x):0<x/\2≤Real.log x:=by
  have hp:0<x:=(Real.exp_pos 2).trans_le (ha.trans hx)
  refine ⟨hp, ?_⟩
  have h:=Real.log_le_log (Real.exp_pos 2) (ha.trans hx)
  simpa using h
 have ea (x:ℝ) (hx:a≤x):=
  k0 (e3 x hx).1 (by linarith [(e3 x hx).2])
 have eb:ContinuousOn bD (Icc a b):=
  fun x hx=>(ea x hx.1).continuousAt.continuousWithinAt
 obtain ⟨c,hc,heq⟩:=exists_hasDerivAt_eq_slope bD
  (fun t=>(Real.log t-1)/(20000*(Real.log t)^2)) hab eb
  (fun x hx=>ea x hx.1.le)
 have e4:=iZ (e3 c hc.1.le).2
 rw [heq] at e4
 have hd:0<b-a:=sub_pos.mpr hab
 exact ⟨by have h:=(lt_div_iff₀ hd).mp e4.1;linarith,
  by have h:=(div_lt_iff₀ hd).mp e4.2;linarith⟩
theorem gb {N:ℝ} (hN:0<N):N*a7 N=Real.exp (O N-bD (O N)):=by
 rw [Real.exp_sub,bZ hN]
 simp only [a7,bD,L,Real.exp_neg,div_eq_mul_inv,neg_mul]
theorem iO: ∀ᶠ N:ℝ in atTop,Real.sqrt 2<(2*N*a7 (2*N))/(N*a7 N)/\(2*N*a7 (2*N))/(N*a7 N)<2:=by
 filter_upwards [ao,b2.eventually_ge_atTop (Real.exp 2)] with N ea eb
 have hN:0<N:=zero_lt_one.trans ea.1
 have e3:O (2*N)=Real.log 2+O N:=by
  exact Real.log_mul (by norm_num) hN.ne'
 have f1:0<Real.log 2:=Real.log_pos (by norm_num)
 have e4:=k6 eb (show O N<O (2*N) by
  rw [e3];linarith)
 rw [gb (by positivity:0<2*N),gb hN,<-Real.exp_sub]
 constructor
 ·rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (by norm_num:(0:ℝ)<2)]
  apply Real.exp_lt_exp.mpr
  rw [e3] at e4⊢
  linarith
 ·conv_rhs=>rw [<-Real.exp_log (by norm_num:(0:ℝ)<2)]
  apply Real.exp_lt_exp.mpr
  rw [e3] at e4⊢
  linarith
theorem fn: ∀ᶠ N:ℝ in atTop,a0 N≤ a0 (2*N)/\a0 (2*N)≤3*a0 N:=by
 filter_upwards [iO,c2,ao] with N e3 e4 eb
 have hN:0<N:=zero_lt_one.trans eb.1
 have hw:0<N*a7 N:=mul_pos hN (Real.exp_pos _)
 have ea:(1:ℝ)<Real.sqrt 2:=(Real.lt_sqrt (by norm_num)).mpr (by norm_num)
 have f2:=(lt_div_iff₀ hw).mp (ea.trans e3.1)
 have f1:=(div_lt_iff₀ hw).mp e3.2
 constructor
 ·apply Nat.floor_mono
  linarith
 ·have hf:(a0 (2*N):ℝ)≤2*N*a7 (2*N)/100:=Nat.floor_le (by have hr:0<a7 (2*N):=Real.exp_pos _;positivity)
  have hf':N*a7 N/100<(a0 N:ℝ)+1:=Nat.lt_floor_add_one _
  have hh:(10:ℝ)≤ a0 N:=by exact_mod_cast e4.1
  have hr:(a0 (2*N):ℝ)≤3*(a0 N:ℝ):=
   by nlinarith
  exact_mod_cast hr
theorem jT: ∀ᶠ N:ℝ in atTop,(2*N)^(9/10:ℝ)<2*(a0 N:ℝ)+1:=by
 filter_upwards [ao,cr 2] with N e3 ea
 have hN:0≤N:=(zero_lt_one.trans e3.1).le
 have e4:(2:ℝ)^(9/10:ℝ)≤2:=by
  have h:=Real.rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ)≤2)
   (by norm_num:(9/10:ℝ)≤1)
  simpa using h
 rw [Real.mul_rpow (by norm_num:(0:ℝ)≤2) hN]
 have h:=mul_le_mul_of_nonneg_right e4 (Real.rpow_nonneg hN (9/10:ℝ))
 have hh:(0:ℝ)≤ a0 N:=by positivity
 linarith
end
end a4.U
end AlgebraicCorridorDyadicComparison
section AlgebraicCorridorCrossScaleBridge
namespace a4.U
noncomputable section
open Filter
def aR (N α:ℝ) (t:ℕ):I where
 left:=(Z N α t).left
 right:=(Z N α t).right
 bottom:=(Z (2*N) α t).bottom
 top:=(Z (2*N) α t).top
 horizontal:=(Z N α t).horizontal
 vertical:=(Z (2*N) α t).vertical
theorem fQ {N α:ℝ} {t:ℕ}
  (hh:a0 N≤ a0 (2*N)) {p:LatticePoint}
  (hp:(aR N α t).a6 p):
  (Z (2*N) α t).a6 p:=by
 rcases hp with ⟨hl,hr,hb,ht⟩
 dsimp [I.a6,aR,Z] at hl hr hb ht⊢
 exact ⟨by omega,by omega,hb,ht⟩
theorem iw: ∀ᶠ N:ℝ in atTop, ∀α∈aA,bi (2*N) α-> ∀t:ℕ,(t:ℝ)=2*N->(aR N α t).bm:=by
 have e3:Tendsto (fun N:ℝ=>2*N) atTop atTop:=
  tendsto_id.const_mul_atTop (by norm_num)
 filter_upwards [fn,jT,c2,e3.eventually en,e3.eventually ct,ao] with N hcomp eb g1 f2 f1 g2
 intro α e4 ea t ht
 have hN:0<N:=zero_lt_one.trans g2.1
 have h0:a0 N≤ al α t:=hcomp.1.trans (f2.2 α e4 t ht.ge).2
 have hc: ∀p,(aR N α t).a6 p->aB (2*N) α p:=by
  intro p hp
  exact (f1 α e4 t ht.ge (by linarith) p
   (fQ hcomp.1 hp)).1
 apply (ea (aR N α t) hc).2
 ·dsimp [aR,Z]
  have hh:=g1.1
  omega
 ·have heq:(aR N α t).right-(aR N α t).left+1=2*a0 N+1:=by
   dsimp [aR,Z]
   omega
  rw [heq]
  exact_mod_cast eb.le
end
end a4.U
end AlgebraicCorridorCrossScaleBridge
section AlgebraicCorridorCrossScaleConnection
namespace a4.U
noncomputable section
open Filter
theorem k8 {N α:ℝ} {t:ℕ}
  (hh:a0 N≤ a0 (2*N)) {p:LatticePoint}
  (hp:(Z N α t).a6 p):
  (Z (2*N) α t).a6 p:=by
 rcases hp with ⟨hl,hr,hb,ht⟩
 dsimp [I.a6,Z] at hl hr hb ht⊢
 exact ⟨by omega,by omega,by omega,by omega⟩
theorem ku {N α:ℝ} {t:ℕ}
  (hh:0<a0 N)
  (g1:a0 N≤ a0 (2*N))
  (ht:a0 (2*N)<t)
  {a b c d e f:LatticePoint}
  (left:ap a b) (e3:ap c d)
  (right:ap e f)
  (ha:a.x=(Z N α t).left)
  (hb:b.x=(Z N α t).right)
  (he:e.x=(Z (2*N) α t).left)
  (hf:f.x=(Z (2*N) α t).right)
  (hc:c.y=(aR N α t).bottom)
  (hd:d.y=(aR N α t).top)
  (hl: ∀p∈left.walk.support,(Z N α t).a6 p)
  (hm: ∀p∈e3.walk.support,(aR N α t).a6 p)
  (hr: ∀p∈right.walk.support,(Z (2*N) α t).a6 p):
  ∃joined:ap a f, ∀p∈joined.walk.support,p∈left.walk.support\/p∈e3.walk.support\/p∈right.walk.support:=by
 have e4:(aR N α t).left<(aR N α t).right:=by
  dsimp [aR,Z]
  omega
 obtain ⟨p,ea,eb⟩:=(Z N α t).dA
  (aR N α t)
  (by dsimp [Z];omega) (by dsimp [Z];omega)
  e4 (by rfl) (by rfl)
  (by dsimp [aR,Z];omega)
  (by dsimp [aR,Z];omega)
  left.walk e3.walk ha hb hc hd hl hm
 obtain ⟨q,f2,f1⟩:=(Z (2*N) α t).dA
  (aR N α t)
  (by dsimp [Z];omega) (by dsimp [Z];omega)
  e4
  (by dsimp [aR,Z];omega)
  (by dsimp [aR,Z];omega) (by rfl) (by rfl)
  right.walk e3.walk he hf hc hd hr hm
 exact ex left e3 right ea eb f1 f2
theorem ix: ∀ᶠ N:ℝ in atTop, ∀α∈aA,bi (2*N) α-> ∀t:ℕ,(t:ℝ)=2*N-> ∀{a b e f:LatticePoint} (left:ap a b)
    (right:ap e f),a.x=(Z N α t).left->b.x=(Z N α t).right->e.x=(Z (2*N) α t).left->f.x=(Z (2*N) α t).right->(∀p∈left.walk.support,(Z N α t).a6 p)->(∀p∈right.walk.support,(Z (2*N) α t).a6 p)->
   ∃joined:ap a f, ∀p∈joined.walk.support,aB (2*N) α p:=by
 have e4:Tendsto (fun N:ℝ=>2*N) atTop atTop:=
  tendsto_id.const_mul_atTop (by norm_num)
 filter_upwards [iw,fn,c2,e4.eventually en,e4.eventually ct,ao] with N g2 hcomp h0 f2 f1 h3
 intro α e3 eb t ht a b e f left right ha hb he hf hl hr
 obtain ⟨c,d,hc,hd,w,hw⟩:=g2 α e3 eb t ht
 let ea:ap c d:=⟨w,fun p hp=>(hw p hp).2⟩
 have g1:a0 (2*N)<t:=(f2.2 α e3 t ht.ge).1
 have hh:0<a0 N:=by have h:=h0.1;omega
 obtain ⟨joined,hj⟩:=ku hh hcomp.1 g1
  left ea right ha hb he hf hc hd hl (fun p hp=>(hw p hp).1) hr
 refine ⟨joined, ?_⟩
 intro p hp
 apply (f1 α e3 t ht.ge (by linarith [h3.1]) p ?_).1
 rcases hj p hp with hp | hp | hp
 ·exact k8 hcomp.1 (hl p hp)
 ·exact fQ hcomp.1 (hw p hp).1
 ·exact hr p hp
end
end a4.U
end AlgebraicCorridorCrossScaleConnection
section AlgebraicCorridorScalePiece
namespace a4.U
noncomputable section
open Filter
structure cE (N α:ℝ) (M:ℕ) where
 firstLeft:LatticePoint
 firstRight:LatticePoint
 lastLeft:LatticePoint
 lastRight:LatticePoint
 first:ap firstLeft firstRight
 last:ap lastLeft lastRight
 first_left:firstLeft.x=(Z N α M).left
 first_right:firstRight.x=(Z N α M).right
 last_left:lastLeft.x=(Z N α (2*M)).left
 last_right:lastRight.x=(Z N α (2*M)).right
 first_contains: ∀p∈first.walk.support,(Z N α M).a6 p
 last_contains: ∀p∈last.walk.support,(Z N α (2*M)).a6 p
 spine:ap firstRight lastRight
 spine_corridor: ∀p∈spine.walk.support,aB N α p
theorem ka: ∀ᶠ N:ℝ in atTop, ∀α∈aA,bi N α-> ∀M:ℕ,(M:ℝ)=N->Nonempty (cE N α M):=by
 filter_upwards [jx,c2]
  with N ea f1
 intro α f2 e4 M hM
 obtain ⟨a,b,e3,ha,hb,hc,eb⟩:=ea α f2 e4 M hM
 let k:=cK M (aH N)
 have hk:aL M (aH N) k=2*M:=lr M (aH N) f1.2.2
 obtain ⟨path,hp⟩:=eb k
 exact ⟨{
  firstLeft:=a 0
  firstRight:=b 0
  lastLeft:=a k
  lastRight:=b k
  first:=e3 0
  last:=e3 k
  first_left:=by simpa using ha 0
  first_right:=by simpa using hb 0
  last_left:=by simpa only [hk] using ha k
  last_right:=by simpa only [hk] using hb k
  first_contains:=by simpa using hc 0
  last_contains:=by simpa only [hk] using hc k
  spine:=path
  spine_corridor:=hp}⟩
theorem jV: ∀ᶠ N:ℝ in atTop, ∀α∈aA,bi (2*N) α-> ∀M:ℕ,(M:ℝ)=N-> ∀(small:cE N α M) (e3:cE (2*N) α (2*M)), ∃v:ap small.firstRight e3.firstRight, ∀p∈v.walk.support,aB N α p\/aB (2*N) α p:=by
 filter_upwards [ix,ct,ao] with N f1 g1 h0
 intro α eb f2 M hM small e3
 have ht:((2*M:ℕ):ℝ)=2*N:=by simp [hM]
 obtain ⟨e4,hb⟩:=f1 α eb f2 (2*M) ht small.last e3.first
  small.last_left small.last_right e3.first_left e3.first_right
  small.last_contains e3.first_contains
 let w:=(small.spine.walk.append small.last.walk.reverse).append e4.walk
 have ea: ∀p∈w.support,
   p∈small.spine.walk.support\/p∈small.last.walk.support\/p∈e4.walk.support:=by
  intro p hp
  simp only [w,SimpleGraph.Walk.mem_support_append_iff,SimpleGraph.Walk.support_reverse,List.mem_reverse] at hp
  tauto
 have g2: ∀p∈w.support,a1 p:=by
  intro p hp
  rcases ea p hp with hp | hp | hp
  ·exact small.spine.safe p hp
  ·exact small.last.safe p hp
  ·exact e4.safe p hp
 refine ⟨⟨w,g2⟩, ?_⟩
 intro p hp
 rcases ea p hp with hp | hp | hp
 ·exact Or.inl (small.spine_corridor p hp)
 ·exact Or.inl ((g1 α eb (2*M) (by linarith [h0.1]) ht.le p
   (small.last_contains p hp)).1)
 ·exact Or.inr (hb p hp)
end
end a4.U
end AlgebraicCorridorScalePiece
section AlgebraicCorridorDyadicChain
namespace a4.U
noncomputable section
open Filter
theorem j9: ∀ᶠ N:ℝ in atTop, ∀α∈aA, ∀N':ℝ,N'=2*N->bi N' α-> ∀M M':ℕ,(M:ℝ)=N->M'=2*M-> ∀(small:cE N α M) (e3:cE N' α M'), ∃v:ap small.firstRight e3.firstRight, ∀p∈v.walk.support,aB N α p\/aB N' α p:=by
 filter_upwards [jV] with N h
 intro α ea N' f1 e4 M M' hM eb small e3
 subst N'
 subst M'
 exact h α ea e4 M hM small e3
structure dd (α:ℝ) where
 base:ℕ
 endpoint:ℕ->LatticePoint
 segment: ∀n,ap (endpoint n) (endpoint (n+1))
 segment_corridor: ∀n p,p∈(segment n).walk.support->aB (aj (base+n)) α p\/aB (aj (base+(n+1))) α p
 endpoint_lower: ∀n,aj (base+n)≤((endpoint n).x:ℝ)
theorem kq {α:ℝ}
  (e4:α∈aA)
  (f2: ∀ᶠ j:ℕ in atTop,bi (aj j) α):
  Nonempty (dd α):=by
 have ea:Tendsto aj atTop atTop:=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:ℝ)<2)
 obtain ⟨J,hJ⟩:=eventually_atTop.mp
  ((ea.eventually ka).and
   ((ea.eventually j9).and f2))
 have hcast (n:ℕ):((2^(J+n):ℕ):ℝ)=aj (J+n):=by
  simp [aj]
 let e3 (n:ℕ):cE (aj (J+n)) α (2^(J+n)):=
  Classical.choice ((hJ (J+n) (by omega)).1 α e4
   (hJ (J+n) (by omega)).2.2 (2^(J+n)) (hcast n))
 have g2 (n:ℕ):aj (J+(n+1))=2*aj (J+n):=by
  simp only [aj,<-Nat.add_assoc,pow_succ]
  ring
 have g1 (n:ℕ):(2:ℕ)^(J+(n+1))=2*2^(J+n):=by
  simp only [<-Nat.add_assoc,pow_succ]
  omega
 have eb (n:ℕ): ∃v:ap (e3 n).firstRight (e3 (n+1)).firstRight,
   ∀p∈v.walk.support,aB (aj (J+n)) α p\/aB (aj (J+(n+1))) α p:=by
  exact (hJ (J+n) (by omega)).2.1 α e4 _ (g2 n)
   (hJ (J+(n+1)) (by omega)).2.2 _ _ (hcast n) (g1 n)
   (e3 n) (e3 (n+1))
 choose segment f1 using eb
 refine ⟨⟨J,fun n=>(e3 n).firstRight,segment,f1, ?_⟩⟩
 intro n
 have h0:(1:ℝ)≤α:=by
  have h:(4/3:ℝ)<α:=e4.1
  linarith
 have hc:2^(J+n)≤ al α (2^(J+n)):=Nat.le_floor (by
  have h:=mul_le_mul_of_nonneg_right h0
   (show (0:ℝ)≤((2^(J+n):ℕ):ℝ) by positivity)
  simpa using h)
 rw [(e3 n).first_right]
 change aj (J+n)≤
  ((al α (2^(J+n))+a0 (aj (J+n)):ℕ):ℝ)
 rw [<-hcast n]
 exact_mod_cast hc.trans (Nat.le_add_right _ _)
end
end a4.U
end AlgebraicCorridorDyadicChain
section AlgebraicCorridorOriginalClose
namespace a4.U
noncomputable section
open Filter MeasureTheory
theorem dd.lE {α:ℝ} (chain:dd α):Tendsto (fun n=>aj (chain.base+n)) atTop atTop:=by
 have e3:Tendsto (fun n:ℕ=>chain.base+n) atTop atTop:=by
  apply tendsto_atTop.mpr
  intro b
  exact eventually_atTop.mpr ⟨b,fun n hn=>by omega⟩
 exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:ℝ)<2)).comp e3
theorem dd.lz {α:ℝ} (chain:dd α):Erdos1212FullClose:=by
 apply gT (chain.endpoint 0)
  chain.endpoint rfl chain.segment
 ·exact (chain.segment 0).safe _ (chain.segment 0).walk.start_mem_support
 ·intro bound
  obtain ⟨n,hn⟩:=(chain.lE.eventually_ge_atTop (bound:ℝ)).exists
  refine ⟨n,Or.inl ?_⟩
  exact_mod_cast hn.trans (chain.endpoint_lower n)
theorem jv {α:ℝ} (e4:α∈aA)
  (e3: ∀ᶠ j:ℕ in atTop,bi (aj j) α):Erdos1212FullClose:=(kq e4 e3).some.lz
end
end a4.U
end AlgebraicCorridorOriginalClose
section E1212Glue
namespace a4
theorem d6 {n:ℕ} (h1:1<n) (hp: ¬n.Prime):Composite n:=by
 refine ⟨n.minFac,n/n.minFac,(Nat.minFac_prime (by omega)).one_lt, ?_,(Nat.mul_div_cancel' (Nat.minFac_dvd n)).symm⟩
 have e4:n.minFac<n:=(Nat.not_prime_iff_minFac_lt (by omega)).mp hp
 by_contra h
 push_neg at h
 have e3:=Nat.mul_div_cancel' (Nat.minFac_dvd n)
 have h2:n.minFac*(n/n.minFac)≤n.minFac*1:=Nat.mul_le_mul_left _ h
 omega
theorem d3 {n:ℕ} (h:Composite n): ¬n.Prime:=by
 obtain ⟨a,b,ha,hb,rfl⟩:=h
 exact Nat.not_prime_mul (by omega) (by omega)
theorem bW (p:LatticePoint):a1 p↔
  (Nat.gcd p.x p.y=1/\1< min p.x p.y/\(¬p.x.Prime\/ ¬p.y.Prime)):=by
 constructor
 ·rintro ⟨hx,hy,hv,hc⟩
  refine ⟨hv,lt_min hx hy, ?_⟩
  rcases hc with hc | hc
  ·exact Or.inl (d3 hc)
  ·exact Or.inr (d3 hc)
 ·rintro ⟨hv,hm,hc⟩
  have hx:1<p.x:=(lt_min_iff.mp hm).1
  have hy:1<p.y:=(lt_min_iff.mp hm).2
  refine ⟨hx,hy,hv, ?_⟩
  rcases hc with hc | hc
  ·exact Or.inl (d6 hx hc)
  ·exact Or.inr (d6 hy hc)
def G4:SimpleGraph (ℕ×ℕ):=SimpleGraph.fromRel fun p q:ℕ×ℕ=>
 (p.1=q.1/\(p.2+1=q.2\/q.2+1=p.2))\/(p.2=q.2/\(p.1+1=q.1\/q.1+1=p.1))
def b8:ac→g G4 where
 toFun p:=(p.x,p.y)
 map_rel':=by
  intro p q h
  change a8 p q at h
  unfold a8 at h
  simp only [G4,SimpleGraph.fromRel_adj,ne_eq,Prod.mk.injEq]
  omega
def b7:G4→g ac where
 toFun p:=⟨p.1,p.2⟩
 map_rel':=by
  intro p q h
  simp only [G4,SimpleGraph.fromRel_adj,ne_eq,Prod.ext_iff] at h
  change a8 _ _
  unfold a8
  dsimp only
  omega
@[simp] theorem lR (p:LatticePoint):b8 p=(p.x,p.y):=rfl
@[simp] theorem lP (p:ℕ×ℕ):b7 p=⟨p.1,p.2⟩:=rfl
theorem dc {a b:LatticePoint} (w:ac.Walk a b) (p:ℕ×ℕ)
  (hp:p∈(w.map b8).support): ∃q∈w.support,(q.x,q.y)=p:=by
 rw [SimpleGraph.Walk.support_map,List.mem_map] at hp
 exact hp
theorem db {a b:ℕ×ℕ} (w:G4.Walk a b) (p:LatticePoint)
  (hp:p∈(w.map b7).support): ∃q∈w.support,(⟨q.1,q.2⟩:LatticePoint)=p:=by
 rw [SimpleGraph.Walk.support_map,List.mem_map] at hp
 exact hp
theorem gn (R:I) (h:R.aO): ∃(u v:ℕ×ℕ) (w:G4.Walk u v),u.1=R.left/\v.1=R.right/\ ∀p∈w.support,(R.left≤p.1/\p.1≤R.right/\R.bottom≤p.2/\p.2≤R.top)/\(Nat.gcd p.1 p.2=1/\1< min p.1 p.2/\(¬p.1.Prime\/ ¬p.2.Prime)):=by
 obtain ⟨a,c,ha,hc,w,hw⟩:=h
 refine ⟨b8 a,b8 c,w.map b8,ha,hc, ?_⟩
 intro p hp
 obtain ⟨q,hq,rfl⟩:=dc w p hp
 obtain ⟨hr,hs⟩:=hw q hq
 exact ⟨hr,(bW q).mp hs⟩
theorem gm (R:I)
  (h: ∃(u v:ℕ×ℕ) (w:G4.Walk u v),u.1=R.left/\v.1=R.right/\ ∀p∈w.support,(R.left≤p.1/\p.1≤R.right/\R.bottom≤p.2/\p.2≤R.top)/\(Nat.gcd p.1 p.2=1/\1< min p.1 p.2/\(¬p.1.Prime\/ ¬p.2.Prime))):
  R.aO:=by
 obtain ⟨u,v,w,hu,hv,hw⟩:=h
 refine ⟨b7 u,b7 v,hu,hv,w.map b7, ?_⟩
 intro p hp
 obtain ⟨q,hq,rfl⟩:=db w p hp
 obtain ⟨hr,hg⟩:=hw q hq
 exact ⟨hr,(bW _).mpr hg⟩
end a4
end E1212Glue
section E1212GlueV
namespace a4
theorem gs (R:I) (h:R.bm): ∃(u v:ℕ×ℕ) (w:G4.Walk u v),u.2=R.bottom/\v.2=R.top/\ ∀p∈w.support,(R.left≤p.1/\p.1≤R.right/\R.bottom≤p.2/\p.2≤R.top)/\(Nat.gcd p.1 p.2=1/\1< min p.1 p.2/\(¬p.1.Prime\/ ¬p.2.Prime)):=by
 obtain ⟨a,c,ha,hc,w,hw⟩:=h
 refine ⟨b8 a,b8 c,w.map b8,ha,hc, ?_⟩
 intro p hp
 obtain ⟨q,hq,rfl⟩:=dc w p hp
 obtain ⟨hr,hs⟩:=hw q hq
 exact ⟨hr,(bW q).mp hs⟩
theorem gr (R:I)
  (h: ∃(u v:ℕ×ℕ) (w:G4.Walk u v),u.2=R.bottom/\v.2=R.top/\ ∀p∈w.support,(R.left≤p.1/\p.1≤R.right/\R.bottom≤p.2/\p.2≤R.top)/\(Nat.gcd p.1 p.2=1/\1< min p.1 p.2/\(¬p.1.Prime\/ ¬p.2.Prime))):
  R.bm:=by
 obtain ⟨u,v,w,hu,hv,hw⟩:=h
 refine ⟨b7 u,b7 v,hu,hv,w.map b7, ?_⟩
 intro p hp
 obtain ⟨q,hq,rfl⟩:=db w p hp
 obtain ⟨hr,hg⟩:=hw q hq
 exact ⟨hr,(bW _).mpr hg⟩
end a4
end E1212GlueV
section MainFinal
namespace a4.gw
open a4
theorem g7 {n:ℕ} (h:Composite n): ¬n.Prime:=by
 obtain ⟨a,b,ha,hb,rfl⟩:=h
 exact Nat.not_prime_mul (by omega) (by omega)
theorem fe {p:LatticePoint} (h:a1 p):Nat.gcd p.x p.y=1/\1< min p.x p.y/\(¬p.x.Prime\/ ¬p.y.Prime):=by
 obtain ⟨hx,hy,hv,hc⟩:=h
 refine ⟨hv,lt_min hx hy, ?_⟩
 rcases hc with hc | hc
 ·exact Or.inl (g7 hc)
 ·exact Or.inr (g7 hc)
theorem lp {p q:LatticePoint} (h:a8 p q):((p.x,p.y).1=(q.x,q.y).1/\((p.x,p.y).2+1=(q.x,q.y).2\/(q.x,q.y).2+1=(p.x,p.y).2))\/((p.x,p.y).2=(q.x,q.y).2/\((p.x,p.y).1+1=(q.x,q.y).1\/(q.x,q.y).1+1=(p.x,p.y).1)):=by
 dsimp only
 rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
 ·exact Or.inr ⟨h2.symm,Or.inl h1.symm⟩
 ·exact Or.inr ⟨h2.symm,Or.inr h1.symm⟩
 ·exact Or.inl ⟨h2.symm,Or.inl h1.symm⟩
 ·exact Or.inl ⟨h2.symm,Or.inr h1.symm⟩
theorem jH (h:Erdos1212FullClose): ∃v:ℕ×ℕ,(Nat.gcd v.1 v.2=1/\1< min v.1 v.2/\(¬v.1.Prime\/ ¬v.2.Prime))/\Set.Infinite {w:ℕ×ℕ | Relation.ReflTransGen
    (fun a b:ℕ×ℕ=>
     (Nat.gcd a.1 a.2=1/\1< min a.1 a.2/\(¬a.1.Prime\/ ¬a.2.Prime))/\(Nat.gcd b.1 b.2=1/\1< min b.1 b.2/\(¬b.1.Prime\/ ¬b.2.Prime))/\
     ((a.1=b.1/\(a.2+1=b.2\/b.2+1=a.2))\/(a.2=b.2/\(a.1+1=b.1\/b.1+1=a.1)))) v w}:=by
 obtain ⟨P,e3,e4,ea⟩:=h
 refine ⟨((P 0).x,(P 0).y),fe (e3 0), ?_⟩
 have f1: ∀t,Relation.ReflTransGen
   (fun a b:ℕ×ℕ=>
    (Nat.gcd a.1 a.2=1/\1< min a.1 a.2/\(¬a.1.Prime\/ ¬a.2.Prime))/\(Nat.gcd b.1 b.2=1/\1< min b.1 b.2/\(¬b.1.Prime\/ ¬b.2.Prime))/\
    ((a.1=b.1/\(a.2+1=b.2\/b.2+1=a.2))\/(a.2=b.2/\(a.1+1=b.1\/b.1+1=a.1))))
   ((P 0).x,(P 0).y) ((P t).x,(P t).y):=by
  intro t
  induction t with
  | zero=>exact Relation.ReflTransGen.refl
  | succ t ih=>
   exact ih.tail ⟨fe (e3 t),fe (e3 (t+1)),lp (e4 t)⟩
 intro eb
 obtain ⟨M,hM⟩:=eb.bddAbove
 obtain ⟨t,ht⟩:=ea (max M.1 M.2+1)
 have hle:((P t).x,(P t).y)≤M:=hM (f1 t)
 have hx:(P t).x≤M.1:=hle.1
 have hy:(P t).y≤M.2:=hle.2
 rcases ht with ht | ht<;>omega
end a4.gw
end MainFinal
section E1212ProofGlue
namespace a4
open Filter U
theorem lX:OMA.bs.H3:=by
 intro α ea h
 apply gw.jH
 apply jv ea
 filter_upwards [h] with j hj
 intro R e4
 obtain ⟨hh,hv⟩:=hj R.left R.right R.bottom R.top R.horizontal R.vertical
  (fun x y h1 h2 h3 h4=>e4 ⟨x,y⟩ ⟨h1,h2,h3,h4⟩)
 exact ⟨fun e3 hs=>gm R (hh e3 hs),
  fun e3 hs=>gr R (hv e3 hs)⟩
end a4
end E1212ProofGlue
theorem lv:OMA.bs.H3:=a4.lX
end
section
section AlgebraicCorridorMonomials
namespace ah
noncomputable section
open scoped BigOperators
def aN (d:ℕ):Finset (Fin 2→₀ ℕ):=(Finset.range (d+1)).biUnion fun n=>(Finset.univ:Finset (Fin 2)).finsuppAntidiag n
theorem cz {d:ℕ} {e:Fin 2→₀ ℕ}:e∈aN d↔e.sum (fun _ n=>n)≤d:=by
 simp only [aN,Finset.mem_biUnion,Finset.mem_range,Finset.mem_finsuppAntidiag',Finset.subset_univ,and_true]
 constructor
 ·rintro ⟨n,hn,he⟩
  omega
 ·intro he
  exact ⟨e.sum (fun _ n=>n),by omega,rfl⟩
theorem cw (d:ℕ):(aN d).card=(d+2).choose 2:=by
 have e3:(Finset.range (d+1):Set ℕ).PairwiseDisjoint
   (fun n=>(Finset.univ:Finset (Fin 2)).finsuppAntidiag n):=by
  intro a _ b _ hab
  apply Finset.disjoint_left.mpr
  intro e e4 ea
  exact hab ((Finset.mem_finsuppAntidiag.mp e4).1.symm.trans
   (Finset.mem_finsuppAntidiag.mp ea).1)
 calc
  (aN d).card= ∑n∈Finset.range (d+1),((Finset.univ:Finset (Fin 2)).finsuppAntidiag n).card:=Finset.card_biUnion e3
  _= ∑n∈Finset.range (d+1),(2:ℕ).multichoose n:=by
   apply Finset.sum_congr rfl
   intro n _
   simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_finsuppAntidiag_nat_eq_multichoose (s:=(Finset.univ:Finset (Fin 2))) n
  _=(d+2).choose 2:=Nat.sum_range_multichoose d 2
def an (d:ℕ):ℕ:=(d+2).choose 2-1
theorem bQ (d:ℕ):an d+1=(d+2).choose 2:=by
 have e3:0<(d+2).choose 2:=Nat.choose_pos (by omega)
 unfold an
 omega
theorem cy {d:ℕ} {R:ℝ}
  (x:Fin 2->ℤ) (e:Fin 2→₀ ℕ)
  (hR:1≤R) (hx: ∀i, |(x i:ℝ)| ≤R)
  (he:e.sum (fun _ n=>n)≤d):
  |(MvPolynomial.eval x (MvPolynomial.monomial e (1:ℤ)):ℝ)| ≤R^d:=by
 rw [MvPolynomial.eval_monomial,one_mul]
 simp only [Finsupp.prod,Int.cast_prod,Int.cast_pow,Finset.abs_prod,abs_pow]
 calc
  (∏i∈e.support, |(x i:ℝ)| ^e i)≤ ∏i∈e.support,R^e i:=by
   apply Finset.prod_le_prod
   ·intro i _
    exact pow_nonneg (abs_nonneg _) _
   ·intro i _
    exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
  _=R^e.sum (fun _ n=>n):=by
   rw [Finset.prod_pow_eq_pow_sum]
   rfl
  _≤R^d:=pow_le_pow_right₀ hR he
end
end ah
end AlgebraicCorridorMonomials
section AlgebraicCorridorScales
namespace ah.U
noncomputable section
open Filter
def O (N:ℝ):ℝ:=Real.log N
def L (N:ℝ):ℝ:=Real.log (O N)
def u (N:ℝ):ℝ:=1000*L N
def z (N:ℝ):ℝ:=N^(1/u N)
def degree (N:ℝ):ℕ:=Nat.ceil (4*u N)
def Y (N:ℝ):ℕ:=an (degree N)
def ar (N:ℝ):ℕ:=Nat.ceil (10000*O N^2)
def aS (N:ℝ):ℕ:=Nat.ceil (Real.exp (L N^2))
def radius (N:ℝ):ℕ:=2*aS N+ar N
def height (N:ℝ):ℕ:=Nat.ceil (Real.exp (L N^6))
def a7 (N:ℝ):ℝ:=Real.exp (-O N/(20000*L N))
def bN (N:ℝ):ℝ:=((Y N).factorial:ℝ)*(radius N:ℝ)^(degree N*Y N)
def bY (N:ℝ):ℝ:=((Y N:ℝ)+1)*bN N*(4*N)^degree N
theorem b2:Tendsto O atTop atTop:=Real.tendsto_log_atTop
theorem bt:Tendsto L atTop atTop:=Real.tendsto_log_atTop.comp b2
theorem ao: ∀ᶠ N:ℝ in atTop,1<N/\1≤O N/\1≤L N:=by
 filter_upwards [eventually_gt_atTop (1:ℝ),b2.eventually_ge_atTop 1,bt.eventually_ge_atTop 1] with N hN e3 hL
 exact ⟨hN,e3,hL⟩
theorem bZ {N:ℝ} (hN:0<N):Real.exp (O N)=N:=Real.exp_log hN
theorem bP {N:ℝ} (e3:0<O N):Real.exp (L N)=O N:=Real.exp_log e3
theorem cq {N:ℝ} (hN:0<N) (_hu:0<u N):0<z N:=Real.rpow_pos_of_pos hN _
theorem cL {N:ℝ} (hN:0<N) (_hu:0<u N):Real.log (z N)=O N/u N:=by
 rw [z,Real.log_rpow hN]
 simp only [O,div_eq_mul_inv,one_mul,mul_comm]
theorem dl (N:ℝ):4*u N≤(degree N:ℝ):=Nat.le_ceil _
theorem dm {N:ℝ} (hu:0≤u N):(degree N:ℝ)≤4*u N+1:=(Nat.ceil_lt_add_one (mul_nonneg (by norm_num:(0:ℝ)≤4) hu)).le
theorem ba {N:ℝ} (hL:1≤L N):1≤degree N/\(degree N:ℝ)≤5000*L N:=by
 have hu:0<u N:=by unfold u;linarith
 have e4:1≤degree N:=Nat.one_le_ceil_iff.mpr (mul_pos (by norm_num) hu)
 have e3:=dm hu.le
 unfold u at e3
 exact ⟨e4,by linarith⟩
theorem ca (N:ℝ):2*(Y N:ℝ)=(degree N:ℝ)^2+3*(degree N:ℝ):=by
 have hc:=congrArg (fun n:ℕ=>(n:ℝ)) (bQ (degree N))
 simp only [Nat.cast_add,Nat.cast_one,Nat.cast_choose_two,Nat.cast_ofNat] at hc
 unfold Y
 nlinarith
theorem cb {N:ℝ} (hL:1≤L N):1≤Y N/\(Y N:ℝ)≤20000000*L N^2:=by
 obtain ⟨hd,e3⟩:=ba hL
 have eb:(1:ℝ)≤degree N:=by exact_mod_cast hd
 have ea:=ca N
 have f2:=pow_le_pow_left₀ (Nat.cast_nonneg (degree N)) e3 2
 have f1:L N≤L N^2:=by nlinarith
 have e4:(1:ℝ)≤Y N:=by nlinarith [sq_nonneg ((degree N:ℝ)-1)]
 refine ⟨by exact_mod_cast e4, ?_⟩
 nlinarith
theorem eU {N:ℝ} (hu:0<u N):2*(degree N:ℝ)≤(Y N:ℝ)/u N:=by
 apply (le_div_iff₀ hu).mpr
 have eb:=ca N
 have e3:=dl N
 have e4:(0:ℝ)≤degree N:=Nat.cast_nonneg _
 have ea:=mul_nonneg e4 (sub_nonneg.mpr e3)
 nlinarith
theorem c3 (C:ℝ) (k:ℕ): ∀ᶠ N:ℝ in atTop,C*L N^k<O N:=by
 have ht:=(Real.tendsto_exp_div_pow_atTop k).comp bt
 filter_upwards [ht.eventually_gt_atTop C,ao] with N h e3
 change C<Real.exp (L N)/L N^k at h
 rw [bP (zero_lt_one.trans_le e3.2.1)] at h
 exact (lt_div_iff₀ (pow_pos (zero_lt_one.trans_le e3.2.2) k)).mp h
theorem eJ (C:ℝ) (k:ℕ): ∀ᶠ N:ℝ in atTop,C*O N^k<N:=by
 have ht:=(Real.tendsto_exp_div_pow_atTop k).comp b2
 filter_upwards [ht.eventually_gt_atTop C,ao] with N h e3
 change C<Real.exp (O N)/O N^k at h
 rw [bZ (zero_lt_one.trans e3.1)] at h
 exact (lt_div_iff₀ (pow_pos (zero_lt_one.trans_le e3.2.1) k)).mp h
end
end ah.U
end AlgebraicCorridorScales
section AlgebraicCorridorAngularScales
namespace ah.U
noncomputable section
open Filter
theorem eY:Tendsto (fun N:ℝ=>O N/(20000*L N)) atTop atTop:=by
 apply tendsto_atTop.mpr
 intro C
 filter_upwards [ao,c3 (C*20000) 1] with N e3 hbound
 have hL:0<L N:=zero_lt_one.trans_le e3.2.2
 apply (le_div_iff₀ (mul_pos (by norm_num) hL)).mpr
 simpa only [pow_one,mul_assoc] using hbound.le
theorem dO:Tendsto a7 atTop (nhds 0):=by
 have h:=Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp eY)
 change Tendsto (fun N:ℝ=>Real.exp (-O N/(20000*L N))) atTop (nhds 0)
 simpa only [Function.comp_def,neg_div] using h
theorem fO: ∀ᶠ N:ℝ in atTop,N^((-1:ℝ)/(2*(degree N:ℝ)))≤a7 N^2:=by
 filter_upwards [ao] with N e3
 have hN:0<N:=zero_lt_one.trans e3.1
 have hL:0<L N:=zero_lt_one.trans_le e3.2.2
 have hd:0<(degree N:ℝ):=by
  exact_mod_cast (show 0<degree N from (ba e3.2.2).1)
 have ea:2*(degree N:ℝ)≤10000*L N:=by
  linarith [(ba e3.2.2).2]
 have e4:O N/(10000*L N)≤O N/(2*(degree N:ℝ)):=
  div_le_div_of_nonneg_left (zero_le_one.trans e3.2.1)
   (mul_pos (by norm_num) hd) ea
 rw [Real.rpow_def_of_pos hN,a7,pow_two,<-Real.exp_add]
 apply Real.exp_le_exp.mpr
 change O N*((-1:ℝ)/(2*(degree N:ℝ)))≤
  -O N/(20000*L N)+ -O N/(20000*L N)
 have e1:O N*((-1:ℝ)/(2*(degree N:ℝ)))= -(O N/(2*(degree N:ℝ))):=by
  ring
 have e2: -O N/(20000*L N)+ -O N/(20000*L N)= -(O N/(10000*L N)):=by
  ring
 rw [e1,e2]
 exact neg_le_neg e4
end
end ah.U
end AlgebraicCorridorAngularScales
section AlgebraicCorridorExceptionalSet
namespace ah.U
noncomputable section
open Set MeasureTheory Polynomial Filter
def bc (roots:Finset Real) (δ:Real):Set Real:= ⋃β:roots,Ioo ((β:Real)-δ) ((β:Real)+δ)
theorem km (roots:Finset Real) (δ:Real):MeasurableSet (bc roots δ):=by
 unfold bc
 exact MeasurableSet.iUnion (fun β=>measurableSet_Ioo)
theorem fV (roots:Finset Real) {δ:Real} (e3:0≤δ):volume (bc roots δ)≤
   ∑β:roots,ENNReal.ofReal (2*δ):=by
 unfold bc
 calc
  volume (⋃β:roots,Ioo ((β:Real)-δ) ((β:Real)+δ))≤
    ∑β:roots,volume (Ioo ((β:Real)-δ) ((β:Real)+δ)):=measure_iUnion_fintype_le volume _
  _= ∑β:roots,ENNReal.ofReal (2*δ):=by
   apply Finset.sum_congr rfl
   intro β _
   rw [Real.volume_Ioo]
   congr 1
   ring
theorem iQ {p:Polynomial Real}
  (hp:p≠0) {δ:Real} (e3:0≤δ):
  volume (bc p.roots.toFinset δ)≤
   ∑β:p.roots.toFinset,ENNReal.ofReal (2*δ):=fV _ e3
theorem k2 (p:Polynomial Real):p.roots.toFinset.card≤p.natDegree:=by
 exact (Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p)
theorem i1 {p:Polynomial Real}
  (hp:p≠0) {δ:Real} (e3:0≤δ):
  volume (bc p.roots.toFinset δ)≤
   (p.natDegree:ℕ)•ENNReal.ofReal (2*δ):=by
 have hsum:=iQ hp e3
 calc
  volume (bc p.roots.toFinset δ)≤
   ∑β:p.roots.toFinset,ENNReal.ofReal (2*δ):=hsum
  _=p.roots.toFinset.card•ENNReal.ofReal (2*δ):=by simp
  _≤p.natDegree•ENNReal.ofReal (2*δ):=by
   exact nsmul_le_nsmul_left (by positivity) (k2 p)
theorem fk
  (family:Finset (Polynomial Real)) (e3: ∀p∈family,p≠0)
  {δ:Real} (e4:0≤δ):
  volume (⋃p:family,bc p.val.roots.toFinset δ)≤
   ∑p:family,(p.val.natDegree:ℕ)•ENNReal.ofReal (2*δ):=by
 calc
  volume (⋃p:family,bc p.val.roots.toFinset δ)≤
    ∑p:family,volume (bc p.val.roots.toFinset δ):=measure_iUnion_fintype_le volume _
  _≤ ∑p:family,(p.val.natDegree:ℕ)•ENNReal.ofReal (2*δ):=by
   apply Finset.sum_le_sum
   intro p _
   exact i1 (e3 p.val p.property) e4
theorem mj
  (family:Finset (Polynomial Real)) (e3: ∀p∈family,p≠0)
  {N:Real} (hN:0<N) (e4:0≤a7 N):
  volume (⋃p:family,bc p.val.roots.toFinset (4*a7 N))≤
   ∑p:family,(p.val.natDegree:ℕ)•ENNReal.ofReal (8*a7 N):=by
 simpa only [show 2*(4*a7 N)=8*a7 N by ring] using
  fk family e3
   (δ:=4*a7 N) (by positivity)
theorem iK
  (sets:Nat->Set Real)
  (hsum:(∑'n,volume (sets n))≠(⊤ :ENNReal)):(∀ᵐ α ∂volume, ∀ᶠ n:Nat in atTop,α∉sets n):=MeasureTheory.ae_eventually_notMem hsum
end
end ah.U
end AlgebraicCorridorExceptionalSet
section AlgebraicCorridorPolynomialFamily
namespace ah.U
noncomputable section
open Set MeasureTheory Polynomial
abbrev g0 (H:ℕ):={a:ℤ//a∈Finset.Icc (-H:ℤ) H}
abbrev cc (d H:ℕ):=Fin (d+1)-> g0 H
noncomputable def dD
  (d H:ℕ) (v:cc d H):Polynomial ℝ:=
 Polynomial.ofFn (d+1) (fun i=>((v i).1:ℝ))
noncomputable def cY
  (d H:ℕ):Finset (Polynomial ℝ):=
 (Finset.univ:Finset (cc d H)).image
  (dD d H)
noncomputable def aU
  (d H:ℕ):Finset (Polynomial ℝ):=
 (cY d H).filter (fun p=>p≠0)
theorem jN (H:ℕ):Fintype.card (g0 H)=2*H+1:=by
 rw [Fintype.card_coe,Int.card_Icc]
 have heq:(H:ℤ)+1- -(H:ℤ)=((2*H+1:ℕ):ℤ):=by
  norm_num
  omega
 rw [heq]
 rw [Int.toNat_natCast]
theorem iX (d H:ℕ):Fintype.card (cc d H)=(2*H+1)^(d+1):=by
 rw [Fintype.card_fun,Fintype.card_fin,jN]
theorem iL (d H:ℕ):(cY d H).card≤(2*H+1)^(d+1):=by
 calc
  (cY d H).card≤
    (Finset.univ:Finset (cc d H)).card:=Finset.card_image_le
  _=Fintype.card (cc d H):=by simp
  _=(2*H+1)^(d+1):=iX d H
theorem i0 (d H:ℕ):(aU d H).card≤(2*H+1)^(d+1):=by
 exact (Finset.card_filter_le _ _).trans (iL d H)
theorem iS
  {d H:ℕ} {p:Polynomial ℝ}
  (hp:p∈cY d H):
  p.natDegree≤d:=by
 obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hp
 have e3:(dD d H v).natDegree<d+1:=by
  exact Polynomial.ofFn_natDegree_lt (n:=d+1) (by omega)
   (fun i=>((v i).1:ℝ))
 exact Nat.le_of_lt_succ (by simpa [Nat.succ_eq_add_one] using e3)
theorem i3
  {d H:ℕ} {p:Polynomial ℝ}
  (hp:p∈aU d H):
  p.natDegree≤d:=by
 exact iS
  (Finset.mem_filter.mp hp).1
theorem iq
  {d H:ℕ} {p:Polynomial ℤ}
  (eb:p.natDegree≤d)
  (e3: ∀i,i≤d-> |p.coeff i| ≤(H:ℤ)):
  Polynomial.map (Int.castRingHom ℝ) p∈cY d H:=by
 let v:cc d H:=fun i=>
  ⟨p.coeff i.1,by
   rw [Finset.mem_Icc]
   have hi:i.1≤d:=by omega
   have e4:=e3 i.1 hi
   exact (abs_le.mp e4)⟩
 have hv:v∈(Finset.univ:Finset (cc d H)):=Finset.mem_univ v
 apply Finset.mem_image.mpr
 refine ⟨v,hv, ?_⟩
 apply Polynomial.ext
 intro n
 by_cases hn:n<d+1
 ·simp [dD,Polynomial.coeff_map,hn,v]
 ·have ea:p.coeff n=0:=by
   apply Polynomial.coeff_eq_zero_of_natDegree_lt
   omega
  simp [dD,Polynomial.coeff_map,Nat.le_of_not_gt hn,ea]
theorem gU
  {d H:ℕ} {p:Polynomial ℤ}
  (hp:p≠0) (e4:p.natDegree≤d)
  (e3: ∀i,i≤d-> |p.coeff i| ≤(H:ℤ)):
  Polynomial.map (Int.castRingHom ℝ) p∈
   aU d H:=by
 apply Finset.mem_filter.mpr
 refine ⟨iq e4 e3, ?_⟩
 intro ea
 apply hp
 apply Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
 simpa using ea
theorem mh
  (d H:ℕ) {δ:ℝ} (e3:0≤δ):
  volume (⋃p:aU d H,bc p.val.roots.toFinset δ)≤
   ∑p:aU d H,(p.val.natDegree:ℕ)•ENNReal.ofReal (2*δ):=by
 apply fk
 ·intro p hp
  exact (Finset.mem_filter.mp hp).2
 ·exact e3
end
end ah.U
end AlgebraicCorridorPolynomialFamily
section AlgebraicCorridorLowDegreeScale
namespace ah.U
noncomputable section
open Filter
def bK (N:ℝ):ℝ:=2*((Y N:ℝ)+1)*(2:ℝ)^degree N*(height N:ℝ)
theorem gt {N:ℝ} (hL:1≤L N):Real.log (height N:ℝ)≤2*L N^6:=by
 have hpow:(1:ℝ)≤L N^6:=one_le_pow₀ hL
 have eb:=Real.add_one_le_exp (L N^6)
 have ea:(height N:ℝ)≤Real.exp (L N^6)+1:=(Nat.ceil_lt_add_one (Real.exp_pos _).le).le
 have e4:(0:ℝ)<height N:=(Real.exp_pos _).trans_le (Nat.le_ceil _)
 have hu:(height N:ℝ)≤2*Real.exp (L N^6):=by linarith
 have e3:=Real.log_le_log e4 hu
 rw [Real.log_mul (by norm_num:(2:ℝ)≠0) (Real.exp_ne_zero _),Real.log_exp] at e3
 have f1:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)
 linarith
theorem kB (N:ℝ):0<bK N:=by
 have e3:(0:ℝ)<height N:=(Real.exp_pos _).trans_le (Nat.le_ceil _)
 unfold bK
 positivity
theorem kl {N:ℝ} (hL:1≤L N):Real.log (bK N)≤30000000*L N^6:=by
 have e3:(0:ℝ)<(Y N:ℝ)+1:=by positivity
 have eb:(0:ℝ)<height N:=(Real.exp_pos _).trans_le (Nat.le_ceil _)
 have ht:(2:ℝ)≠0:=by norm_num
 have hpow:(2:ℝ)^degree N≠0:=pow_ne_zero _ ht
 have e4:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)
 have g1:=Real.log_le_sub_one_of_pos e3
 have f2:=gt hL
 have h0:=(cb hL).2
 have f1:=(ba hL).2
 have ea:(0:ℝ)≤degree N:=Nat.cast_nonneg _
 have g2:(degree N:ℝ)*Real.log 2≤(degree N:ℝ):=by
  have h:=mul_le_mul_of_nonneg_left e4 ea
  nlinarith
 have h4:L N≤L N^6:=by
  simpa only [pow_one] using (pow_le_pow_right₀ hL (by norm_num:1≤6))
 have h5:L N^2≤L N^6:=pow_le_pow_right₀ hL (by norm_num)
 have h3:(1:ℝ)≤L N^6:=one_le_pow₀ hL
 rw [bK,Real.log_mul (mul_ne_zero (mul_ne_zero ht e3.ne') hpow) eb.ne',Real.log_mul (mul_ne_zero ht e3.ne') hpow,Real.log_mul ht e3.ne',Real.log_pow]
 nlinarith
theorem jU: ∀ᶠ N:ℝ in atTop,bK N/N≤N^((-1:ℝ)/2):=by
 filter_upwards [ao,c3 60000000 6] with N e3 f1
 have hN:0<N:=zero_lt_one.trans e3.1
 have ea:Real.log (bK N)<O N/2:=by
  have hbound:=kl e3.2.2
  linarith
 have eb:bK N<N^((1:ℝ)/2):=by
  have h:=(Real.log_lt_iff_lt_exp (kB N)).mp ea
  convert h using 1
  rw [Real.rpow_def_of_pos hN]
  congr 1
  unfold O
  ring
 have e4:N^((-1:ℝ)/2)*N=N^((1:ℝ)/2):=by
  calc
   _=N^((-1:ℝ)/2)*N^(1:ℝ):=by rw [Real.rpow_one]
   _=N^(((-1:ℝ)/2)+1):=(Real.rpow_add hN _ _).symm
   _= _:=by congr 1;norm_num
 apply (div_le_iff₀ hN).mpr
 rw [e4]
 exact eb.le
end
end ah.U
end AlgebraicCorridorLowDegreeScale
section AlgebraicCorridorComplexExceptionalSet
namespace ah.U
noncomputable section
open Set MeasureTheory Polynomial
def cl (p:Polynomial ℝ):Finset ℝ:=((p.map (algebraMap ℝ ℂ)).roots.toFinset).image Complex.re
theorem iM (p:Polynomial ℝ):(cl p).card≤p.natDegree:=by
 unfold cl
 exact Finset.card_image_le.trans
  ((Multiset.toFinset_card_le _).trans
   (Polynomial.card_roots_map_le_natDegree p))
def cd (p:Polynomial ℝ) (δ:ℝ):Set ℝ:=bc (cl p) δ
theorem ii
  (p:Polynomial ℝ) (δ:ℝ):MeasurableSet (cd p δ):=km _ _
theorem gP
  (p:Polynomial ℝ) {δ:ℝ} (e3:0≤δ):
  volume (cd p δ)≤
   (p.natDegree:ℕ)•ENNReal.ofReal (2*δ):=by
 unfold cd
 calc
  volume (bc (cl p) δ)≤
    ∑ _β:cl p,ENNReal.ofReal (2*δ):=fV _ e3
  _=(cl p).card•ENNReal.ofReal (2*δ):=by simp
  _≤p.natDegree•ENNReal.ofReal (2*δ):=nsmul_le_nsmul_left (by positivity) (iM p)
def be (N:ℝ):Set ℝ:= ⋃p:aU (degree N) (height N),cd p.val (4*a7 N)
theorem mr (N:ℝ):MeasurableSet (be N):=by
 unfold be
 exact MeasurableSet.iUnion fun p=>
  ii p.val _
theorem gW (N:ℝ):volume (be N)≤
   ∑p:aU (degree N) (height N),(p.val.natDegree:ℕ)•ENNReal.ofReal (8*a7 N):=by
 unfold be
 calc
  volume (⋃p:aU (degree N) (height N),cd p.val (4*a7 N))≤
   ∑p:aU (degree N) (height N),volume (cd p.val (4*a7 N)):=measure_iUnion_fintype_le volume _
  _≤ ∑p:aU (degree N) (height N),(p.val.natDegree:ℕ)•ENNReal.ofReal (8*a7 N):=by
   apply Finset.sum_le_sum
   intro p hp
   simpa only [show 2*(4*a7 N)=8*a7 N by ring] using
    gP p.val
     (show 0≤4*a7 N by unfold a7;positivity)
theorem ig (N:ℝ):volume (be N)≤
   ((degree N:ℕ)*(aU
     (degree N) (height N)).card:ℕ)•
    ENNReal.ofReal (8*a7 N):=by
 refine (gW N).trans ?_
 calc
  (∑p:aU (degree N) (height N),(p.val.natDegree:ℕ)•ENNReal.ofReal (8*a7 N))≤
   ∑ _p:aU (degree N) (height N),(degree N:ℕ)•ENNReal.ofReal (8*a7 N):=by
   apply Finset.sum_le_sum
   intro p hp
   exact nsmul_le_nsmul_left (by positivity)
    (i3 p.property)
  _=((degree N:ℕ)*(aU
     (degree N) (height N)).card:ℕ)•
    ENNReal.ofReal (8*a7 N):=by
   have e3:(Finset.univ:Finset
     (aU
      (degree N) (height N))).card=
     (aU
      (degree N) (height N)).card:=by
    rw [Finset.card_univ,Fintype.card_coe]
   simp only [Finset.sum_const,e3,nsmul_eq_mul,Nat.cast_mul]
   ac_rfl
def bv (N:ℝ):ℝ:=8*a7 N*(degree N:ℝ)*(((2*height N+1)^(degree N+1):ℕ):ℝ)
theorem gO (N:ℝ):volume (be N)≤
   ENNReal.ofReal (bv N):=by
 have e4:=i0
  (degree N) (height N)
 have ea:degree N*
   (aU
    (degree N) (height N)).card≤
   degree N*(2*height N+1)^(degree N+1):=Nat.mul_le_mul_left (degree N) e4
 have e3:=ig N
 refine e3.trans ((nsmul_le_nsmul_left
  (by positivity:(0:ENNReal)≤ENNReal.ofReal (8*a7 N)) ea).trans ?_)
 unfold bv
 rw [nsmul_eq_mul]
 apply le_of_eq
 rw [show 8*a7 N*(degree N:ℝ)*(((2*height N+1)^(degree N+1):ℕ):ℝ)=
   ((degree N*(2*height N+1)^(degree N+1):ℕ):ℝ)*(8*a7 N) by push_cast;ring,
  ENNReal.ofReal_mul (by positivity:0≤((degree N*(2*height N+1)^(degree N+1):ℕ):ℝ)),ENNReal.ofReal_natCast]
theorem gD: ∀ᶠ N:ℝ in Filter.atTop,bv N≤
    Real.exp (-O N/(40000*L N)):=by
 filter_upwards [ao,c3 1200000000 8] with N e3 hh
 have hB:0<O N:=zero_lt_one.trans_le e3.2.1
 have ho:0<L N:=zero_lt_one.trans_le e3.2.2
 have hdPos:(0:ℝ)<degree N:=by
  exact_mod_cast (ba e3.2.2).1
 have hA:=(ba e3.2.2).2
 have f2:(0:ℝ)<height N:=by
  exact_mod_cast (show 0<height N from
   Nat.ceil_pos.mpr (Real.exp_pos (L N^6)))
 have hF:(1:ℝ)≤height N:=by
  exact_mod_cast (show 1≤height N from Nat.one_le_iff_ne_zero.mpr
   (by exact_mod_cast f2.ne'))
 have hC:0<a7 N:=by unfold a7;positivity
 have e4:(0:ℝ)<2*height N+1:=by positivity
 have ht:(0:ℝ)<
   (((2*height N+1)^(degree N+1):ℕ):ℝ):=by positivity
 have hv:Real.log (8:ℝ)≤7:=by
  have h:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<8)
  norm_num at h
  exact h
 have hu:Real.log (degree N:ℝ)≤5000*L N:=by
  have hH:=Real.log_le_sub_one_of_pos hdPos
  linarith
 have h5:=gt e3.2.2
 have f1:(2*height N+1:ℕ)≤(3:ℝ)*height N:=by
  push_cast
  linarith
 push_cast at f1
 have h7:Real.log (2*(height N:ℝ)+1)≤
   4*L N^6:=by
  have eb:=Real.log_le_log e4 f1
  rw [Real.log_mul (by norm_num:(3:ℝ)≠0) f2.ne'] at eb
  have ea:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<3)
  norm_num at ea
  have hE:(1:ℝ)≤L N^6:=one_le_pow₀ e3.2.2
  calc
   Real.log (2*(height N:ℝ)+1)≤
     Real.log 3+Real.log (height N:ℝ):=eb
   _≤2+2*L N^6:=add_le_add ea h5
   _≤4*L N^6:=by nlinarith
 have g2:0≤Real.log (2*(height N:ℝ)+1):=
  Real.log_nonneg (by exact_mod_cast (show 1≤2*height N+1 by omega))
 have hn:((degree N+1:ℕ):ℝ)≤5000*L N+1:=by
  push_cast
  linarith
 have hr:((degree N+1:ℕ):ℝ)*
   Real.log (2*(height N:ℝ)+1)≤
    (5000*L N+1)*(4*L N^6):=
  mul_le_mul hn h7 g2 (by positivity)
 have h6:Real.log (8:ℝ)+Real.log (degree N:ℝ)+
   ((degree N+1:ℕ):ℝ)*Real.log (2*(height N:ℝ)+1)≤
   30000*L N^7:=by
  nlinarith [pow_le_pow_right₀ e3.2.2 (by norm_num:1≤7),
   pow_le_pow_right₀ e3.2.2 (by norm_num:6≤7)]
 have hl:30000*L N^7≤O N/(40000*L N):=by
  apply (le_div_iff₀ (by positivity:0<40000*L N)).mpr
  have hz:1200000000*L N^8<O N:=by
   simpa using hh
  nlinarith [show 30000*L N^7*(40000*L N)=
   1200000000*L N^8 by ring]
 have h0:Real.log (bv N)≤
   -O N/(40000*L N):=by
  unfold bv a7
  push_cast
  have h4:0<(2*(height N:ℝ)+1)^(degree N+1):=pow_pos e4 _
  rw [Real.log_mul (mul_ne_zero (mul_ne_zero (by norm_num:(8:ℝ)≠0)
     (Real.exp_ne_zero _)) hdPos.ne') h4.ne',
   Real.log_mul (mul_ne_zero (by norm_num:(8:ℝ)≠0)
     (Real.exp_ne_zero _)) hdPos.ne',
   Real.log_mul (by norm_num:(8:ℝ)≠0) (Real.exp_ne_zero _),Real.log_exp,Real.log_pow]
  calc
   Real.log 8+ -O N/(20000*L N)+Real.log (degree N:ℝ)+((degree N+1:ℕ):ℝ)*Real.log (2*(height N:ℝ)+1)= -O N/(20000*L N)+(Real.log 8+Real.log (degree N:ℝ)+((degree N+1:ℕ):ℝ)*Real.log (2*(height N:ℝ)+1)):=by ring
   _≤ -O N/(20000*L N)+30000*L N^7:=
    by simpa [add_comm,add_left_comm,add_assoc] using add_le_add_left h6 (-O N/(20000*L N))
   _≤ -O N/(20000*L N)+O N/(40000*L N):=
    by simpa [add_comm] using add_le_add_left hl (-O N/(20000*L N))
   _= -O N/(40000*L N):=by
    field_simp [ho.ne']
    ring
 have h3:0<bv N:=by
  unfold bv
  positivity
 have g1:=Real.exp_le_exp.mpr h0
 rw [Real.exp_log h3] at g1
 exact g1
theorem iT
  {N:ℝ} {p:Polynomial ℝ}
  (hp:p∈aU (degree N) (height N))
  {β:ℂ} (e4:β∈(p.map (algebraMap ℝ ℂ)).roots)
  {α:ℝ} (e3: |α-β.re| <4*a7 N):
  α∈be N:=by
 unfold be
 rw [Set.mem_iUnion]
 refine ⟨⟨p,hp⟩, ?_⟩
 unfold cd bc
 rw [Set.mem_iUnion]
 let root:cl p:=
  ⟨β.re,Finset.mem_image.mpr
   ⟨β,Multiset.mem_toFinset.mpr e4,rfl⟩⟩
 refine ⟨root, ?_⟩
 simp only [Set.mem_Ioo]
 rw [abs_lt] at e3
 constructor<;>linarith
end
end ah.U
end AlgebraicCorridorComplexExceptionalSet
section AlgebraicCorridorSparsePolynomial
namespace ah
noncomputable section
open scoped BigOperators
def aa (H:MvPolynomial (Fin 2) ℤ):ℕ:=H.support.sup fun e=>(MvPolynomial.coeff e H).natAbs
theorem cP
  (H:MvPolynomial (Fin 2) ℤ) {B:ℝ} (hB:0≤B)
  (e3: ∀e, |((MvPolynomial.coeff e H:ℤ):ℝ)| ≤B):
  (aa H:ℝ)≤B:=by
 have e4 (s:Finset (Fin 2→₀ ℕ)):
   ((s.sup (fun e=>(MvPolynomial.coeff e H).natAbs):ℕ):ℝ)≤B:=by
  induction s using Finset.induction_on with
  | empty=>simpa using hB
  | @insert a s ha ih=>
   rw [Finset.sup_insert,Nat.cast_max]
   apply max_le
   ·simpa only [Nat.cast_natAbs,Int.cast_abs] using e3 a
   ·exact ih
 exact e4 H.support
def aC {ι:Type*} [Fintype ι]
  (monomial:ι->(Fin 2→₀ ℕ)) (weight:ι->ℤ):MvPolynomial (Fin 2) ℤ:= ∑i,MvPolynomial.monomial (monomial i) (weight i)
theorem c0 {ι:Type*} [Fintype ι]
  (monomial:ι->(Fin 2→₀ ℕ)) (weight:ι->ℤ)
  (hinj:Function.Injective monomial) (i:ι):
  MvPolynomial.coeff (monomial i) (aC monomial weight)=weight i:=by
 classical
 simp [aC,MvPolynomial.coeff_sum,hinj.eq_iff]
theorem cT {ι:Type*} [Fintype ι]
  (monomial:ι->(Fin 2→₀ ℕ)) (weight:ι->ℤ) (e:Fin 2→₀ ℕ)
  (e3:e∉Set.range monomial):
  MvPolynomial.coeff e (aC monomial weight)=0:=by
 classical
 simp only [aC,MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
 apply Finset.sum_eq_zero
 intro i _
 exact if_neg (fun heq=>e3 ⟨i,heq⟩)
theorem dv {ι:Type*} [Fintype ι]
  (monomial:ι->(Fin 2→₀ ℕ)) (weight:ι->ℤ)
  (hinj:Function.Injective monomial) (e3:weight≠0):
  aC monomial weight≠0:=by
 intro hzero
 apply e3
 funext i
 have hi:=(c0 monomial weight hinj i).symm
 rw [hzero,MvPolynomial.coeff_zero] at hi
 exact hi
theorem dq {ι:Type*} [Fintype ι]
  (monomial:ι->(Fin 2→₀ ℕ)) (weight:ι->ℤ) {d:ℕ}
  (e3: ∀i,(monomial i).sum (fun _ n=>n)≤d):
  (aC monomial weight).totalDegree≤d:=by
 apply MvPolynomial.totalDegree_finsetSum_le
 intro i _
 exact (MvPolynomial.totalDegree_monomial_le (monomial i) (weight i)).trans (e3 i)
theorem dr {ι:Type*} [Fintype ι]
  (monomial:ι->(Fin 2→₀ ℕ)) (weight:ι->ℤ)
  (hinj:Function.Injective monomial) {B:ℝ} (hB:0≤B)
  (e3: ∀i, |(weight i:ℝ)| ≤B) (e:Fin 2→₀ ℕ):
  |((MvPolynomial.coeff e (aC monomial weight):ℤ):ℝ)| ≤B:=by
 by_cases he:e∈Set.range monomial
 ·obtain ⟨i,rfl⟩:=he
  rw [c0 monomial weight hinj]
  exact e3 i
 ·rw [cT monomial weight e he]
  simpa using hB
theorem dy {ι:Type*} [Fintype ι]
  (monomial:ι->(Fin 2→₀ ℕ)) (weight:ι->ℤ) (x:Fin 2->ℤ):
  MvPolynomial.eval x (aC monomial weight)= ∑i,weight i*MvPolynomial.eval x (MvPolynomial.monomial (monomial i) 1):=by
 simp only [aC,map_sum,MvPolynomial.eval_monomial,one_mul]
end
end ah
end AlgebraicCorridorSparsePolynomial
section Target
namespace ah
structure LatticePoint where
 x:Nat
 y:Nat
deriving DecidableEq,Repr
def Composite (n:Nat):Prop:= ∃a b:Nat,1<a/\1<b/\n=a*b
def bu (p:LatticePoint):Prop:=Nat.gcd p.x p.y=1
def a1 (p:LatticePoint):Prop:=1<p.x/\1<p.y/\bu p/\(Composite p.x\/Composite p.y)
def a8 (p q:LatticePoint):Prop:=(q.x=p.x+1/\q.y=p.y)\/(p.x=q.x+1/\q.y=p.y)\/(q.y=p.y+1/\q.x=p.x)\/(p.y=q.y+1/\q.x=p.x)
def co (P:Nat->LatticePoint):Prop:= ∀B:Nat, ∃t:Nat,B≤(P t).x\/B≤(P t).y
def di (P:Nat->LatticePoint):Prop:=(∀t:Nat,a1 (P t))/\(∀t:Nat,a8 (P t) (P (t+1)))/\co P
def Erdos1212FullClose:Prop:= ∃P:Nat->LatticePoint,di P
end ah
end Target
section AlgebraicCorridorTarget
namespace ah
open Filter MeasureTheory
def aA:Set ℝ:=Set.Ioo (4/3:ℝ) (5/3:ℝ)
def d5 (α:ℝ):Prop:= ∃P:ℕ->LatticePoint,Function.Injective P/\(∀n,a1 (P n))/\(∀n,a8 (P n) (P (n+1)))/\Tendsto (fun n=>(P n).x/((P n).y:ℝ)) atTop (nhds α)
def fM:Prop:= ∀ᵐ α:ℝ ∂(volume.restrict aA),d5 α
theorem fp:0<volume aA:=by
 norm_num [aA,Real.volume_Ioo]
end ah
end AlgebraicCorridorTarget
section DirectionDefs
namespace ah.U
noncomputable section
def aj (j:ℕ):ℝ:=(2:ℝ)^j
def aB (N α:ℝ) (p:LatticePoint):Prop:=N/2≤(p.x:ℝ)/\(p.x:ℝ)≤4*N/\N/2≤(p.y:ℝ)/\(p.y:ℝ)≤4*N/\
 |(p.x:ℝ)/(p.y:ℝ)-α| ≤a7 N
def bL (N α:ℝ):Prop:= ∀p:LatticePoint,aB N α p-> ∀F:MvPolynomial (Fin 2) ℤ,F≠0->F.totalDegree≤degree N->aa F≤height N->MvPolynomial.eval ![(p.x:ℤ),(p.y:ℤ)] F≠0
end
end ah.U
end DirectionDefs
section AlgebraicCorridorExceptionalSummable
namespace ah.U
noncomputable section
open Filter MeasureTheory
theorem lq (j:ℕ):O (aj j)=(j:ℝ)*Real.log 2:=by
 unfold O aj
 rw [Real.log_pow]
theorem jF: ∀ᶠ j:ℕ in atTop,Real.exp (-O (aj j)/(40000*L (aj j)))≤
    (1:ℝ)/(j+1:ℕ)^3:=by
 have h4:=isLittleO_log_rpow_rpow_atTop 2
  (show (0:ℝ)<1 by norm_num)
 have hl:(0:ℝ)<1/480000:=by norm_num
 have eb:=h4.bound hl
 have h6:Tendsto (fun j:ℕ=>((j+1:ℕ):ℝ)) atTop atTop:=by
  exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
 have hbound:=h6.eventually eb
 filter_upwards [hbound,eventually_ge_atTop (4:ℕ)] with j e4 hj
 have hh:(0:ℝ)<j:=by exact_mod_cast (show 0<j by omega)
 have h7:(1:ℝ)<(j+1:ℕ):=by exact_mod_cast (show 1<j+1 by omega)
 have g1:0<Real.log ((j+1:ℕ):ℝ):=Real.log_pos h7
 have hr:0<Real.log 2:=Real.log_pos (by norm_num)
 have ea:(1/2:ℝ)<Real.log 2:=
  (by norm_num:(1/2:ℝ)<0.6931471803).trans Real.log_two_gt_d9
 have ho:Real.log 2≤1:=by
  have h:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)
  norm_num at h
  exact h
 have e3:O (aj j)=(j:ℝ)*Real.log 2:=lq j
 have h3:0<O (aj j):=by rw [e3];positivity
 have h0:1<O (aj j):=by
  rw [e3]
  have hmul:=mul_lt_mul_of_pos_left ea hh
  have hB:(4:ℝ)≤j:=by exact_mod_cast hj
  nlinarith
 have hz:0<L (aj j):=by
  unfold L
  exact Real.log_pos h0
 have g2:L (aj j)≤Real.log ((j+1:ℕ):ℝ):=by
  unfold L
  apply Real.log_le_log h3
  rw [e3]
  have hA:(j:ℝ)≤(j+1:ℕ):=by norm_num
  nlinarith
 rw [Real.rpow_two] at e4
 have f2: ‖Real.log ((j+1:ℕ):ℝ)^2‖ =Real.log ((j+1:ℕ):ℝ)^2:=Real.norm_of_nonneg (sq_nonneg _)
 have f1: ‖(((j+1:ℕ):ℝ)^(1:ℝ))‖ =
   ((j+1:ℕ):ℝ):=by
  rw [Real.rpow_one]
  exact Real.norm_of_nonneg (by positivity)
 rw [f2,f1] at e4
 have hv:240000*Real.log ((j+1:ℕ):ℝ)^2≤(j:ℝ):=by
  have hu:((j+1:ℕ):ℝ)≤2*(j:ℝ):=by
   push_cast
   nlinarith
  nlinarith
 have ht:120000*Real.log ((j+1:ℕ):ℝ)^2≤
   O (aj j):=by
  rw [e3]
  nlinarith
 have h5:3*Real.log ((j+1:ℕ):ℝ)≤
   O (aj j)/(40000*L (aj j)):=by
  apply (le_div_iff₀ (by positivity:0<40000*L (aj j))).mpr
  have hmul:=mul_le_mul_of_nonneg_left g2
   (mul_nonneg (by norm_num:(0:ℝ)≤120000) g1.le)
  nlinarith
 have hn:=Real.exp_le_exp.mpr (neg_le_neg h5)
 calc
  Real.exp (-O (aj j)/(40000*L (aj j)))≤
    Real.exp (-3*Real.log ((j+1:ℕ):ℝ)):=by
   convert hn using 1<;>ring
  _=(1:ℝ)/(j+1:ℕ)^3:=by
   have hpow:Real.exp (3*Real.log ((j+1:ℕ):ℝ))=
     (((j+1:ℕ):ℝ)^3):=by
    calc
     Real.exp (3*Real.log ((j+1:ℕ):ℝ))=Real.exp (Real.log ((j+1:ℕ):ℝ))^3:=Real.exp_nat_mul _ 3
     _= _:=by rw [Real.exp_log (by positivity)]
   rw [show-3*Real.log ((j+1:ℕ):ℝ)=
     -(3*Real.log ((j+1:ℕ):ℝ)) by ring,Real.exp_neg,hpow]
   push_cast
   ring
theorem jc:Summable (fun j:ℕ=>bv
   (aj j)):=by
 have e3:=(show Tendsto aj atTop atTop by
  unfold aj
  exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:ℝ)<2)).eventually
   gD
 have e4:=jF
 have ea: ∀ᶠ j:ℕ in atTop,
   ‖bv (aj j)‖ ≤
    (1:ℝ)/(j+1:ℕ)^3:=by
  filter_upwards [e3,e4] with j e3 e4
  rw [Real.norm_of_nonneg (by
   unfold bv a7
   positivity)]
  exact e3.trans e4
 have eb:Summable (fun j:ℕ=>(1:ℝ)/(j+1:ℕ)^3):=by
  simpa [one_div] using (summable_nat_add_iff 1).mpr
   (Real.summable_one_div_nat_pow.mpr (by norm_num:1<3))
 exact eb.of_norm_bounded_eventually_nat ea
theorem iN:(∑'j:ℕ,volume (be (aj j)))≠
   (⊤ :ENNReal):=by
 have e3:
   (∑'j:ℕ,ENNReal.ofReal
    (bv (aj j)))≠
    (⊤ :ENNReal):=jc.tsum_ofReal_ne_top
 apply ne_top_of_le_ne_top e3
 apply ENNReal.tsum_le_tsum
 intro j
 exact gO _
theorem gC: ∀ᵐ α:ℝ ∂volume, ∀ᶠ j:ℕ in atTop,α∉be (aj j):=iK
  (fun j=>be (aj j))
  iN
end
end ah.U
end AlgebraicCorridorExceptionalSummable
section AlgebraicCorridorCofactors
namespace ah
noncomputable section
open scoped BigOperators
def aP {t:ℕ}
  (A:Matrix (Fin t) (Fin (t+1)) ℤ) (j:Fin (t+1)):ℤ:=(-1:ℤ)^j.val*(A.submatrix id j.succAbove).det
def b4 {t:ℕ} (row:Fin (t+1)->ℤ)
  (A:Matrix (Fin t) (Fin (t+1)) ℤ):Matrix (Fin (t+1)) (Fin (t+1)) ℤ:=
 Matrix.of (Fin.cons row (fun i=>A i):Fin (t+1)->Fin (t+1)->ℤ)
@[simp] theorem eV {t:ℕ} (row:Fin (t+1)->ℤ)
  (A:Matrix (Fin t) (Fin (t+1)) ℤ) (k:Fin (t+1)):
  b4 row A 0 k=row k:=by
 simp [b4]
@[simp] theorem ks {t:ℕ} (row:Fin (t+1)->ℤ)
  (A:Matrix (Fin t) (Fin (t+1)) ℤ) (i:Fin t) (k:Fin (t+1)):
  b4 row A i.succ k=A i k:=by
 simp [b4]
theorem cQ {t:ℕ}
  (A:Matrix (Fin t) (Fin (t+1)) ℤ) (row:Fin (t+1)->ℤ):
  (∑j,row j*aP A j)=Matrix.det (b4 row A):=by
 rw [Matrix.det_succ_row_zero]
 apply Finset.sum_congr rfl
 intro j _
 have e3:
   Matrix.submatrix (b4 row A) Fin.succ j.succAbove=A.submatrix id j.succAbove:=by
  ext i k
  simp [Matrix.submatrix_apply]
 rw [e3,eV]
 simp only [aP]
 ring
theorem iD {t:ℕ}
  (A:Matrix (Fin t) (Fin (t+1)) ℤ) (i:Fin t):
  ∑j,A i j*aP A j=0:=by
 rw [cQ]
 apply Matrix.det_zero_of_row_eq (M:=b4 (fun j=>A i j) A)
  (Fin.succ_ne_zero i).symm
 funext k
 simp
theorem e5 {t:ℕ}
  (A:Matrix (Fin t) (Fin (t+1)) ℤ) (j:Fin (t+1))
  (e3:(A.submatrix id j.succAbove).det≠0):
  aP A≠0:=by
 have hj:aP A j≠0:=
  mul_ne_zero (pow_ne_zero _ (by decide:(-1:ℤ)≠0)) e3
 intro hzero
 exact hj (congrFun hzero j)
theorem eh {t d:ℕ} {R:ℝ}
  (A:Matrix (Fin t) (Fin (t+1)) ℤ)
  (hA: ∀i j, |(A i j:ℝ)| ≤R^d) (j:Fin (t+1)):
  |(aP A j:ℝ)| ≤(t.factorial:ℝ)*R^(d*t):=by
 have ea:=Matrix.det_le
  (A:=(A.submatrix id j.succAbove).map (fun z:ℤ=>(z:ℝ)))
  (abv:=(AbsoluteValue.abs:AbsoluteValue ℝ ℝ)) (x:=R^d)
  (fun i k=>by simpa using hA i (j.succAbove k))
 have e4: |(aP A j:ℝ)| =
   |((A.submatrix id j.succAbove).det:ℝ)| :=by
  simp [aP,abs_mul,abs_pow]
 rw [e4,Int.cast_det]
 have e3: |((A.submatrix id j.succAbove).map (fun z:ℤ=>(z:ℝ))).det| ≤
   (Fintype.card (Fin t)).factorial•(R^d)^Fintype.card (Fin t):=ea
 simpa only [Fintype.card_fin,nsmul_eq_mul,<-pow_mul] using e3
end
end ah
end AlgebraicCorridorCofactors
section AlgebraicCorridorMaximalMinor
namespace ah
noncomputable section
open scoped BigOperators
theorem d0 {r c t:ℕ}
  (M:Matrix (Fin r) (Fin c) ℤ) (Y:Fin t->Fin r) (e3:Fin t->Fin c)
  (e4:(M.submatrix Y e3).det≠0):Function.Injective Y:=by
 intro i j heq
 by_contra hij
 apply e4
 apply Matrix.det_zero_of_row_eq hij
 funext k
 exact congrArg (fun a=>M a (e3 k)) heq
theorem eM {r c t:ℕ}
  (M:Matrix (Fin r) (Fin c) ℤ) (Y:Fin t->Fin r) (e3:Fin t->Fin c)
  (e4:(M.submatrix Y e3).det≠0):Function.Injective e3:=by
 intro i j heq
 by_contra hij
 apply e4
 apply Matrix.det_zero_of_column_eq hij
 intro k
 exact congrArg (M (Y k)) heq
theorem eR {r c t:ℕ}
  (M:Matrix (Fin r) (Fin c) ℤ) (Y:Fin t->Fin r) (e3:Fin t->Fin c)
  (e4:(M.submatrix Y e3).det≠0):t≤r:=by
 simpa only [Fintype.card_fin] using Fintype.card_le_of_injective Y (d0 M Y e3 e4)
theorem eI {r:ℕ}
  (M:Matrix (Fin r) (Fin (r+1)) ℤ):
  ∃t:ℕ,t≤r/\ ∃Y:Fin t->Fin r, ∃e3:Fin t->Fin (r+1),Function.Injective Y/\Function.Injective e3/\(M.submatrix Y e3).det≠0/\ ∀(ea:Fin (t+1)->Fin r) (e4:Fin (t+1)->Fin (r+1)),(M.submatrix ea e4).det=0:=by
 classical
 let P:ℕ->Prop:=fun t=>
  ∃Y:Fin t->Fin r, ∃e3:Fin t->Fin (r+1),(M.submatrix Y e3).det≠0
 have hzero:P 0:=by
  refine ⟨Fin.elim0,Fin.elim0, ?_⟩
  simp
 let t:=Nat.findGreatest P r
 have ht:P t:=Nat.findGreatest_spec (Nat.zero_le r) hzero
 obtain ⟨Y,e3,eb⟩:=ht
 refine ⟨t,Nat.findGreatest_le r,Y,e3,d0 M Y e3 eb,eM M Y e3 eb,eb, ?_⟩
 intro ea e4
 by_contra f1
 have hbound:=eR M ea e4 f1
 have f2:=Nat.le_findGreatest hbound (show P (t+1) from ⟨ea,e4,f1⟩)
 change t+1≤t at f2
 omega
theorem ef {r d:ℕ} {R:ℝ}
  (M:Matrix (Fin r) (Fin (r+1)) ℤ) (hR:1≤R)
  (hM: ∀i j, |(M i j:ℝ)| ≤R^d):
  ∃t:ℕ,t≤r/\ ∃e3:Fin (t+1)->Fin (r+1), ∃weight:Fin (t+1)->ℤ,Function.Injective e3/\weight≠0/\(∀i, ∑j,M i (e3 j)*weight j=0)/\(∀j, |(weight j:ℝ)| ≤(r.factorial:ℝ)*R^(d*r)):=by
 classical
 obtain ⟨t,eb,Y,e4, _hrows,h6,hh,hl⟩:=eI M
 have ea: ∃extra:Fin (r+1),extra∉Set.range e4:=by
  by_contra f1
  push_neg at f1
  have h7:Function.Surjective e4:=f1
  have h5:=Fintype.card_le_of_surjective e4 h7
  simp only [Fintype.card_fin] at h5
  omega
 obtain ⟨extra,ea⟩:=ea
 let e3:Fin (t+1)->Fin (r+1):=Fin.cons extra e4
 let A:Matrix (Fin t) (Fin (t+1)) ℤ:=M.submatrix Y e3
 let weight:Fin (t+1)->ℤ:=aP A
 have g2:Function.Injective e3:=Fin.cons_injective_of_injective ea h6
 have h3:(A.submatrix id (0:Fin (t+1)).succAbove).det≠0:=by
  simpa only [A,e3,Matrix.submatrix,Matrix.of_apply,Fin.succAbove_zero,Fin.cons_succ,id_eq] using hh
 refine ⟨t,eb,e3,weight,g2,e5 A 0 h3, ?_, ?_⟩
 ·intro i
  change (∑j,(fun j=>M i (e3 j)) j*aP A j)=0
  rw [cQ]
  have g1:
    b4 (fun j=>M i (e3 j)) A=
     M.submatrix (Fin.cons i Y) e3:=by
   ext j k
   cases j using Fin.cases<;>simp [A,Matrix.submatrix_apply]
  rw [g1]
  exact hl (Fin.cons i Y) e3
 ·intro j
  have h0:=eh A
   (fun i k=>hM (Y i) (e3 k)) j
  have f2:(t.factorial:ℝ)≤(r.factorial:ℝ):=by
   exact_mod_cast Nat.factorial_le eb
  have h4:R^(d*t)≤R^(d*r):=pow_le_pow_right₀ hR (Nat.mul_le_mul_left d eb)
  exact h0.trans (mul_le_mul f2 h4
   (pow_nonneg (zero_le_one.trans hR) _) (Nat.cast_nonneg _))
end
end ah
end AlgebraicCorridorMaximalMinor
section AlgebraicCorridorEvaluation
namespace ah
open scoped BigOperators
theorem eG {σ:Type*} (H:MvPolynomial σ ℤ)
  {q:ℤ} {a b:σ->ℤ} (hab: ∀i,a i≡b i [ZMOD q]):
  MvPolynomial.eval a H≡MvPolynomial.eval b H [ZMOD q]:=by
 refine MvPolynomial.induction_on
  (motive:=fun P=>MvPolynomial.eval a P≡MvPolynomial.eval b P [ZMOD q]) H ?_ ?_ ?_
 ·intro c
  simpa only [MvPolynomial.eval_C] using (Int.ModEq.refl (n:=q) c)
 ·intro P Q hP hQ
  simpa only [MvPolynomial.eval_add] using hP.add hQ
 ·intro P i hP
  simpa only [MvPolynomial.eval_mul,MvPolynomial.eval_X] using hP.mul (hab i)
theorem ee (H:MvPolynomial (Fin 2) ℤ)
  (root offset:Fin 2->ℤ) (q:ℤ)
  (hzero:MvPolynomial.eval offset H=0)
  (hdiv: ∀i,q∣root i+offset i):
  q∣MvPolynomial.eval (fun i=> -root i) H:=by
 have e3: ∀i,offset i≡ -root i [ZMOD q]:=by
  intro i
  apply Int.modEq_iff_dvd.mpr
  rw [show-root i-offset i= -(root i+offset i) by ring]
  exact dvd_neg.mpr (hdiv i)
 have heval:=eG H e3
 rw [hzero] at heval
 exact Int.modEq_zero_iff_dvd.mp heval.symm
theorem cN
  {ι:Type*} [Fintype ι] (H:MvPolynomial (Fin 2) ℤ)
  (root:Fin 2->ℤ) (offset:ι->Fin 2->ℤ) (q:ι->ℕ)
  (hq: ∀i,(q i).Prime) (hinj:Function.Injective q)
  (hzero: ∀i,MvPolynomial.eval (offset i) H=0)
  (hdiv: ∀i j,(q i:ℤ)∣root j+offset i j):
  ((∏i,q i:ℕ):ℤ)∣MvPolynomial.eval (fun j=> -root j) H:=by
 apply Int.natCast_dvd.mpr
 apply Fintype.prod_dvd_of_isRelPrime
 ·intro i j hij
  apply Nat.coprime_iff_isRelPrime.mp
  apply (Nat.coprime_primes (hq i) (hq j)).mpr
  exact fun heq=>hij (hinj heq)
 ·intro i
  exact Int.natCast_dvd.mp
   (ee H root (offset i) (q i) (hzero i) (hdiv i))
theorem gG
  {ι:Type*} [Fintype ι] (H:MvPolynomial (Fin 2) ℤ)
  (root:Fin 2->ℤ) (offset:ι->Fin 2->ℤ) (q:ι->ℕ)
  (hq: ∀i,(q i).Prime) (hinj:Function.Injective q)
  (hzero: ∀i,MvPolynomial.eval (offset i) H=0)
  (hdiv: ∀i j,(q i:ℤ)∣root j+offset i j)
  (e3:(MvPolynomial.eval (fun j=> -root j) H).natAbs< ∏i,q i):
  MvPolynomial.eval (fun j=> -root j) H=0:=by
 apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
  (cN H root offset q hq hinj hzero hdiv)
 simpa only [Int.natAbs_natCast] using e3
end ah
end AlgebraicCorridorEvaluation
section AlgebraicCorridorInterpolation
namespace ah
noncomputable section
open scoped BigOperators
theorem eC (d:ℕ) (_hd:1≤d) (R:ℝ) (hR:1≤R)
  (point:Fin (an d)->Fin 2->ℤ)
  (g2: ∀i k, |(point i k:ℝ)| ≤R):
  ∃H:MvPolynomial (Fin 2) ℤ,H≠0/\H.totalDegree≤d/\(∀i,MvPolynomial.eval (point i) H=0)/\(aa H:ℝ)≤
    ((an d).factorial:ℝ)*R^(d*an d):=by
 classical
 let r:=an d
 have h0:(aN d).card=r+1:=(cw d).trans (bQ d).symm
 let enumerate:Fin (r+1)≃ ↥(aN d):=(Finset.equivFinOfCardEq h0).symm
 let monomial:Fin (r+1)->(Fin 2→₀ ℕ):=fun j=>(enumerate j).val
 have h4:Function.Injective monomial:=Subtype.val_injective.comp enumerate.injective
 have eb: ∀j,(monomial j).sum (fun _ n=>n)≤d:=
  fun j=>cz.mp (enumerate j).property
 let M:Matrix (Fin r) (Fin (r+1)) ℤ:=
  fun i j=>MvPolynomial.eval (point i) (MvPolynomial.monomial (monomial j) 1)
 have hM: ∀i j, |(M i j:ℝ)| ≤R^d:=
  fun i j=>cy (point i) (monomial j) hR (g2 i) (eb j)
 obtain ⟨t, _htr,e4,weight,h3,g1,f2,f1⟩:=ef M hR hM
 let e3:Fin (t+1)->(Fin 2→₀ ℕ):=monomial∘e4
 have ea:Function.Injective e3:=h4.comp h3
 let H:=aC e3 weight
 refine ⟨H,dv e3 weight ea g1,
  dq e3 weight (fun j=>eb (e4 j)), ?_, ?_⟩
 ·intro i
  rw [dy]
  calc
   (∑j,weight j*MvPolynomial.eval (point i) (MvPolynomial.monomial (e3 j) 1))= ∑j,M i (e4 j)*weight j:=by
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
   _=0:=f2 i
 ·have hB:0≤(r.factorial:ℝ)*R^(d*r):=mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hR) _)
  exact cP H hB
   (dr e3 weight ea hB f1)
theorem dU
  (d:ℕ) (hd:1≤d) (R:ℝ) (hR:1≤R)
  (point:Fin (an d)->Fin 2->ℤ)
  (f1: ∀i k, |(point i k:ℝ)| ≤R):
  ∃H:MvPolynomial (Fin 2) ℤ,H≠0/\H.totalDegree≤d/\(∀i,MvPolynomial.eval (point i) H=0)/\(aa H:ℝ)≤
    ((an d).factorial:ℝ)*R^(d*an d)/\
   ∀(root:Fin 2->ℤ) (q:Fin (an d)->ℕ),(∀i,(q i).Prime)->Function.Injective q->(∀i k,(q i:ℤ)∣root k+point i k)->((∏i,q i:ℕ):ℤ)∣MvPolynomial.eval (fun k=> -root k) H:=by
 obtain ⟨H,e4,ea,e3,eb⟩:=eC d hd R hR point f1
 refine ⟨H,e4,ea,e3,eb, ?_⟩
 intro root q hq hinj hdiv
 exact cN H root point q hq hinj e3 hdiv
end
end ah
end AlgebraicCorridorInterpolation
section AlgebraicCorridorNegation
namespace ah
noncomputable section
open scoped BigOperators
def aD:MvPolynomial (Fin 2) ℤ→+*MvPolynomial (Fin 2) ℤ:=MvPolynomial.eval₂Hom MvPolynomial.C (fun i=> -MvPolynomial.X i)
@[simp] theorem kt (a:ℤ):aD (MvPolynomial.C a)=MvPolynomial.C a:=by
 simp [aD]
@[simp] theorem eW (i:Fin 2):aD (MvPolynomial.X i)= -MvPolynomial.X i:=by
 simp [aD]
theorem eN (H:MvPolynomial (Fin 2) ℤ) (x:Fin 2->ℤ):MvPolynomial.eval x (aD H)=MvPolynomial.eval (fun i=> -x i) H:=by
 refine MvPolynomial.induction_on
  (motive:=fun P=>MvPolynomial.eval x (aD P)=
   MvPolynomial.eval (fun i=> -x i) P) H ?_ ?_ ?_
 ·intro a
  simp
 ·intro P Q hP hQ
  simpa only [map_add] using congrArg₂ (fun a b:ℤ=>a+b) hP hQ
 ·intro P i hP
  simp only [map_mul,eW,map_neg,MvPolynomial.eval_X,hP]
theorem ep (e:Fin 2→₀ ℕ) (a:ℤ):aD (MvPolynomial.monomial e a)=MvPolynomial.monomial e ((-1:ℤ)^e.sum (fun _ n=>n)*a):=by
 classical
 rw [aD,MvPolynomial.eval₂Hom_monomial,Finsupp.prod]
 have hpow (i:Fin 2):
   (-MvPolynomial.X i:MvPolynomial (Fin 2) ℤ)^e i=MvPolynomial.C ((-1:ℤ)^e i)*MvPolynomial.X i^e i:=by
  rw [neg_pow]
  simp only [map_pow,map_neg,map_one]
 simp_rw [hpow]
 rw [Finset.prod_mul_distrib]
 have hC:(∏i∈e.support,MvPolynomial.C ((-1:ℤ)^e i))=
   (MvPolynomial.C ((-1:ℤ)^e.sum (fun _ n=>n)):MvPolynomial (Fin 2) ℤ):=by
  rw [<-map_prod,Finset.prod_pow_eq_pow_sum]
  rfl
 have hX:(∏i∈e.support,(MvPolynomial.X i:MvPolynomial (Fin 2) ℤ)^e i)=
   MvPolynomial.monomial e 1:=by
  simpa only [Finsupp.prod] using (MvPolynomial.monic_monomial_eq (R:=ℤ) e).symm
 rw [hC,hX,<-mul_assoc,<-map_mul,MvPolynomial.C_mul_monomial]
 simp only [mul_one,one_mul,mul_comm]
theorem cg (H:MvPolynomial (Fin 2) ℤ) (e:Fin 2→₀ ℕ):MvPolynomial.coeff e (aD H)=(-1:ℤ)^e.sum (fun _ n=>n)*MvPolynomial.coeff e H:=by
 classical
 refine MvPolynomial.induction_on'
  (P:=fun P=>MvPolynomial.coeff e (aD P)=
   (-1:ℤ)^e.sum (fun _ n=>n)*MvPolynomial.coeff e P) H ?_ ?_
 ·intro u a
  rw [ep]
  by_cases e3:u=e
  ·subst u
   simp
  ·simp [MvPolynomial.coeff_monomial,e3]
 ·intro P Q hP hQ
  simp only [map_add,MvPolynomial.coeff_add,hP,hQ,mul_add]
theorem cX (H:MvPolynomial (Fin 2) ℤ):(aD H).support=H.support:=by
 ext e
 have e3:(-1:ℤ)^e.sum (fun _ n=>n)≠0:=pow_ne_zero _ (by decide)
 simp only [MvPolynomial.mem_support_iff,cg,mul_ne_zero_iff]
 exact ⟨And.right,fun h=>⟨e3,h⟩⟩
theorem ev {H:MvPolynomial (Fin 2) ℤ} (hH:H≠0):aD H≠0:=by
 intro hz
 apply hH
 apply MvPolynomial.ext
 intro e
 have e4:(-1:ℤ)^e.sum (fun _ n=>n)≠0:=pow_ne_zero _ (by decide)
 have e3:=cg H e
 rw [hz,MvPolynomial.coeff_zero] at e3
 exact (mul_eq_zero.mp e3.symm).resolve_left e4
theorem ei (H:MvPolynomial (Fin 2) ℤ):(aD H).totalDegree=H.totalDegree:=by
 simp only [MvPolynomial.totalDegree,cX]
theorem ey (H:MvPolynomial (Fin 2) ℤ):aa (aD H)=aa H:=by
 simp [aa,cX,cg,Int.natAbs_mul,Int.natAbs_pow]
end
end ah
end AlgebraicCorridorNegation
section AlgebraicCorridorValueBound
namespace ah
noncomputable section
open scoped BigOperators
theorem ew (H:MvPolynomial (Fin 2) ℤ) (e:Fin 2→₀ ℕ):(MvPolynomial.coeff e H).natAbs≤aa H:=by
 by_cases hz:MvPolynomial.coeff e H=0
 ·simp only [hz,Int.natAbs_zero]
  exact Nat.zero_le _
 ·exact Finset.le_sup (f:=fun e=>(MvPolynomial.coeff e H).natAbs)
   (MvPolynomial.mem_support_iff.mpr hz)
theorem d1 (H:MvPolynomial (Fin 2) ℤ) (e:Fin 2→₀ ℕ):
  |((MvPolynomial.coeff e H:ℤ):ℝ)| ≤(aa H:ℝ):=by
 have hc:((MvPolynomial.coeff e H).natAbs:ℝ)≤(aa H:ℝ):=by
  exact_mod_cast ew H e
 simpa only [Nat.cast_natAbs,Int.cast_abs] using hc
theorem dx (H:MvPolynomial (Fin 2) ℤ)
  {d:ℕ} {X:ℝ} (e3:H.totalDegree≤d) (hX:1≤X)
  (x:Fin 2->ℤ) (hx: ∀k, |(x k:ℝ)| ≤X):
  |(MvPolynomial.eval x H:ℝ)| ≤
   ((d+2).choose 2:ℝ)*(aa H:ℝ)*X^d:=by
 classical
 have e4:H.support⊆aN d:=by
  intro e he
  exact cz.mpr ((MvPolynomial.le_totalDegree he).trans e3)
 have hsum:MvPolynomial.eval x H=
   ∑e∈H.support,MvPolynomial.coeff e H*MvPolynomial.eval x (MvPolynomial.monomial e 1):=by
  rw [MvPolynomial.eval_eq]
  apply Finset.sum_congr rfl
  intro e _
  simp only [MvPolynomial.eval_monomial,one_mul,Finsupp.prod]
 have ea:(MvPolynomial.eval x H:ℝ)=
   ∑e∈H.support,((MvPolynomial.coeff e H:ℤ):ℝ)*(MvPolynomial.eval x (MvPolynomial.monomial e 1):ℝ):=by
  exact_mod_cast hsum
 let B:ℝ:=(aa H:ℝ)*X^d
 have hB:0≤B:=mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hX) _)
 calc
  |(MvPolynomial.eval x H:ℝ)| =
    |∑e∈H.support,((MvPolynomial.coeff e H:ℤ):ℝ)*(MvPolynomial.eval x (MvPolynomial.monomial e 1):ℝ)| :=congrArg abs ea
  _≤ ∑e∈H.support, |((MvPolynomial.coeff e H:ℤ):ℝ)*(MvPolynomial.eval x (MvPolynomial.monomial e 1):ℝ)| :=Finset.abs_sum_le_sum_abs _ _
  _≤ ∑ _e∈H.support,B:=by
   apply Finset.sum_le_sum
   intro e he
   rw [abs_mul]
   exact mul_le_mul (d1 H e)
    (cy x e hX hx ((MvPolynomial.le_totalDegree he).trans e3))
    (abs_nonneg _) (Nat.cast_nonneg _)
  _=(H.support.card:ℝ)*B:=by simp
  _≤((aN d).card:ℝ)*B:=mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card e4) hB
  _=((d+2).choose 2:ℝ)*(aa H:ℝ)*X^d:=by
   rw [cw]
   exact (mul_assoc _ _ _).symm
theorem fj
  (d:ℕ) (hd:1≤d) (R X:ℝ) (hR:1≤R) (hX:1≤X)
  (root:Fin 2->ℤ) (point:Fin (an d)->Fin 2->ℤ)
  (q:Fin (an d)->ℕ)
  (eb: ∀i k, |(point i k:ℝ)| ≤R)
  (g2: ∀k, |(root k:ℝ)| ≤X)
  (hq: ∀i,(q i).Prime) (hinj:Function.Injective q)
  (hdiv: ∀i k,(q i:ℤ)∣root k+point i k)
  (h0:((d+2).choose 2:ℝ)*(((an d).factorial:ℝ)*R^(d*an d))*X^d<((∏i,q i:ℕ):ℝ)):
  ∃F:MvPolynomial (Fin 2) ℤ,F≠0/\F.totalDegree≤d/\MvPolynomial.eval root F=0/\(aa F:ℝ)≤
    ((an d).factorial:ℝ)*R^(d*an d):=by
 obtain ⟨H,hH,e3, _hvanish,e4,ea⟩:=dU d hd R hR point eb
 have g1:=dx H e3 hX (fun k=> -root k)
  (fun k=>by simpa only [Int.cast_neg,abs_neg] using g2 k)
 have f2:=mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left e4 (Nat.cast_nonneg ((d+2).choose 2)))
  (pow_nonneg (zero_le_one.trans hX) d)
 have f1:=(g1.trans f2).trans_lt h0
 have h3:(MvPolynomial.eval (fun k=> -root k) H).natAbs< ∏i,q i:=by
  have hcast:((MvPolynomial.eval (fun k=> -root k) H).natAbs:ℝ)<((∏i,q i:ℕ):ℝ):=by
   simpa only [Nat.cast_natAbs,Int.cast_abs] using f1
  exact_mod_cast hcast
 have hzero:MvPolynomial.eval (fun k=> -root k) H=0:=by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (ea root q hq hinj hdiv)
  simpa only [Int.natAbs_natCast] using h3
 refine ⟨aD H,ev hH, ?_, ?_, ?_⟩
 ·simpa only [ei] using e3
 ·simpa only [eN] using hzero
 ·simpa only [ey] using e4
end
end ah
end AlgebraicCorridorValueBound
section AlgebraicCorridorTopPolynomial
namespace ah
noncomputable section
open scoped BigOperators
def br (m a:ℕ):Fin 2→₀ ℕ:=Finsupp.single 0 a+Finsupp.single 1 (m-a)
theorem mA (m a:ℕ):br m a 0=a:=by
 simp [br]
theorem mC (m a:ℕ):br m a 1=m-a:=by
 simp [br]
theorem mG {m a:ℕ} (ha:a≤ m):(br m a).degree=m:=by
 rw [Finsupp.degree_eq_sum]
 rw [Fin.sum_univ_two]
 simp [br,ha]
def aV (F:MvPolynomial (Fin 2) ℤ):Polynomial ℤ:= ∑a∈Finset.range (F.totalDegree+1),Polynomial.monomial a (MvPolynomial.coeff
   (br F.totalDegree a) F)
theorem dz (F:MvPolynomial (Fin 2) ℤ) (a:ℕ):(aV F).coeff a=if a≤F.totalDegree then
    MvPolynomial.coeff (br F.totalDegree a) F
   else 0:=by
 classical
 unfold aV
 rw [Polynomial.finsetSum_coeff]
 by_cases ha:a≤F.totalDegree
 ·rw [if_pos ha]
  have e4:a∈Finset.range (F.totalDegree+1):=by simp;omega
  rw [Finset.sum_eq_single a]
  ·simp
  ·intro b hb e3
   simp [Polynomial.coeff_monomial,e3]
  ·intro hnot
   exact (hnot e4).elim
 ·rw [if_neg ha]
  apply Finset.sum_eq_zero
  intro b hb
  have e3:b≠a:=by
   intro h
   subst b
   simp at hb
   omega
  simp [Polynomial.coeff_monomial,e3]
theorem el (F:MvPolynomial (Fin 2) ℤ):(aV F).natDegree≤F.totalDegree:=by
 rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
 intro n hn
 rw [dz,if_neg (by omega)]
theorem kA
  (F:MvPolynomial (Fin 2) ℤ) (hF:F≠0):
  ∃e∈F.support,e.degree=F.totalDegree:=by
 have e4:F.support.Nonempty:=by
  rw [Finset.nonempty_iff_ne_empty]
  intro e3
  apply hF
  exact MvPolynomial.support_eq_empty.mp e3
 obtain ⟨e,he,ea⟩:=Finset.exists_mem_eq_sup F.support e4
  (fun e=>e.degree)
 refine ⟨e,he, ?_⟩
 unfold MvPolynomial.totalDegree
 exact ea.symm
theorem fD
  {m:ℕ} {e:Fin 2→₀ ℕ} (he:e.degree=m):
  br m (e 0)=e:=by
 ext i
 fin_cases i
 ·simp [br]
 ·have hsum:e 0+e 1=m:=by
   rw [<-he,Finsupp.degree_eq_sum,Fin.sum_univ_two]
  simp [br]
  omega
theorem eH
  (F:MvPolynomial (Fin 2) ℤ) (hF:F≠0):
  aV F≠0:=by
 obtain ⟨e,ea,e4⟩:=kA F hF
 intro hzero
 have e3:=congrArg (fun p:Polynomial ℤ=>p.coeff (e 0)) hzero
 change (aV F).coeff (e 0)=0 at e3
 have eb:e 0≤F.totalDegree:=by
  rw [<-e4,Finsupp.degree_eq_sum,Fin.sum_univ_two]
  omega
 rw [dz,if_pos eb] at e3
 rw [fD e4] at e3
 exact (MvPolynomial.mem_support_iff.mp ea) e3
theorem is
  (F:MvPolynomial (Fin 2) ℤ) (a:ℕ):
  |(aV F).coeff a| ≤(aa F:ℤ):=by
 rw [dz]
 split_ifs
 ·have h:=d1 F
   (br F.totalDegree a)
  exact_mod_cast h
 ·simp
theorem jt
  {F:MvPolynomial (Fin 2) ℤ} {d H:ℕ}
  (hF:F≠0) (e3:F.totalDegree≤d)
  (e4:aa F≤H):
  Polynomial.map (Int.castRingHom ℝ) (aV F)∈
   U.aU d H:=by
 apply U.gU
 ·exact eH F hF
 ·exact (el F).trans e3
 ·intro i hi
  exact (is F i).trans
   (by exact_mod_cast e4)
theorem j5
  (F:MvPolynomial (Fin 2) ℤ):
  (aV F).homogenize F.totalDegree=MvPolynomial.homogeneousComponent F.totalDegree F:=by
 ext e
 rw [Polynomial.coeff_homogenize,MvPolynomial.coeff_homogeneousComponent]
 by_cases he:e 0+e 1=F.totalDegree
 ·rw [if_pos he]
  have e3:e.degree=F.totalDegree:=by
   rw [Finsupp.degree_eq_sum,Fin.sum_univ_two]
   exact he
  rw [if_pos e3,dz,
   if_pos (by omega:e 0≤F.totalDegree),fD e3]
 ·rw [if_neg he]
  have e3:e.degree≠F.totalDegree:=by
   rw [Finsupp.degree_eq_sum,Fin.sum_univ_two]
   exact he
  rw [if_neg e3]
def bk (F:MvPolynomial (Fin 2) ℤ):MvPolynomial (Fin 2) ℤ:=F-MvPolynomial.homogeneousComponent F.totalDegree F
theorem i5
  (F:MvPolynomial (Fin 2) ℤ):
  (bk F).totalDegree≤F.totalDegree-1:=by
 unfold MvPolynomial.totalDegree
 apply Finset.sup_le
 intro e he
 rw [MvPolynomial.mem_support_iff] at he
 unfold bk at he
 rw [MvPolynomial.coeff_sub,MvPolynomial.coeff_homogeneousComponent] at he
 by_cases e3:e.degree=F.totalDegree
 ·simp [e3] at he
 ·have ea:MvPolynomial.coeff e F≠0:=by
   simpa [e3] using he
  have e4:=MvPolynomial.le_totalDegree
   (MvPolynomial.mem_support_iff.mpr ea)
  have f2:F.totalDegree=
    F.support.sup (fun s=>s.sum fun _ n=>n):=rfl
  have f1:e.degree≤
    F.support.sup (fun s=>s.sum fun _ n=>n):=by
   exact e4
  have eb:e.degree≠
    F.support.sup (fun s=>s.sum fun _ n=>n):=by
   exact e3
  change e.degree≤F.support.sup (fun s=>s.sum fun _ n=>n)-1
  omega
theorem jk
  (F:MvPolynomial (Fin 2) ℤ):
  aa (bk F)≤
   aa F:=by
 have e4:=cP
  (bk F)
  (show (0:ℝ)≤aa F by positivity) (by
   intro e
   unfold bk
   rw [MvPolynomial.coeff_sub,MvPolynomial.coeff_homogeneousComponent]
   by_cases e3:e.degree=F.totalDegree
   ·simp [e3]
   ·simp only [e3,if_false,sub_zero]
    exact d1 F e)
 exact_mod_cast e4
end
end ah
end AlgebraicCorridorTopPolynomial
section AlgebraicCorridorComplexRootProximity
namespace ah
noncomputable section
theorem j2
  {α:Type*} (s:Multiset α) (f:α->ℝ) {r:ℝ}
  (hr:0<r) (hs:s≠0) (h: ∀a∈s,r<f a):
  r^s.card<(s.map f).prod:=by
 induction s using Multiset.induction_on with
 | empty=>exact (hs rfl).elim
 | cons a s ih=>
   by_cases ea:s=0
   ·subst s
    simpa using h a (Multiset.mem_cons_self a 0)
   ·have ha:r<f a:=h a (Multiset.mem_cons_self a s)
    have e3:r^s.card<(s.map f).prod:=
     ih ea (fun b hb=>h b (Multiset.mem_cons_of_mem hb))
    have e4:0<(s.map f).prod:=(pow_pos hr _).trans e3
    have hmul:=mul_lt_mul e3 ha.le hr e4.le
    simpa [pow_succ,mul_comm,mul_left_comm,mul_assoc] using hmul
theorem j1
  (p:Polynomial ℂ) (hp:p≠0) (f1:0<p.natDegree)
  (x:ℂ) {ε:ℝ} (hε:0≤ε)
  (h3:1≤ ‖p.leadingCoeff‖) (heval: ‖p.eval x‖ ≤ε):
  ∃β∈p.roots, ‖x-β‖ ≤ε^((p.natDegree:ℝ)⁻¹):=by
 let r:ℝ:=ε^((p.natDegree:ℝ)⁻¹)
 by_cases h5:ε=0
 ·subst ε
  have g1:p.eval x=0:=by
   apply norm_eq_zero.mp
   exact le_antisymm heval (norm_nonneg _)
  refine ⟨x,(Polynomial.mem_roots hp).mpr g1, ?_⟩
  simp only [sub_self,norm_zero]
  exact Real.rpow_nonneg (by norm_num) _
 by_contra hnot
 push_neg at hnot
 have ea:p.Splits:=IsAlgClosed.splits p
 have e3:p.roots.card=p.natDegree:=ea.natDegree_eq_card_roots.symm
 have h0:p.roots≠0:=by
  intro hz
  rw [hz] at e3
  simp at e3
  omega
 have hr:0<r:=by
  dsimp [r]
  exact Real.rpow_pos_of_pos (lt_of_le_of_ne hε (Ne.symm h5)) _
 have e4:=j2 p.roots
  (fun β:ℂ=> ‖x-β‖) hr h0 (fun β h6=>hnot β h6)
 have h4:r^p.natDegree=ε:=by
  dsimp [r]
  exact Real.rpow_inv_natCast_pow hε f1.ne'
 rw [e3,h4] at e4
 have g2:(p.roots.map fun β:ℂ=> ‖x-β‖).prod=
   ‖(p.roots.map fun β:ℂ=>x-β).prod‖ :=by
  induction p.roots using Multiset.induction_on with
  | empty=>simp
  | cons a s ih=>simp [ih,norm_mul]
 rw [g2] at e4
 have f2:=ea.eval_eq_prod_roots x
 have eb: ‖p.eval x‖ = ‖p.leadingCoeff‖ *
   ‖(p.roots.map fun β:ℂ=>x-β).prod‖ :=by
  rw [f2,norm_mul]
 have h7:ε< ‖p.eval x‖ :=by
  rw [eb]
  exact e4.trans_le (le_mul_of_one_le_left (norm_nonneg _) h3)
 linarith
end
end ah
end AlgebraicCorridorComplexRootProximity
section AlgebraicCorridorHomogeneousEvaluation
namespace ah
noncomputable section
theorem ji
  (F:MvPolynomial (Fin 2) ℤ) {x y:ℕ} (hy:0<y):
  (Polynomial.map (Int.castRingHom ℝ) (aV F)).eval
     ((x:ℝ)/(y:ℝ))*(y:ℝ)^F.totalDegree=
   MvPolynomial.eval ![(x:ℝ),(y:ℝ)]
    (MvPolynomial.map (Int.castRingHom ℝ)
     (MvPolynomial.homogeneousComponent F.totalDegree F)):=by
 let p:Polynomial ℝ:=Polynomial.map (Int.castRingHom ℝ) (aV F)
 have e3:p.natDegree≤F.totalDegree:=by
  dsimp [p]
  exact Polynomial.natDegree_map_le.trans
   (el F)
 have heval:=Polynomial.eval_homogenize e3
  ![(x:ℝ),(y:ℝ)] (by
   simp only [Matrix.cons_val_one,Matrix.cons_val_zero]
   exact_mod_cast hy.ne')
 have e4:p.homogenize F.totalDegree=
   MvPolynomial.map (Int.castRingHom ℝ)
    (MvPolynomial.homogeneousComponent F.totalDegree F):=by
  dsimp [p]
  rw [Polynomial.homogenize_map,j5]
 rw [e4] at heval
 simpa [p] using heval.symm
theorem kg
  (F:MvPolynomial (Fin 2) ℤ):
  MvPolynomial.map (Int.castRingHom ℝ) (bk F)+MvPolynomial.map (Int.castRingHom ℝ)
     (MvPolynomial.homogeneousComponent F.totalDegree F)=
   MvPolynomial.map (Int.castRingHom ℝ) F:=by
 unfold bk
 simp
theorem i6
  (F:MvPolynomial (Fin 2) ℤ) {x y:ℕ} (hy:0<y)
  (hzero:MvPolynomial.eval ![(x:ℤ),(y:ℤ)] F=0):
  |(Polynomial.map (Int.castRingHom ℝ) (aV F)).eval
    ((x:ℝ)/(y:ℝ))| =
   |((MvPolynomial.eval ![(x:ℤ),(y:ℤ)]
    (bk F):ℤ):ℝ)| /
    (y:ℝ)^F.totalDegree:=by
 have eb:=ji F (x:=x) hy
 have h0:MvPolynomial.eval ![(x:ℝ),(y:ℝ)]
   (MvPolynomial.map (Int.castRingHom ℝ) F)=0:=by
  have e3:=MvPolynomial.map_eval (Int.castRingHom ℝ)
   ![(x:ℤ),(y:ℤ)] F
  have e4:(((Int.castRingHom ℝ:ℤ→+*ℝ):ℤ->ℝ)∘
    ![(x:ℤ),(y:ℤ)])= ![(x:ℝ),(y:ℝ)]:=by
   funext i
   fin_cases i<;>simp
  rw [e4] at e3
  rw [hzero,map_zero] at e3
  simpa using e3.symm
 have g1:=congrArg
  (MvPolynomial.eval ![(x:ℝ),(y:ℝ)])
  (kg F)
 simp only [map_add] at g1
 have g2:MvPolynomial.eval ![(x:ℝ),(y:ℝ)]
   (MvPolynomial.map (Int.castRingHom ℝ)
    (MvPolynomial.homogeneousComponent F.totalDegree F))=
   -MvPolynomial.eval ![(x:ℝ),(y:ℝ)]
    (MvPolynomial.map (Int.castRingHom ℝ)
     (bk F)):=by
  linarith
 rw [g2] at eb
 have f1:0<(y:ℝ)^F.totalDegree:=by positivity
 have ea:=congrArg abs eb
 rw [abs_mul,abs_of_pos f1,abs_neg] at ea
 have f2:
   MvPolynomial.eval ![(x:ℝ),(y:ℝ)]
    (MvPolynomial.map (Int.castRingHom ℝ) (bk F))=
   ((MvPolynomial.eval ![(x:ℤ),(y:ℤ)]
    (bk F):ℤ):ℝ):=by
  have e3:=MvPolynomial.map_eval (Int.castRingHom ℝ)
   ![(x:ℤ),(y:ℤ)] (bk F)
  have e4:(((Int.castRingHom ℝ:ℤ→+*ℝ):ℤ->ℝ)∘
    ![(x:ℤ),(y:ℤ)])= ![(x:ℝ),(y:ℝ)]:=by
   funext i
   fin_cases i<;>simp
  rw [e4] at e3
  simpa using e3.symm
 rw [f2] at ea
 apply (eq_div_iff f1.ne').mpr
 exact ea
end
end ah
end AlgebraicCorridorHomogeneousEvaluation
section AlgebraicCorridorTopEvaluationBound
namespace ah.U
noncomputable section
theorem gH
  {N:ℝ} (hN:0<N) (F:MvPolynomial (Fin 2) ℤ)
  (hm:0<F.totalDegree) (hr:F.totalDegree≤degree N)
  (h4:aa F≤height N)
  {x y:ℕ} (hy:0<y) (hh:(x:ℝ)≤2*(y:ℝ))
  (hu:N/2≤(y:ℝ))
  (hzero:MvPolynomial.eval ![(x:ℤ),(y:ℤ)] F=0):
  |(Polynomial.map (Int.castRingHom ℝ) (aV F)).eval
    ((x:ℝ)/(y:ℝ))| ≤bK N/N:=by
 let e3:=bk F
 let m:=F.totalDegree
 have hz:0< m:=hm
 have hv:1≤ m:=hm
 have f1:e3.totalDegree≤ m-1:=by
  exact i5 F
 have hX:(1:ℝ)≤2*(y:ℝ):=by
  have hA:(1:ℝ)≤y:=by exact_mod_cast hy
  nlinarith
 have h3: ∀k:Fin 2,
   |(![(x:ℤ),(y:ℤ)] k:ℝ)| ≤2*(y:ℝ):=by
  intro k
  fin_cases k
  ·change |(x:ℝ)| ≤2*(y:ℝ)
   rw [abs_of_nonneg (Nat.cast_nonneg x)]
   exact hh
  ·change |(y:ℝ)| ≤2*(y:ℝ)
   rw [abs_of_nonneg (Nat.cast_nonneg y)]
   nlinarith
 have heval:=dx e3 f1 hX
  ![(x:ℤ),(y:ℤ)] h3
 have h5:m-1+2=m+1:=by omega
 rw [h5] at heval
 have f2:aa e3≤height N:=(jk F).trans h4
 have h0:(m+1).choose 2≤(degree N+2).choose 2:=
  Nat.choose_le_choose 2 (by omega)
 have hl:((m+1).choose 2:ℝ)≤(Y N:ℝ)+1:=by
  have g2:((m+1).choose 2:ℝ)≤
    ((degree N+2).choose 2:ℝ):=by exact_mod_cast h0
  have eb:=congrArg (fun n:ℕ=>(n:ℝ))
   (bQ (degree N))
  push_cast at eb
  calc
   ((m+1).choose 2:ℝ)≤
     ((degree N+2).choose 2:ℝ):=g2
   _=(an (degree N):ℝ)+1:=eb.symm
   _=(Y N:ℝ)+1:=rfl
 have ht:(2:ℝ)^(m-1)≤(2:ℝ)^degree N:=by
  exact pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) (by omega)
 have ho:(aa e3:ℝ)≤
   (height N:ℝ):=by exact_mod_cast f2
 have e4:(0:ℝ)<y:=by exact_mod_cast hy
 have h7:(2*(y:ℝ))^(m-1)/(y:ℝ)^m=
   (2:ℝ)^(m-1)/(y:ℝ):=by
  rw [mul_pow]
  field_simp [pow_ne_zero _ e4.ne']
  rw [pow_sub_one_mul hm.ne']
 have ea:
   (((m+1).choose 2:ℝ)*(aa e3:ℝ)*(2*(y:ℝ))^(m-1))/(y:ℝ)^m≤
    bK N/N:=by
  rw [show (((m+1).choose 2:ℝ)*(aa e3:ℝ)*(2*(y:ℝ))^(m-1))/(y:ℝ)^m=
    ((m+1).choose 2:ℝ)*(aa e3:ℝ)*((2*(y:ℝ))^(m-1)/(y:ℝ)^m) by ring,h7]
  rw [show ((m+1).choose 2:ℝ)*(aa e3:ℝ)*((2:ℝ)^(m-1)/(y:ℝ))=
    (((m+1).choose 2:ℝ)*(aa e3:ℝ)*(2:ℝ)^(m-1))/(y:ℝ) by ring]
  apply (div_le_div_iff₀ e4 hN).mpr
  unfold bK
  have h6:N≤2*(y:ℝ):=by linarith
  have g1:0≤((m+1).choose 2:ℝ)*
    (aa e3:ℝ)*(2:ℝ)^(m-1):=by
   positivity
  have hn:0≤2*((Y N:ℝ)+1)*
    (2:ℝ)^degree N*(height N:ℝ):=by positivity
  calc
   (((m+1).choose 2:ℝ)*(aa e3:ℝ)*(2:ℝ)^(m-1))*N≤
    (((m+1).choose 2:ℝ)*(aa e3:ℝ)*(2:ℝ)^(m-1))*(2*(y:ℝ)):=mul_le_mul_of_nonneg_left h6 g1
   _≤(((Y N:ℝ)+1)*(height N:ℝ)*(2:ℝ)^degree N)*(2*(y:ℝ)):=by
    gcongr
   _=(2*((Y N:ℝ)+1)*(2:ℝ)^degree N*(height N:ℝ))*(y:ℝ):=by ring
 rw [i6 F hy hzero]
 dsimp [e3,m] at heval ea⊢
 exact (div_le_div_of_nonneg_right heval (pow_nonneg e4.le _)).trans ea
end
end ah.U
end AlgebraicCorridorTopEvaluationBound
section AlgebraicCorridorAvoidanceBasics
namespace ah.U
noncomputable section
open Filter
theorem j3
  (F:MvPolynomial (Fin 2) ℤ) (hF:F≠0)
  {x y:ℕ} (hzero:MvPolynomial.eval ![(x:ℤ),(y:ℤ)] F=0):
  0<F.totalDegree:=by
 by_contra hnot
 have e3:F.totalDegree=0:=Nat.eq_zero_of_not_pos hnot
 have hconst:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp e3
 rw [hconst,MvPolynomial.eval_C] at hzero
 apply hF
 rw [hconst,hzero]
 exact MvPolynomial.C_0
theorem gV: ∀ᶠ N:ℝ in atTop, ∀(F:MvPolynomial (Fin 2) ℤ),F≠0->F.totalDegree≤degree N->aa F≤height N-> ∀{x y:ℕ},0<y->(x:ℝ)≤2*(y:ℝ)->N/2≤(y:ℝ)->MvPolynomial.eval ![(x:ℤ),(y:ℤ)] F=0->
   |(Polynomial.map (Int.castRingHom ℝ) (aV F)).eval
     ((x:ℝ)/(y:ℝ))| ≤N^((-1:ℝ)/2):=by
 filter_upwards [jU,ao] with N eb f2
 intro F hF e3 e4 x y hy f1 ea hzero
 exact (gH
  (zero_lt_one.trans f2.1)
  F (j3 F hF hzero) e3 e4
  hy f1 ea hzero).trans eb
theorem k9: ∀ᶠ N:ℝ in atTop,N^((-1:ℝ)/2)<1:=by
 filter_upwards [eventually_gt_atTop (1:ℝ)] with N hN
 rw [<-Real.rpow_zero N]
 exact Real.rpow_lt_rpow_of_exponent_lt hN (by norm_num)
theorem gQ
  {N:ℝ} (hN:N^((-1:ℝ)/2)<1)
  (F:MvPolynomial (Fin 2) ℤ) (hF:F≠0) {t:ℝ}
  (heval: |(Polynomial.map (Int.castRingHom ℝ)
   (aV F)).eval t| ≤N^((-1:ℝ)/2)):
  0<(aV F).natDegree:=by
 by_contra hnot
 have e3:(aV F).natDegree=0:=Nat.eq_zero_of_not_pos hnot
 obtain ⟨c,hc⟩:=Polynomial.natDegree_eq_zero.mp e3
 have eb:aV F≠0:=eH F hF
 have ea:c≠0:=by
  intro hz
  apply eb
  rw [<-hc,hz,Polynomial.C_0]
 have f1:(1:ℝ)≤ |(c:ℤ)| :=by exact_mod_cast Int.one_le_abs ea
 have e4: |(Polynomial.map (Int.castRingHom ℝ)
   (aV F)).eval t| = |(c:ℤ)| :=by
  rw [<-hc]
  simp
 rw [e4] at heval
 linarith
theorem i9: ∀ᶠ N:ℝ in atTop, ∀(F:MvPolynomial (Fin 2) ℤ),F≠0->F.totalDegree≤degree N->aa F≤height N-> ∀{x y:ℕ},0<y->(x:ℝ)≤2*(y:ℝ)->N/2≤(y:ℝ)->MvPolynomial.eval ![(x:ℤ),(y:ℤ)] F=0-> ∃p:Polynomial ℤ,p=aV F/\p≠0/\0<p.natDegree/\p.natDegree≤degree N/\(Polynomial.map (Int.castRingHom ℝ) p∈
     aU (degree N) (height N))/\
    |(Polynomial.map (Int.castRingHom ℝ) p).eval
     ((x:ℝ)/(y:ℝ))| ≤N^((-1:ℝ)/2):=by
 filter_upwards [gV,k9] with N e4 e3
 intro F hF hd hh x y hy hx ea hz
 have heval:=e4 F hF hd hh hy hx ea hz
 exact ⟨aV F,rfl,eH F hF,gQ e3 F hF heval,(el F).trans hd,jt hF hd hh,heval⟩
end
end ah.U
end AlgebraicCorridorAvoidanceBasics
section AlgebraicCorridorIntegerRoot
namespace ah
noncomputable section
theorem gN
  (p:Polynomial ℤ) (hp:p≠0):
  1≤ ‖(p.map (Int.castRingHom ℂ)).leadingCoeff‖ :=by
 rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective]
 have h:=Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.mpr hp)
 have hr:(1:ℝ)≤ |(p.leadingCoeff:ℝ)| :=by exact_mod_cast h
 simpa using hr
theorem ie
  (p:Polynomial ℤ) (hp:p≠0) (hd:0<p.natDegree)
  (t:ℝ) {ε:ℝ} (hε:0≤ε)
  (heval: |(p.map (Int.castRingHom ℝ)).eval t| ≤ε):
  ∃β∈(p.map (Int.castRingHom ℂ)).roots, ‖(t:ℂ)-β‖ ≤ε^((p.natDegree:ℝ)⁻¹):=by
 have e4:p.map (Int.castRingHom ℂ)≠0:=by
  intro hz
  apply hp
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  simpa using hz
 have e3:(p.map (Int.castRingHom ℂ)).natDegree=p.natDegree:=Polynomial.natDegree_map_eq_of_injective Int.cast_injective p
 have heq:(p.map (Int.castRingHom ℂ)).eval (t:ℂ)=
   (((p.map (Int.castRingHom ℝ)).eval t:ℝ):ℂ):=by
  clear hp hd heval e4 e3
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq=>simp [ihp,ihq]
  | monomial n a=>simp
 have ea: ‖(p.map (Int.castRingHom ℂ)).eval (t:ℂ)‖ ≤ε:=by
  rw [heq,Complex.norm_real,Real.norm_eq_abs]
  exact heval
 have eb:=j1
  (p.map (Int.castRingHom ℂ)) e4 (by rwa [e3]) (t:ℂ) hε
  (gN p hp) ea
 simpa only [e3] using eb
namespace U
theorem ib: ∀ᶠ N:ℝ in Filter.atTop, ∀p:Polynomial ℤ,p≠0->0<p.natDegree->p.natDegree≤degree N-> ∀t:ℝ, |(p.map (Int.castRingHom ℝ)).eval t| ≤N^((-1:ℝ)/2)-> ∃β∈(p.map (Int.castRingHom ℂ)).roots, ‖(t:ℂ)-β‖ ≤a7 N^2:=by
 filter_upwards [ao,fO]
  with N ea eb
 intro p hp e3 e4 t heval
 have hN:0<N:=zero_lt_one.trans ea.1
 obtain ⟨β,f2,f1⟩:=ie
  p hp e3 t (Real.rpow_nonneg hN.le _) heval
 refine ⟨β,f2,f1.trans (le_trans ?_ eb)⟩
 rw [<-Real.rpow_mul hN.le]
 apply Real.rpow_le_rpow_of_exponent_le ea.1.le
 have g2:(0:ℝ)<p.natDegree:=by exact_mod_cast e3
 have hdPos:(0:ℝ)<degree N:=by exact_mod_cast e3.trans_le e4
 have g1:(p.natDegree:ℝ)≤degree N:=by exact_mod_cast e4
 have hdiv:=div_le_div_of_nonneg_left (by norm_num:(0:ℝ)≤1)
  (by positivity:0<2*(p.natDegree:ℝ))
  (show 2*(p.natDegree:ℝ)≤2*(degree N:ℝ) by linarith)
 calc (-1:ℝ)/2*(p.natDegree:ℝ)⁻¹= -(1/(2*(p.natDegree:ℝ))):=by ring
  _≤ -(1/(2*(degree N:ℝ))):=neg_le_neg hdiv
  _=(-1:ℝ)/(2*(degree N:ℝ)):=by ring
theorem gZ: ∀ᶠ N:ℝ in Filter.atTop, ∀(F:MvPolynomial (Fin 2) ℤ),F≠0->F.totalDegree≤degree N->aa F≤height N-> ∀(x y:ℕ) (α:ℝ),0<y->(x:ℝ)≤2*(y:ℝ)->N/2≤(y:ℝ)-> |(x:ℝ)/(y:ℝ)-α| ≤a7 N->MvPolynomial.eval ![(x:ℤ),(y:ℤ)] F=0->α∈be N:=by
 have e3:=dO.eventually
  (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))
 filter_upwards [i9,ib,e3] with N eb f1 e3
 intro F hF hd hh x y α hy hx h4 h5 hz
 obtain ⟨p,h7,hp,h3,f2,e4,heval⟩:=eb F hF hd hh hy hx h4 hz
 obtain ⟨β,ho,ea⟩:=f1 p hp h3 f2 ((x:ℝ)/(y:ℝ)) heval
 have g1:(p.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ)=
   p.map (Int.castRingHom ℂ):=by
  rw [Polynomial.map_map]
  congr 1
 have h0:β∈((p.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ)).roots:=by
  rwa [g1]
 apply iT e4 h0
 have hn: |(x:ℝ)/(y:ℝ)-β.re| ≤a7 N^2:=by
  have h:=Complex.abs_re_le_norm ((((x:ℝ)/(y:ℝ):ℝ):ℂ)-β)
  simpa using h.trans ea
 have hl: |α-(x:ℝ)/(y:ℝ)| ≤a7 N:=by
  simpa only [abs_sub_comm] using h5
 have g2:=abs_add_le (α-(x:ℝ)/(y:ℝ))
  ((x:ℝ)/(y:ℝ)-β.re)
 have h6:0<a7 N:=Real.exp_pos _
 have hsum: |α-β.re| ≤a7 N+a7 N^2:=by
  rw [sub_add_sub_cancel] at g2
  linarith
 exact hsum.trans_lt (by nlinarith)
end U
end
end ah
end AlgebraicCorridorIntegerRoot
section DirectionH4
namespace ah.U
noncomputable section
open Filter MeasureTheory
theorem iz: ∀ᶠ N:ℝ in atTop, ∀α∈aA,α∉be N->bL N α:=by
 have e3:=dO.eventually
  (Iio_mem_nhds (show (0:ℝ)<1/3 by norm_num))
 filter_upwards [ao,e3,gZ] with N eb e3 hzero
 intro α f1 hnot p hp F hF hd hh hz
 have f2:α<5/3:=f1.2
 have e4:(0:ℝ)<p.y:=lt_of_lt_of_le (by linarith [eb.1]) hp.2.2.1
 have hy:0<p.y:=by exact_mod_cast e4
 have ea:(p.x:ℝ)/(p.y:ℝ)≤2:=by
  have h:=(abs_le.mp hp.2.2.2.2).2
  linarith
 have hx:(p.x:ℝ)≤2*(p.y:ℝ):=(div_le_iff₀ e4).mp ea
 exact hnot (hzero F hF hd hh p.x p.y α hy hx hp.2.2.1 hp.2.2.2.2 hz)
theorem jr: ∀ᵐ α:ℝ ∂volume.restrict aA, ∀ᶠ j:ℕ in atTop,bL (aj j) α:=by
 have e4:Tendsto aj atTop atTop:=by
  exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:ℝ)<2)
 have ea:=e4.eventually iz
 have f1:=gC
 have e3: ∀ᵐ α:ℝ ∂volume.restrict aA, ∀ᶠ j:ℕ in atTop,α∉be (aj j):=ae_restrict_of_ae f1
 filter_upwards [e3,ae_restrict_mem (by
  exact measurableSet_Ioo:MeasurableSet aA)]
  with α f2 eb
 filter_upwards [ea,f2] with j hj hnot
 exact hj α eb hnot
end
end ah.U
end DirectionH4
section E1212ProofH4
namespace ah
open Filter MeasureTheory U
theorem lY:OMA.bs.H4:=by
 filter_upwards [jr] with α e3
 filter_upwards [e3] with j hj
 intro x y h1 h2 h3 h4 h5 F hF hd hh
 exact hj ⟨x,y⟩ ⟨h1,h2,h3,h4,h5⟩ F hF hd hh
end ah
end E1212ProofH4
theorem lw:OMA.bs.H4:=ah.lY
end
theorem m9:OMA.dj.H1:=OMA.bs.main lt lu lv lw
end
section
namespace OMA.gx
open OMA.S_erdos_1212
def R (G:ℕ×ℕ->Prop) (F:Finset (ℕ×ℕ)) (a b:ℕ×ℕ):Prop:=G a/\G b/\a∉F/\b∉F/\LatticeAdj a b
def A (G:ℕ×ℕ->Prop) (F:Finset (ℕ×ℕ)) (x:ℕ×ℕ):Set (ℕ×ℕ):={w | Relation.ReflTransGen (R G F) x w}
theorem decomp (G:ℕ×ℕ->Prop) (F:Finset (ℕ×ℕ)) (x w:ℕ×ℕ)
  (h:Relation.ReflTransGen (R G F) x w):
  w=x\/ ∃y,R G F x y/\y≠x/\Relation.ReflTransGen (R G (insert x F)) y w:=by
 induction h with
 | refl=>exact Or.inl rfl
 | @tail u w' hxu huw ih=>
  by_cases hw:w'=x
  ·exact Or.inl hw
  ·right
   by_cases hu:u=x
   ·subst hu
    exact ⟨w',huw,hw,Relation.ReflTransGen.refl⟩
   ·obtain ⟨y,hy,e4,e3⟩:=ih.resolve_left hu
    obtain ⟨g1,g2,f1,f2,adj⟩:=huw
    refine ⟨y,hy,e4,e3.tail ⟨g1,g2, ?_, ?_,adj⟩⟩
    ·simp only [Finset.mem_insert,not_or]
     exact ⟨hu,f1⟩
    ·simp only [Finset.mem_insert,not_or]
     exact ⟨hw,f2⟩
theorem lM (x:ℕ×ℕ):{y:ℕ×ℕ | LatticeAdj x y}.Finite:=by
 apply ((Set.finite_Iic (x.1+1)).prod (Set.finite_Iic (x.2+1))).subset
 intro y hy
 change LatticeAdj x y at hy
 unfold LatticeAdj at hy
 simp only [Set.mem_prod,Set.mem_Iic]
 omega
theorem step (G:ℕ×ℕ->Prop) (F:Finset (ℕ×ℕ)) (x:ℕ×ℕ) (e3:(A G F x).Infinite): ∃y,R G F x y/\y≠x/\(A G (insert x F) y).Infinite:=by
 by_contra ea
 apply e3
 have e4:A G F x⊆{x}∪ ⋃y∈{y | R G F x y/\y≠x},A G (insert x F) y:=by
  intro w hw
  rcases decomp G F x w hw with rfl | ⟨y,hy,f1,eb⟩
  ·exact Or.inl rfl
  ·exact Or.inr (Set.mem_biUnion ⟨hy,f1⟩ eb)
 refine Set.Finite.subset (Set.Finite.union (Set.finite_singleton x) ?_) e4
 refine Set.Finite.biUnion ?_ fun y hy=> ?_
 ·exact (lM x).subset fun y hy=>hy.1.2.2.2.2
 ·exact Set.not_infinite.mp fun hi=>ea ⟨y,hy.1,hy.2,hi⟩
def St (G:ℕ×ℕ->Prop):Type:={s:(ℕ×ℕ)×Finset (ℕ×ℕ)//G s.1/\s.1∉s.2/\(A G s.2 s.1).Infinite}
noncomputable def next (G:ℕ×ℕ->Prop) (s:St G):St G:=
 ⟨(Classical.choose (step G s.1.2 s.1.1 s.2.2.2),insert s.1.1 s.1.2),by
  obtain ⟨hR,e4,e3⟩:=Classical.choose_spec (step G s.1.2 s.1.1 s.2.2.2)
  refine ⟨hR.2.1, ?_,e3⟩
  simp only [Finset.mem_insert,not_or]
  exact ⟨e4,hR.2.2.2.1⟩⟩
end OMA.gx
open OMA.gx in
theorem ma:OMA.dj.H2:=by
 intro G v hv eb
 have h0:(A G ∅ v).Infinite:=by
  refine eb.mono fun w hw=> ?_
  exact Relation.ReflTransGen.mono (fun a b h=>⟨h.1,h.2.1,Finset.notMem_empty _,Finset.notMem_empty _,h.2.2⟩) v w hw
 let s0:St G:=⟨(v, ∅),hv,Finset.notMem_empty _,h0⟩
 let seq:ℕ->St G:=fun n=>(next G)^[n] s0
 have e3: ∀n,R G (seq n).1.2 (seq n).1.1 (seq (n+1)).1.1/\
   (seq (n+1)).1.2=insert (seq n).1.1 (seq n).1.2:=by
  intro n
  have e:seq (n+1)=next G (seq n):=Function.iterate_succ_apply' (next G) n s0
  rw [e]
  exact ⟨(Classical.choose_spec (step G (seq n).1.2 (seq n).1.1 (seq n).2.2.2)).1,rfl⟩
 have ea: ∀n, ∀m<n,(seq m).1.1∈(seq n).1.2:=by
  intro n
  induction n with
  | zero=>intro m hm;omega
  | succ n ih=>
   intro m hm
   rw [(e3 n).2,Finset.mem_insert]
   rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | h
   ·exact Or.inr (ih m h)
   ·exact Or.inl (h▸rfl)
 refine ⟨fun n=>(seq n).1.1,fun m n f1=> ?_,fun n=>(seq n).2.1,
  fun n=>(e3 n).1.2.2.2.2⟩
 by_contra f2
 have e4:(seq m).1.1=(seq n).1.1:=f1
 rcases Nat.lt_or_gt_of_ne f2 with h | h
 ·have h1:=ea n m h
  rw [e4] at h1
  exact (seq n).2.2.1 h1
 ·have h1:=ea m n h
  rw [<-e4] at h1
  exact (seq m).2.2.1 h1
end
theorem OMA.solution:type_of% @OMA.S_erdos_1212.main:=OMA.dj.main m9 ma
