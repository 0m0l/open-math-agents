import OMAReductions.R_wp_1_factorization_conjecture_R2_H2_R2_H2_R1_H2_R1
import Mathlib
/-! Proof of hole `H2` of the palette reduction `wp-1-factorization-conjecture.R2.H2.R2.H2.R1.H2.R1` (merged on main); its sibling `H1`
(the absorber) is also proved on main, so this file completes the palette step. -/
section
namespace Qa.Qb.Qe
namespace OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1
end OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1
end Qa.Qb.Qe
namespace Qa.Qb.Cut
open Finset
variable {V : Type} [Fintype V]
def Ql (Qc:Bool) (side:V->Bool):Finset (V×Bool):=
 open Classical in Finset.univ.filter λ p => Qc = true -> p.2 = side p.1
def Qn (H:SimpleGraph V) (p q:V×Bool):Prop:=H.Adj p.1 q.1/\p.2≠q.2
noncomputable def eC (H:SimpleGraph V) (X Y:Finset (V×Bool)):ℕ:=
 open Classical in ((X ×ˢ Y).filter λ pq => Qn H pq.1 pq.2).card
open Classical in
def Zs (H:SimpleGraph V) (Qc:Bool) (side:V->Bool) (κ:ℝ):Prop:=
 ∀X⊆Ql Qc side,κ*min (X.card:ℝ) ((Ql Qc side\X).card:ℝ)<=
  eC H X (Ql Qc side\X)
end Qa.Qb.Cut
end
section
namespace Qa.Qb.T2
open Finset
variable {V : Type} [Fintype V]
lemma Qf (p:V->Prop) [DecidablePred p]:{x | p x}.ncard= #(univ.filter p):=by
 rw[<-Set.ncard_coe_finset];congr 1;ext x;simp
lemma WD (s:Finset V):{x | x∈s}.ncard= #s:=by
 rw[<-Set.ncard_coe_finset];rfl
lemma Zj (H:SimpleGraph V) [DecidableRel H.Adj] (x:V):
  H.degree x= #(univ.filter (H.Adj x)):=by
 rw[<-SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.neighborFinset_eq_filter]
variable [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
end Qa.Qb.T2
end
section
namespace Qa.Qb.Greedy
open Finset
variable {X : Type} [Fintype X] [DecidableEq X]
def vs (e:Sym2 X):Finset X:=Finset.univ.filter (· ∈e)
lemma Qbt (e:Sym2 X):(vs e).card<=2:=by
 induction e using Sym2.ind with
 | _ x y=>
  have:vs s(x,y)⊆{x,y}:=by
   intro z hz;simp only[vs,mem_filter,mem_univ,true_and,Sym2.mem_iff] at hz;simpa using hz
  exact(Finset.card_le_card this).trans (Finset.card_le_two)
section Count
def Wu (e:Sym2 X) (z:X) (e':Sym2 X) (z':X):Prop:=
 ∃a∈e,∃a'∈e',s(a,z)=s(a',z')
omit [Fintype X] [DecidableEq X] in
lemma Qcb {e e':Sym2 X} {z z':X} (h:Wu e z e' z'):Wu e' z' e z:=by
 obtain⟨a,ha,a',ha',h⟩:=h;exact⟨a',ha',a,ha,h.symm⟩
open Classical in
noncomputable def Qk (x0:X) (Qg:Sym2 X->Finset X) (S:Finset (Sym2 X)):
  Finset (Sym2 X->X):=
 (Fintype.piFinset (λ e=>if e∈S then Qg e else{x0})).filter
  (λ ψ=> ∀e∈S,∀e'∈S,e≠e'-> ¬Wu e (ψ e) e' (ψ e'))
lemma QI {x0:X} {Qg:Sym2 X->Finset X} {S:Finset (Sym2 X)} {ψ:Sym2 X->X}:
  ψ∈Qk x0 Qg S↔(∀e,(e∈S->ψ e∈Qg e)/\(e∉S->ψ e=x0))/\
   ∀e∈S,∀e'∈S,e≠e'-> ¬Wu e (ψ e) e' (ψ e'):=by
 classical
 unfold Qk
 rw[mem_filter,Fintype.mem_piFinset]
 apply and_congr_left'
 apply forall_congr'
 intro e
 by_cases h:e∈S<;>simp[h]
lemma QaI (x0:X) (Qg:Sym2 X->Finset X) (T:Finset (Sym2 X)) (e':Sym2 X) (z':X):
  ((Qk x0 Qg T).filter (λ ψ=>ψ e'=z')).card<=(Qk x0 Qg (T.erase e')).card:=by
 classical
 refine Finset.card_le_card_of_injOn (λ ψ=>Function.update ψ e' x0) ?_ ?_
 · intro ψ hψ
   simp only[coe_filter,Set.mem_ofPred_eq] at hψ
   obtain⟨hψ1,-⟩:=hψ
   rw[QI] at hψ1
   simp only[mem_coe,QI]
   refine⟨λ e=>⟨λ he=> ?_,λ he=> ?_⟩,λ e he e2 he2 hne=> ?_⟩
   · have hne:e≠e':=ne_of_mem_erase he
     rw[Function.update_of_ne hne];exact(hψ1.1 e).1 (mem_of_mem_erase he)
   · by_cases h:e=e'
     ·subst h;simp
     · rw[Function.update_of_ne h]
       exact(hψ1.1 e).2 (λ h'=>he (mem_erase.mpr ⟨h,h'⟩))
   · rw[Function.update_of_ne (ne_of_mem_erase he),Function.update_of_ne (ne_of_mem_erase he2)]
     exact hψ1.2 e (mem_of_mem_erase he) e2 (mem_of_mem_erase he2) hne
 · intro ψ1 h1 ψ2 h2 heq
   simp only[coe_filter,Set.mem_ofPred_eq] at h1 h2
   funext e
   by_cases h:e=e'
   ·subst h;rw[h1.2,h2.2]
   · have:=congrFun heq e
     simp only[Function.update_of_ne h] at this
     exact this
noncomputable def Partners (J:Finset (Sym2 X)) (e:Sym2 X) (z:X):Finset (Sym2 X×X):=
 (vs e).biUnion (λ a=>((J.filter (λ e'=>a∈e'))×ˢ {z})∪((J.filter (λ e'=>z∈e'))×ˢ {a}))
lemma Qaw {J:Finset (Sym2 X)} {e e':Sym2 X} {z z':X} (he':e'∈J)
  (h:Wu e z e' z'):(e',z')∈Partners J e z:=by
 obtain⟨a,ha,a',ha',h⟩:=h
 unfold Partners
 rw[mem_biUnion]
 refine⟨a,by simp[vs,ha], ?_⟩
 rw[Sym2.eq_iff] at h
 rw[mem_union,mem_product,mem_product]
 rcases h with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
 ·left;exact⟨mem_filter.mpr ⟨he',ha'⟩,mem_singleton_self _⟩
 ·right;exact⟨mem_filter.mpr ⟨he',ha'⟩,mem_singleton_self _⟩
end Count
end Qa.Qb.Greedy
end
section
namespace Qa.Qb.Qe
open Greedy
open Finset
namespace Qj
section Defs
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}
def Q4 (Qc:Bool) (side:V->Bool) (E:V->V->Prop) (C:V->Fin Δ->Prop):Prop:=
 (∀v,{w | E v w}.ncard={c | C v c}.ncard)/\ ∀c,if Qc then
 {v | side v/\C v c}.ncard={v | side v=false/\C v c}.ncard else Even {v | C v c}.ncard
def Wo (E:V->V->Prop) (C:V->Fin Δ->Prop):Prop:= ∃f:V->V->Fin Δ,
 (∀u v,E u v->f u v=f v u)/\(∀u v w,E u v->E u w->f u v=f u w->v=w)/\
 ∀v c,C v c↔ ∃w,E v w/\f v w=c
def Dg (E:V->V->Prop) (C:V->Fin Δ->Prop) (r:ℝ):Prop:=
 (∀v,({w | E v w}.ncard+{c | C v c}.ncard:ℝ)<=r)/\ ∀c,({v | C v c}.ncard:ℝ)<=r
lemma Qck {E1 E2:V->V->Prop} {C1 C2:V->Fin Δ->Prop}
  (h1:Wo E1 C1) (h2:Wo E2 C2)
  (s1: ∀u v,E1 u v->E1 v u) (s2: ∀u v,E2 u v->E2 v u)
  (hE: ∀u v,¬(E1 u v/\E2 u v)) (hC: ∀v c,¬(C1 v c/\C2 v c)):
  Wo (λ u v=>E1 u v\/E2 u v) (λ v c=>C1 v c\/C2 v c):=by
 classical
 obtain⟨f1,a1,b1,c1⟩:=h1
 obtain⟨f2,a2,b2,c2⟩:=h2
 refine⟨λ u v=>if E1 u v then f1 u v else f2 u v, ?_, ?_, ?_⟩
 · intro u v h
   rcases h with h | h
   ·simp[h,s1 u v h,a1 u v h]
   · have: ¬E1 u v:=λ h'=>hE u v ⟨h',h⟩
     have h': ¬E1 v u:=λ h'=>this (s1 v u h')
     simp[this,h',a2 u v h]
 · intro u v w huv huw heq
   by_cases p:E1 u v<;>by_cases q:E1 u w
   ·simp only[p,q,if_true] at heq;exact b1 u v w p q heq
   · have q2:E2 u w:=huw.resolve_left q
     simp only[p,q,if_true,if_false] at heq
     have:C1 u (f1 u v):=(c1 u _).mpr ⟨v,p,rfl⟩
     have:C2 u (f1 u v):=(c2 u _).mpr ⟨w,q2,heq.symm⟩
     exact absurd ⟨‹C1 u (f1 u v)›,this⟩ (hC u _)
   · have p2:E2 u v:=huv.resolve_left p
     simp only[p,q,if_true,if_false] at heq
     have:C1 u (f1 u w):=(c1 u _).mpr ⟨w,q,rfl⟩
     have:C2 u (f1 u w):=(c2 u _).mpr ⟨v,p2,heq⟩
     exact absurd ⟨‹C1 u (f1 u w)›,this⟩ (hC u _)
   · have p2:E2 u v:=huv.resolve_left p
     have q2:E2 u w:=huw.resolve_left q
     simp only[p,q,if_false] at heq;exact b2 u v w p2 q2 heq
 · intro v c
   constructor
   · rintro(h | h)
     · obtain⟨w,hw,hf⟩:=(c1 v c).mp h
       exact⟨w,Or.inl hw,by simp[hw,hf]⟩
     · obtain⟨w,hw,hf⟩:=(c2 v c).mp h
       have: ¬E1 v w:=λ h'=>hE v w ⟨h',hw⟩
       exact⟨w,Or.inr hw,by simp[this,hf]⟩
   · rintro⟨w,hw | hw,hf⟩
     ·left;apply(c1 v c).mpr;exact⟨w,hw,by simpa[hw] using hf⟩
     · right
       have: ¬E1 v w:=λ h'=>hE v w ⟨h',hw⟩
       apply(c2 v c).mpr;exact⟨w,hw,by simpa[this] using hf⟩
lemma WL {Qc:Bool} {side:V->Bool} {E1 E2:V->V->Prop} {C1 C2:V->Fin Δ->Prop}
  (h:Q4 Qc side (λ u v=>E1 u v\/E2 u v) (λ v c=>C1 v c\/C2 v c))
  (h1:Q4 Qc side E1 C1)
  (hE: ∀u v,¬(E1 u v/\E2 u v)) (hC: ∀v c,¬(C1 v c/\C2 v c)):
  Q4 Qc side E2 C2:=by
 have un: ∀{α:Type} [Finite α] (p q:α->Prop),(∀x,¬(p x/\q x))->
   {x | p x\/q x}.ncard={x | p x}.ncard+{x | q x}.ncard:=by
  intro α _ p q hpq
  rw[<-Set.ncard_union_eq]
  ·rfl
  ·rw[Set.disjoint_left];intro x hx hy;exact hpq x ⟨hx,hy⟩
 refine⟨λ v=> ?_,λ c=> ?_⟩
 · have a:=h.1 v
   have b:=h1.1 v
   rw[un _ _ (λ w=>hE v w),un _ _ (λ c=>hC v c)] at a
   omega
 · have a:=h.2 c
   have b:=h1.2 c
   by_cases hb:Qc=true
   · simp only[hb,if_true] at a b⊢
     have e1:{v | side v=true/\(C1 v c\/C2 v c)}.ncard={v | side v=true/\C1 v c}.ncard+{v | side v=true/\C2 v c}.ncard:=by
      rw[<-un]; · congr 1;ext v;simp only[Set.mem_setOf_eq];tauto
      ·intro v hv;exact hC v c ⟨hv.1.2,hv.2.2⟩
     have e2:{v | side v=false/\(C1 v c\/C2 v c)}.ncard={v | side v=false/\C1 v c}.ncard+{v | side v=false/\C2 v c}.ncard:=by
      rw[<-un]; · congr 1;ext v;simp only[Set.mem_setOf_eq];tauto
      ·intro v hv;exact hC v c ⟨hv.1.2,hv.2.2⟩
     rw[e1,e2] at a;omega
   · have hb':Qc=false:=by simpa using hb
     simp only[hb',Bool.false_eq_true,if_false] at a b⊢
     have e:{v | C1 v c\/C2 v c}.ncard={v | C1 v c}.ncard+{v | C2 v c}.ncard:=un _ _ (λ v=>hC v c)
     rw[e] at a
     exact(Nat.even_add.mp a).mp b
lemma WH (H:SimpleGraph V) {Qc:Bool} {side:V->Bool} {E:V->V->Prop}
  {C:V->Fin Δ->Prop} (hD:Wo E C) (hE: ∀u v,E u v->E v u/\H.Adj u v)
  (hbip:Qc=true-> ∀u v,H.Adj u v->side u≠side v):Q4 Qc side E C:=by
 classical
 obtain⟨f,hs,hp,hc⟩:=hD
 refine⟨λ v=> ?_,λ c=> ?_⟩
 · apply Set.ncard_congr (λ w _=>f v w)
   ·intro w hw;exact(hc v _).mpr ⟨w,hw,rfl⟩
   ·intro a b ha hb h;exact hp v a b ha hb h
   · intro c hcv
     obtain⟨w,hw,hf⟩:=(hc v c).mp hcv
     exact⟨w,hw,hf⟩
 ·
  let σ:V->V:=λ v=>if h: ∃w,E v w/\f v w=c then h.choose else v
  have hσ: ∀v,C v c->E v (σ v)/\f v (σ v)=c:=by
   intro v hv;have h:=(hc v c).mp hv;simp only[σ,dif_pos h];exact h.choose_spec
  have hσC: ∀v,C v c->C (σ v) c:=by
   intro v hv;obtain⟨h1,h2⟩:=hσ v hv;exact(hc _ c).mpr ⟨v,(hE _ _ h1).1,by rw[hs _ _ h1] at h2;exact h2⟩
  have hσσ: ∀v,C v c->σ (σ v)=v:=by
   intro v hv;obtain⟨h1,h2⟩:=hσ v hv;obtain⟨h3,h4⟩:=hσ _ (hσC v hv);apply(hp (σ v) _ _ h3 (hE _ _ h1).1 _);rw[h4,<-hs _ _ h1];exact h2.symm
  have hne: ∀v,C v c->σ v≠v:=by
   intro v hv h;have:=(hE _ _ (hσ v hv).1).2;rw[h] at this;exact H.loopless.irrefl _ this
  by_cases hb:Qc=true
  · simp only[hb,if_true]
    apply Set.ncard_congr (λ v _=>σ v)
    · intro v hv
      obtain⟨hv1,hv2⟩:=hv
      refine⟨?_,hσC v hv2⟩
      have:=hbip hb _ _ (hE _ _ (hσ v hv2).1).2
      cases h:side (σ v)
      ·rfl
      ·exfalso;apply this;rw[hv1,h]
    · intro a b ha hb' h
      rw[<-hσσ a ha.2,<-hσσ b hb'.2,h]
    · intro v hv
      obtain⟨hv1,hv2⟩:=hv
      refine⟨σ v,⟨?_,hσC v hv2⟩,hσσ v hv2⟩
      have:=hbip hb _ _ (hE _ _ (hσ v hv2).1).2
      cases h:side (σ v)
      ·exfalso;apply this;rw[hv1,h]
      ·rfl
  · have hb':Qc=false:=by simpa using hb
    simp only[hb',Bool.false_eq_true,if_false]
    have:(({v | C v c}.toFinset.card:ℕ):ZMod 2)=0:=by
     rw[Finset.card_eq_sum_ones,Nat.cast_sum];refine Finset.sum_involution (λ v _=>σ v) ?_ ?_ ?_ ?_
     ·intro a ha;simp;decide
     ·intro a ha _;exact hne a (by simpa using ha)
     ·intro a ha;simpa using hσC a (by simpa using ha)
     ·intro a ha;exact hσσ a (by simpa using ha)
    rw[ZMod.natCast_eq_zero_iff_even] at this
    rwa[Set.ncard_eq_toFinset_card']
end Defs
end Qj
open Finset
namespace Qj
section Tri
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}
def QH (H:SimpleGraph V) (P:V->Finset (Fin Δ)) (t:Finset (V⊕Fin Δ)):Prop:=
 ∃u v c,H.Adj u v/\c∈P u/\c∈P v/\t={Sum.inl u,Sum.inl v,Sum.inr c}
def Qv (𝒦:Finset (Finset (V⊕Fin Δ))):Prop:=
 ∀s∈𝒦,∀t∈𝒦,s≠t->(s∩t).card<=1
def TE (𝒦:Finset (Finset (V⊕Fin Δ))) (u v:V):Prop:=
 u≠v/\ ∃t∈𝒦,(Sum.inl u:V⊕Fin Δ)∈t/\(Sum.inl v:V⊕Fin Δ)∈t
def TC (𝒦:Finset (Finset (V⊕Fin Δ))) (v:V) (c:Fin Δ):Prop:=
 ∃t∈𝒦,(Sum.inl v:V⊕Fin Δ)∈t/\(Sum.inr c:V⊕Fin Δ)∈t
lemma Zv {H:SimpleGraph V} {P:V->Finset (Fin Δ)} {t:Finset (V⊕Fin Δ)}
  (h:QH H P t): ∃a b c,a≠b/\H.Adj a b/\c∈P a/\c∈P b/\t={Sum.inl a,Sum.inl b,Sum.inr c}:=by
 obtain⟨u,v,c,h1,h2,h3,h4⟩:=h
 exact⟨u,v,c,h1.ne,h1,h2,h3,h4⟩
lemma WQ {𝒦:Finset (Finset (V⊕Fin Δ))} (hd:Qv 𝒦) {s t:Finset (V⊕Fin Δ)}
  (hs:s∈𝒦) (ht:t∈𝒦) {x y:V⊕Fin Δ} (hxy:x≠y) (hxs:x∈s) (hys:y∈s)
  (hxt:x∈t) (hyt:y∈t):s=t:=by
 by_contra hne
 have:=hd s hs t ht hne
 have h2:({x,y}:Finset (V⊕Fin Δ))⊆s∩t:=by
  intro z hz;simp only[mem_insert,mem_singleton] at hz;rcases hz with rfl | rfl<;>simp[*]
 have:=(Finset.card_le_card h2).trans this
 rw[Finset.card_pair hxy] at this;omega
lemma W9 (H:SimpleGraph V) (P:V->Finset (Fin Δ)) (hΔ:0<Δ)
  {𝒦:Finset (Finset (V⊕Fin Δ))} (hT: ∀t∈𝒦,QH H P t) (hd:Qv 𝒦):
  Wo (TE 𝒦) (TC 𝒦):=by
 classical
 let tc:Finset (V⊕Fin Δ)->Fin Δ:=λ t=>
  if h: ∃c,(Sum.inr c:V⊕Fin Δ)∈t then h.choose else⟨0,hΔ⟩
 have tc_spec: ∀t∈𝒦,∀c,(Sum.inr c:V⊕Fin Δ)∈t↔tc t=c:=by
  intro t ht c;obtain⟨a,b,c',hab,-,-,-,rfl⟩:=Zv (hT t ht);have h: ∃c,(Sum.inr c:V⊕Fin Δ)∈({Sum.inl a,Sum.inl b,Sum.inr c'}:Finset (V⊕Fin Δ)):=⟨c',by simp⟩
  have hc:h.choose=c':=by
   have:=h.choose_spec;simpa using this
  simp only[tc,dif_pos h,hc];simp[eq_comm]
 let f:V->V->Fin Δ:=λ u v=>
  if h:TE 𝒦 u v then tc h.2.choose else⟨0,hΔ⟩
 have f_spec: ∀u v t,t∈𝒦->(Sum.inl u:V⊕Fin Δ)∈t->(Sum.inl v:V⊕Fin Δ)∈t->u≠v->
   f u v=tc t:=by
  intro u v t ht hu hv huv
  have h:TE 𝒦 u v:=⟨huv,t,ht,hu,hv⟩
  simp only[f,dif_pos h]
  obtain⟨hm,hu',hv'⟩:=h.2.choose_spec
  have:=WQ hd hm ht (x:=Sum.inl u) (y:=Sum.inl v) (by simpa using huv) hu' hv' hu hv
  rw[this]
 refine⟨f, ?_, ?_, ?_⟩
 · intro u v ⟨huv,t,ht,hu,hv⟩
   rw[f_spec u v t ht hu hv huv,f_spec v u t ht hv hu huv.symm]
 · intro u v w ⟨huv,t,ht,hu,hv⟩ ⟨huw,t',ht',hu',hw'⟩ heq
   rw[f_spec u v t ht hu hv huv,f_spec u w t' ht' hu' hw' huw] at heq
   obtain⟨a,b,c,hab,-,-,-,rfl⟩:=Zv (hT t ht)
   have hcm:(Sum.inr c:V⊕Fin Δ)∈({Sum.inl a,Sum.inl b,Sum.inr c}:Finset (V⊕Fin Δ)):=by simp
   have h1:=(tc_spec _ ht c).mp hcm
   have h2:=(tc_spec t' ht' c).mpr (heq.symm.trans h1)
   have:=WQ hd ht ht' (x:=Sum.inl u) (y:=Sum.inr c) (by simp) hu hcm hu' h2
   subst this
   simp only[mem_insert,mem_singleton,Sum.inl.injEq,reduceCtorEq,or_false] at hu hv hw'
   rcases hu with rfl | rfl<;>rcases hv with rfl | rfl<;>rcases hw' with rfl | rfl<;>simp_all
 · intro v c
   constructor
   · rintro⟨t,ht,hv,hc⟩
     obtain⟨a,b,c',hab,-,-,-,rfl⟩:=Zv (hT t ht)
     have hcc:c=c':=by simpa using hc
     subst hcc
     simp only[mem_insert,mem_singleton,Sum.inl.injEq,reduceCtorEq,or_false] at hv
     rcases hv with rfl | rfl
     · refine⟨b,⟨hab,_,ht,by simp,by simp⟩, ?_⟩
       rw[f_spec v b _ ht (by simp) (by simp) hab]
       exact((tc_spec _ ht c).mp (by simp))
     · refine⟨a,⟨hab.symm,_,ht,by simp,by simp⟩, ?_⟩
       rw[f_spec v a _ ht (by simp) (by simp) hab.symm]
       exact(tc_spec _ ht c).mp (by simp)
   · rintro⟨w,⟨hvw,t,ht,hv,hw⟩,hf⟩
     rw[f_spec v w t ht hv hw hvw] at hf
     exact⟨t,ht,hv,(tc_spec t ht c).mpr hf⟩
end Tri
end Qj
open Finset
namespace Qj
end Qj
open Finset
namespace Qj
section Pack
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}
def Z3 (E0:V->V->Prop) (C0:V->Fin Δ->Prop) (hE: ∀u v,E0 u v->E0 v u/\u≠v):
  SimpleGraph (V⊕Fin Δ) where
 Adj x y:=match x,y with
  | Sum.inl u,Sum.inl v=>E0 u v
  | Sum.inl v,Sum.inr c=>C0 v c
  | Sum.inr c,Sum.inl v=>C0 v c
  | Sum.inr _,Sum.inr _=>False
 symm:=⟨by
  intro x y h;rcases x with u | c<;>rcases y with v | d
  ·exact(hE u v h).1
  ·exact h
  ·exact h
  ·exact h⟩
 loopless:=⟨by
  intro x h;rcases x with u | c
  ·exact(hE u u h).2 rfl
  ·exact h⟩
def Qw (p:V×V×Fin Δ):Finset (V⊕Fin Δ):={Sum.inl p.1,Sum.inl p.2.1,Sum.inr p.2.2}
lemma Q0 {u v u' v':V} {c c':Fin Δ} (huv:u≠v):
  Qw (u,v,c)=Qw (u',v',c')↔c=c'/\((u=u'/\v=v')\/(u=v'/\v=u')):=by
 constructor
 · intro h
   have hc:(Sum.inr c:V⊕Fin Δ)∈Qw (u',v',c'):=by rw[<-h];simp[Qw]
   have hu:(Sum.inl u:V⊕Fin Δ)∈Qw (u',v',c'):=by rw[<-h];simp[Qw]
   have hv:(Sum.inl v:V⊕Fin Δ)∈Qw (u',v',c'):=by rw[<-h];simp[Qw]
   simp[Qw] at hc hu hv
   refine⟨hc, ?_⟩
   rcases hu with rfl | rfl<;>rcases hv with rfl | rfl<;>simp_all
 · rintro⟨rfl,h | h⟩
   ·obtain⟨rfl,rfl⟩:=h;rfl
   ·obtain⟨rfl,rfl⟩:=h;ext x;simp[Qw];tauto
end Pack
end Qj
open Finset
namespace Qj
section Qek
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}
noncomputable def Ze (w:V->V->Fin Δ->ℝ):Finset (Finset (V⊕Fin Δ)):=
 open Classical in ((univ : Finset (V × V × Fin Δ)).filter (λ p => w p.1 p.2.1 p.2.2 ≠ 0)).image Qw
lemma QT {w:V->V->Fin Δ->ℝ} {t:Finset (V⊕Fin Δ)}:
  t∈Ze w↔ ∃p:V×V×Fin Δ,w p.1 p.2.1 p.2.2≠0/\Qw p=t:=by
 classical
 simp[Ze]
open Classical in
noncomputable def Wg (w:V->V->Fin Δ->ℝ) (t:Finset (V⊕Fin Δ)):ℝ:=
 if h: ∃p:V×V×Fin Δ,w p.1 p.2.1 p.2.2≠0/\Qw p=t then
  w h.choose.1 h.choose.2.1 h.choose.2.2 else 0
lemma Z1 {w:V->V->Fin Δ->ℝ} (hsym: ∀u v c,w u v c=w v u c)
  (hirr: ∀u v c,w u v c≠0->u≠v) (p:V×V×Fin Δ) (hp:w p.1 p.2.1 p.2.2≠0):
  Wg w (Qw p)=w p.1 p.2.1 p.2.2:=by
 classical
 have h: ∃q:V×V×Fin Δ,w q.1 q.2.1 q.2.2≠0/\Qw q=Qw p:=⟨p,hp,rfl⟩
 unfold Wg
 rw[dif_pos h]
 obtain⟨hq,hq2⟩:=h.choose_spec
 set q:=h.choose
 obtain⟨u,v,c⟩:=q
 obtain⟨u',v',c'⟩:=p
 simp only at hq hq2 hp⊢
 rw[Q0 (hirr _ _ _ hq)] at hq2
 obtain⟨rfl,h1 | h1⟩:=hq2
 ·obtain⟨rfl,rfl⟩:=h1;rfl
 ·obtain⟨rfl,rfl⟩:=h1;exact hsym _ _ _
lemma Qem {w:V->V->Fin Δ->ℝ} (hsym: ∀u v c,w u v c=w v u c)
  (hirr: ∀u v c,w u v c≠0->u≠v) {u v:V} (huv:u≠v):
  (Ze w).filter (λ t=>(Sum.inl u:V⊕Fin Δ)∈t/\(Sum.inl v:V⊕Fin Δ)∈t)=
   ((univ:Finset (Fin Δ)).filter (λ c=>w u v c≠0)).image (λ c=>Qw (u,v,c)):=by
 classical
 ext t
 simp only[mem_filter,mem_image,mem_univ,true_and,QT]
 constructor
 · rintro⟨⟨p,hp,rfl⟩,hu,hv⟩
   obtain⟨a,b,c⟩:=p
   simp only[Qw,mem_insert,mem_singleton,Sum.inl.injEq,reduceCtorEq,or_false] at hu hv hp
   refine⟨c, ?_, ?_⟩
   · rcases hu with rfl | rfl<;>rcases hv with rfl | rfl
     ·exact absurd rfl huv
     ·exact hp
     ·rw[hsym];exact hp
     ·exact absurd rfl huv
   · rw[Q0 huv]
     refine⟨rfl, ?_⟩
     rcases hu with rfl | rfl<;>rcases hv with rfl | rfl
     ·exact absurd rfl huv
     ·left;exact⟨rfl,rfl⟩
     ·right;exact⟨rfl,rfl⟩
     ·exact absurd rfl huv
 · rintro⟨c,hc,rfl⟩
   refine⟨⟨(u,v,c),hc,rfl⟩, ?_, ?_⟩<;>simp[Qw]
lemma Wr {w:V->V->Fin Δ->ℝ} (hsym: ∀u v c,w u v c=w v u c)
  (hirr: ∀u v c,w u v c≠0->u≠v) {u v:V} (huv:u≠v):
  ∑t∈(Ze w).filter (λ t=>(Sum.inl u:V⊕Fin Δ)∈t/\(Sum.inl v:V⊕Fin Δ)∈t),Wg w t
   = ∑c,w u v c:=by
 classical
 rw[Qem hsym hirr huv,Finset.sum_image]
 · rw[Finset.sum_congr rfl (g:=λ c=>w u v c) (λ c hc=>by
    have:=(mem_filter.mp hc).2;exact Z1 hsym hirr (u,v,c) this)]
   exact Finset.sum_filter_of_ne (λ c _ h=>h)
 · intro c _ c' _ h
   rw[Q0 huv] at h
   exact h.1
lemma Qei {w:V->V->Fin Δ->ℝ} (hsym: ∀u v c,w u v c=w v u c)
  (hirr: ∀u v c,w u v c≠0->u≠v) (v:V) (c:Fin Δ):
  (Ze w).filter (λ t=>(Sum.inl v:V⊕Fin Δ)∈t/\(Sum.inr c:V⊕Fin Δ)∈t)=
   ((univ:Finset V).filter (λ u=>w v u c≠0)).image (λ u=>Qw (v,u,c)):=by
 classical
 ext t
 simp only[mem_filter,mem_image,mem_univ,true_and,QT]
 constructor
 · rintro⟨⟨p,hp,rfl⟩,hv,hc⟩
   obtain⟨a,b,c'⟩:=p
   simp[Qw] at hv hc
   subst hc
   rcases hv with rfl | rfl
   ·exact⟨b,hp,rfl⟩
   · refine⟨a,by rw[hsym];exact hp, ?_⟩
     rw[Q0 (hirr _ _ _ (by rw[hsym];exact hp))]
     exact⟨rfl,Or.inr ⟨rfl,rfl⟩⟩
 · rintro⟨u,hu,rfl⟩
   refine⟨⟨(v,u,c),hu,rfl⟩, ?_, ?_⟩<;>simp[Qw]
lemma Zn {w:V->V->Fin Δ->ℝ} (hsym: ∀u v c,w u v c=w v u c)
  (hirr: ∀u v c,w u v c≠0->u≠v) (v:V) (c:Fin Δ):
  ∑t∈(Ze w).filter (λ t=>(Sum.inl v:V⊕Fin Δ)∈t/\(Sum.inr c:V⊕Fin Δ)∈t),Wg w t
   = ∑u,w u v c:=by
 classical
 rw[Qei hsym hirr,Finset.sum_image]
 · rw[Finset.sum_congr rfl (g:=λ u=>w v u c) (λ u hu=>by
    have:=(mem_filter.mp hu).2;exact Z1 hsym hirr (v,u,c) this)]
   rw[Finset.sum_filter_of_ne (λ u _ h=>h)];exact Finset.sum_congr rfl λ u _=>hsym _ _ _
 · intro u hu u' hu' h
   have hu1:=(mem_filter.mp hu).2
   simp only at h
   rw[Q0 (hirr _ _ _ hu1)] at h
   rcases h.2 with⟨_,h2⟩ | ⟨h1,h2⟩
   ·exact h2
   ·exact absurd h2.symm (hirr _ _ _ hu1)
end Qek
end Qj
open Finset
open OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1
namespace Qj
end Qj
open Finset
namespace Qj
section Cover
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}
def AT (De:V->V->Prop) (Dc:V->Fin Δ->Prop):V⊕Fin Δ->V⊕Fin Δ->V⊕Fin Δ->Prop
 | Sum.inl u,Sum.inl v,Sum.inr c=>Dc u c/\Dc v c
 | Sum.inl v,Sum.inr c,Sum.inl u=>De v u/\Dc u c
 | Sum.inr c,Sum.inl v,Sum.inl u=>De v u/\Dc u c
 | _,_,_=>False
open Classical in
noncomputable def ZB (Je:V->V->Prop) (Jc:V->Fin Δ->Prop):Finset (Sym2 (V⊕Fin Δ)):=
 ((univ:Finset (V×V)).filter (λ p=>Je p.1 p.2)).image (λ p=>s(Sum.inl p.1,Sum.inl p.2))∪
 ((univ:Finset (V×Fin Δ)).filter (λ q=>Jc q.1 q.2)).image (λ q=>s(Sum.inl q.1,Sum.inr q.2))
lemma QC {Je:V->V->Prop} {Jc:V->Fin Δ->Prop} {e:Sym2 (V⊕Fin Δ)}:
  e∈ZB Je Jc↔(∃u v,Je u v/\e=s(Sum.inl u,Sum.inl v))\/
   (∃v c,Jc v c/\e=s(Sum.inl v,Sum.inr c)):=by
 classical
 simp only[ZB,mem_union,mem_image,mem_filter,mem_univ,true_and,Prod.exists]
 constructor
 · rintro(⟨u,v,h,rfl⟩ | ⟨v,c,h,rfl⟩)
   ·left;exact⟨u,v,h,rfl⟩
   ·right;exact⟨v,c,h,rfl⟩
 · rintro(⟨u,v,h,rfl⟩ | ⟨v,c,h,rfl⟩)
   ·left;exact⟨u,v,h,rfl⟩
   ·right;exact⟨v,c,h,rfl⟩
open Classical in
noncomputable def Qg (De:V->V->Prop) (Dc:V->Fin Δ->Prop) (e:Sym2 (V⊕Fin Δ)):
  Finset (V⊕Fin Δ):=
 Finset.univ.filter (λ z=> ∃a b,e=s(a,b)/\AT De Dc a b z)
open Classical in
lemma QbA {De:V->V->Prop} {Dc:V->Fin Δ->Prop} (u v:V):
  (Finset.univ.filter (λ c=>Dc u c/\Dc v c)).image Sum.inr⊆
   Qg De Dc s(Sum.inl u,Sum.inl v):=by
 intro z hz
 simp only[mem_image,mem_filter,mem_univ,true_and] at hz
 obtain⟨c,hc,rfl⟩:=hz
 simp only[Qg,mem_filter,mem_univ,true_and]
 exact⟨Sum.inl u,Sum.inl v,rfl,hc⟩
open Classical in
lemma Qcy {De:V->V->Prop} {Dc:V->Fin Δ->Prop} (v:V) (c:Fin Δ):
  (Finset.univ.filter (λ u=>De v u/\Dc u c)).image Sum.inl⊆
   Qg De Dc s(Sum.inl v,Sum.inr c):=by
 intro z hz
 simp only[mem_image,mem_filter,mem_univ,true_and] at hz
 obtain⟨u,hu,rfl⟩:=hz
 simp only[Qg,mem_filter,mem_univ,true_and]
 exact⟨Sum.inl v,Sum.inr c,rfl,hu⟩
end Cover
end Qj
open Finset
namespace Qj
section QdF
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}
lemma QcR (x y:V⊕Fin Δ) (e:Sym2 (V⊕Fin Δ)) (hx:x∈e) (hy:y∈e) (hxy:x≠y):
  s(x,y)=e:=by
 induction e using Sym2.ind with
 | _ p q=>
  rw[Sym2.mem_iff] at hx hy;rw[Sym2.eq_iff];rcases hx with rfl | rfl<;>rcases hy with rfl | rfl
  ·exact absurd rfl hxy
  ·left;exact⟨rfl,rfl⟩
  ·right;exact⟨rfl,rfl⟩
  ·exact absurd rfl hxy
lemma Qak (e:Sym2 (V⊕Fin Δ)) (z x y:V⊕Fin Δ) (hx:x∈insert z (vs e))
  (hy:y∈insert z (vs e)) (hxy:x≠y):s(x,y)=e\/ ∃a∈e,s(x,y)=s(a,z):=by
 simp only[mem_insert,vs,mem_filter,mem_univ,true_and] at hx hy
 rcases hx with rfl | hx<;>rcases hy with rfl | hy
 ·exact absurd rfl hxy
 ·right;exact⟨y,hy,Sym2.eq_swap⟩
 ·right;exact⟨x,hx,rfl⟩
 ·left;exact QcR x y e hx hy hxy
def gD (De:V->V->Prop) (Dc:V->Fin Δ->Prop):V⊕Fin Δ->V⊕Fin Δ->Prop
 | Sum.inl u,Sum.inl v=>De u v
 | Sum.inl v,Sum.inr c=>Dc v c
 | _,_=>False
def PD (De:V->V->Prop) (Dc:V->Fin Δ->Prop):Sym2 (V⊕Fin Δ)->Prop:=
 Sym2.lift ⟨λ x y=>gD De Dc x y\/gD De Dc y x,λ x y=>propext or_comm⟩
lemma J0 (De:V->V->Prop) (Dc:V->Fin Δ->Prop) (x y:V⊕Fin Δ):
  PD De Dc s(x,y)=(gD De Dc x y\/gD De Dc y x):=rfl
lemma QcV (De:V->V->Prop) (Dc:V->Fin Δ->Prop) (a b z:V⊕Fin Δ)
  (h:AT De Dc a b z):PD De Dc s(a,z)/\PD De Dc s(b,z):=by
 rcases a with u | c<;>rcases b with v | d<;>rcases z with x | f<;>
  simp[AT,J0,gD] at h⊢ <;>tauto
lemma QaP {De:V->V->Prop} {Dc:V->Fin Δ->Prop} {Je:V->V->Prop} {Jc:V->Fin Δ->Prop}
  (hJDe: ∀u v,¬(Je u v/\De u v)) (hJDc: ∀v c,¬(Jc v c/\Dc v c))
  (sJ: ∀u v,Je u v->Je v u) (sD: ∀u v,De u v->De v u)
  (e:Sym2 (V⊕Fin Δ)) (hJ:e∈ZB Je Jc) (hD:PD De Dc e):False:=by
 rw[QC] at hJ
 rcases hJ with⟨u,v,h,rfl⟩ | ⟨v,c,h,rfl⟩
 · simp only[J0,gD] at hD
   rcases hD with h' | h'
   ·exact hJDe u v ⟨h,h'⟩
   ·exact hJDe u v ⟨h,sD _ _ h'⟩
 · simp only[J0,gD] at hD
   rcases hD with h' | h'
   ·exact hJDc v c ⟨h,h'⟩
   ·exact h'.elim
lemma JR {De:V->V->Prop} {Dc:V->Fin Δ->Prop} {Je:V->V->Prop} {Jc:V->Fin Δ->Prop}
  (e:Sym2 (V⊕Fin Δ)) (he:e∈ZB Je Jc) (z:V⊕Fin Δ) (hz:z∈Qg De Dc e):
  (∃u v c,Je u v/\e=s(Sum.inl u,Sum.inl v)/\z=Sum.inr c/\Dc u c/\Dc v c)\/
  (∃v c u,Jc v c/\e=s(Sum.inl v,Sum.inr c)/\z=Sum.inl u/\De v u/\Dc u c):=by
 classical
 simp only[Qg,mem_filter,mem_univ,true_and] at hz
 obtain⟨a,b,hab,hAT⟩:=hz
 rw[QC] at he
 rcases he with⟨u,v,h,rfl⟩ | ⟨v,c,h,rfl⟩
 · rw[Sym2.eq_iff] at hab
   rcases z with x | c
   · exfalso
     rcases hab with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩<;>simp[AT] at hAT
   · left
     rcases hab with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
     ·exact⟨u,v,c,h,rfl,rfl,hAT⟩
     ·exact⟨u,v,c,h,rfl,rfl,hAT.2,hAT.1⟩
 · rw[Sym2.eq_iff] at hab
   rcases z with x | d
   · right
     rcases hab with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
     ·exact⟨v,c,x,h,rfl,rfl,hAT⟩
     ·exact⟨v,c,x,h,rfl,rfl,hAT⟩
   · exfalso
     rcases hab with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩<;>simp[AT] at hAT
end QdF
end Qj
open Finset
namespace Qj
section QdO
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}
lemma QcU (x y:V⊕Fin Δ):vs s(x,y)={x,y}:=by
 ext z;simp[vs,Sym2.mem_iff]
end QdO
end Qj
open Finset
namespace Qj
section QeG
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}
lemma Zw {𝒦:Finset (Finset (V⊕Fin Δ))} {u v:V} (h:TE 𝒦 u v):TE 𝒦 v u:=
 ⟨h.1.symm,by obtain⟨_,t,ht,h1,h2⟩:=h;exact⟨t,ht,h2,h1⟩⟩
lemma Jv (H:SimpleGraph V) (P:V->Finset (Fin Δ))
  {𝒮 𝒦:Finset (Finset (V⊕Fin Δ))}
  (hS: ∀s∈𝒮,QH H P s) (hK: ∀t∈𝒦,QH H P t)
  (hE: ∀u v,¬(TE 𝒮 u v/\TE 𝒦 u v)) (hC: ∀v c,¬(TC 𝒮 v c/\TC 𝒦 v c))
  {s t:Finset (V⊕Fin Δ)} (hs:s∈𝒮) (ht:t∈𝒦):(s∩t).card<=1:=by
 by_contra hcon
 push Not at hcon
 obtain⟨x,hx,y,hy,hxy⟩:=Finset.one_lt_card.mp hcon
 rw[mem_inter] at hx hy
 obtain⟨a,b,c0,-,-,-,-,hsh⟩:=Zv (hS s hs)
 rcases x with u | c<;>rcases y with v | d
 · have huv:u≠v:=λ h=>hxy (by rw[h])
   exact hE u v ⟨⟨huv,s,hs,hx.1,hy.1⟩,⟨huv,t,ht,hx.2,hy.2⟩⟩
 ·exact hC u d ⟨⟨s,hs,hx.1,hy.1⟩,⟨t,ht,hx.2,hy.2⟩⟩
 ·exact hC v c ⟨⟨s,hs,hy.1,hx.1⟩,⟨t,ht,hy.2,hx.2⟩⟩
 · rw[hsh] at hx hy
   simp at hx hy
   exact hxy (by rw[hx.1,hy.1])
lemma JG (H:SimpleGraph V) (P:V->Finset (Fin Δ))
  {𝒮 𝒦:Finset (Finset (V⊕Fin Δ))}
  (hS: ∀s∈𝒮,QH H P s) (hK: ∀t∈𝒦,QH H P t)
  (hSd:Qv 𝒮) (hKd:Qv 𝒦)
  (hE: ∀u v,¬(TE 𝒮 u v/\TE 𝒦 u v)) (hC: ∀v c,¬(TC 𝒮 v c/\TC 𝒦 v c)):
  Qv (𝒮∪𝒦):=by
 intro s hs t ht hst
 rcases mem_union.mp hs with hs | hs<;>rcases mem_union.mp ht with ht | ht
 ·exact hSd s hs t ht hst
 ·exact Jv H P hS hK hE hC hs ht
 ·rw[inter_comm];exact Jv H P hS hK hE hC ht hs
 ·exact hKd s hs t ht hst
theorem glue (H:SimpleGraph V) (P:V->Finset (Fin Δ)) (Qc:Bool) (side:V->Bool)
  (hbip:Qc=true-> ∀u v,H.Adj u v->side u≠side v) (hΔ:0<Δ)
  (hBalG:Q4 Qc side H.Adj (λ v c=>c∈P v))
  (De:V->V->Prop) (Dc:V->Fin Δ->Prop) (Re:V->V->Prop) (Rc:V->Fin Δ->Prop)
  (hDe: ∀u v,De u v->De v u/\H.Adj u v) (hDc: ∀v c,Dc v c->c∈P v)
  (hRe: ∀u v,Re u v->Re v u/\H.Adj u v/\ ¬De u v)
  (hRc: ∀v c,Rc v c->c∈P v/\ ¬Dc v c)
  (hBalR:Q4 Qc side Re Rc)
  (habs: ∀(Je:V->V->Prop) (Jc:V->Fin Δ->Prop),
   (∀u v,Je u v->Je v u/\De u v)->(∀v c,Jc v c->Dc v c)->Q4 Qc side Je Jc->
   Wo (λ u v=>Re u v\/Je u v) (λ v c=>Rc v c\/Jc v c))
  (𝒮 𝒦:Finset (Finset (V⊕Fin Δ)))
  (hS: ∀s∈𝒮,QH H P s) (hSd:Qv 𝒮) (hK: ∀t∈𝒦,QH H P t) (hKd:Qv 𝒦)
  (hSE: ∀u v,TE 𝒮 u v->H.Adj u v/\ ¬De u v/\ ¬Re u v)
  (hSC: ∀v c,TC 𝒮 v c->c∈P v/\ ¬Dc v c/\ ¬Rc v c)
  (hcovE: ∀u v,H.Adj u v-> ¬De u v-> ¬Re u v-> ¬TE 𝒮 u v->TE 𝒦 u v)
  (hcovC: ∀v c,c∈P v-> ¬Dc v c-> ¬Rc v c-> ¬TC 𝒮 v c->TC 𝒦 v c)
  (hKE: ∀u v,TE 𝒦 u v->(H.Adj u v/\ ¬De u v/\ ¬Re u v/\ ¬TE 𝒮 u v)\/De u v)
  (hKC: ∀v c,TC 𝒦 v c->(c∈P v/\ ¬Dc v c/\ ¬Rc v c/\ ¬TC 𝒮 v c)\/Dc v c):
  Wo H.Adj (λ v c=>c∈P v):=by
 classical
 have hE0: ∀u v,¬(TE 𝒮 u v/\TE 𝒦 u v):=by
  rintro u v ⟨h1,h2⟩;rcases hKE u v h2 with h | h
  ·exact h.2.2.2 h1
  ·exact(hSE u v h1).2.1 h
 have hC0: ∀v c,¬(TC 𝒮 v c/\TC 𝒦 v c):=by
  rintro v c ⟨h1,h2⟩;rcases hKC v c h2 with h | h
  ·exact h.2.2.2 h1
  ·exact(hSC v c h1).2.1 h
 have hUd:Qv (𝒮∪𝒦):=JG H P hS hK hSd hKd hE0 hC0
 have hUt: ∀t∈𝒮∪𝒦,QH H P t:=by
  intro t ht;rcases mem_union.mp ht with h | h
  ·exact hS t h
  ·exact hK t h
 have hDecT:=W9 H P hΔ hUt hUd
 have teU: ∀u v,TE (𝒮∪𝒦) u v↔TE 𝒮 u v\/TE 𝒦 u v:=by
  intro u v;constructor
  · rintro⟨hne,t,ht,h1,h2⟩
    rcases mem_union.mp ht with h | h
    ·exact Or.inl ⟨hne,t,h,h1,h2⟩
    ·exact Or.inr ⟨hne,t,h,h1,h2⟩
  · rintro(⟨hne,t,ht,h1,h2⟩ | ⟨hne,t,ht,h1,h2⟩)
    ·exact⟨hne,t,mem_union_left _ ht,h1,h2⟩
    ·exact⟨hne,t,mem_union_right _ ht,h1,h2⟩
 have tcU: ∀v c,TC (𝒮∪𝒦) v c↔TC 𝒮 v c\/TC 𝒦 v c:=by
  intro v c;constructor
  · rintro⟨t,ht,h1,h2⟩
    rcases mem_union.mp ht with h | h
    ·exact Or.inl ⟨t,h,h1,h2⟩
    ·exact Or.inr ⟨t,h,h1,h2⟩
  · rintro(⟨t,ht,h1,h2⟩ | ⟨t,ht,h1,h2⟩)
    ·exact⟨t,mem_union_left _ ht,h1,h2⟩
    ·exact⟨t,mem_union_right _ ht,h1,h2⟩
 let JDe:V->V->Prop:=λ u v=>De u v/\ ¬TE 𝒦 u v
 let JDc:V->Fin Δ->Prop:=λ v c=>Dc v c/\ ¬TC 𝒦 v c
 have sJD: ∀u v,JDe u v->JDe v u/\De u v:=by
  intro u v h;exact⟨⟨(hDe u v h.1).1,λ h'=>h.2 (Zw h')⟩,h.1⟩
 have hBalT:Q4 Qc side (TE (𝒮∪𝒦)) (TC (𝒮∪𝒦)):=by
  apply WH H hDecT _ hbip;intro u v h;refine⟨Zw h, ?_⟩;rcases (teU u v).mp h with h | h
  ·exact(hSE u v h).1
  · rcases hKE u v h with h | h
    ·exact h.1
    ·exact(hDe u v h).2
 have hBalJD:Q4 Qc side JDe JDc:=by
  have e1:H.Adj=λ u v=>Re u v\/(λ u v=>TE (𝒮∪𝒦) u v\/JDe u v) u v:=by
   funext u v;apply propext;constructor
   · intro h
     by_cases hr:Re u v
     ·exact Or.inl hr
     right
     by_cases hd:De u v
     · by_cases hk:TE 𝒦 u v
       ·left;exact(teU u v).mpr (Or.inr hk)
       ·right;exact⟨hd,hk⟩
     · by_cases hs:TE 𝒮 u v
       ·left;exact(teU u v).mpr (Or.inl hs)
       ·left;exact(teU u v).mpr (Or.inr (hcovE u v h hd hr hs))
   · rintro(h | h | h)
     ·exact(hRe u v h).2.1
     · rcases (teU u v).mp h with h | h
       ·exact(hSE u v h).1
       · rcases hKE u v h with h | h
         ·exact h.1
         ·exact(hDe u v h).2
     ·exact(hDe u v h.1).2
  have e2:(λ v c=>c∈P v)=λ v c=>Rc v c\/(λ v c=>TC (𝒮∪𝒦) v c\/JDc v c) v c:=by
   funext v c;apply propext;constructor
   · intro h
     by_cases hr:Rc v c
     ·exact Or.inl hr
     right
     by_cases hd:Dc v c
     · by_cases hk:TC 𝒦 v c
       ·left;exact(tcU v c).mpr (Or.inr hk)
       ·right;exact⟨hd,hk⟩
     · by_cases hs:TC 𝒮 v c
       ·left;exact(tcU v c).mpr (Or.inl hs)
       ·left;exact(tcU v c).mpr (Or.inr (hcovC v c h hd hr hs))
   · rintro(h | h | h)
     ·exact(hRc v c h).1
     · rcases (tcU v c).mp h with h | h
       ·exact(hSC v c h).1
       · rcases hKC v c h with h | h
         ·exact h.1
         ·exact hDc _ _ h
     ·exact hDc _ _ h.1
  rw[e1,e2] at hBalG
  have hTnR: ∀u v,TE (𝒮∪𝒦) u v-> ¬Re u v:=by
   intro u v h;rcases (teU u v).mp h with h | h
   ·exact(hSE u v h).2.2
   · rcases hKE u v h with h | h
     ·exact h.2.2.1
     ·exact λ hr=>(hRe u v hr).2.2 h
  have hTnRc: ∀v c,TC (𝒮∪𝒦) v c-> ¬Rc v c:=by
   intro v c h;rcases (tcU v c).mp h with h | h
   ·exact(hSC v c h).2.2
   · rcases hKC v c h with h | h
     ·exact h.2.2.1
     ·exact λ hr=>(hRc v c hr).2 h
  have hB1:=WL hBalG hBalR
   (λ u v hh=>by
    rcases hh.2 with h | h
    ·exact hTnR u v h hh.1
    ·exact(hRe u v hh.1).2.2 h.1)
   (λ v c hh=>by
    rcases hh.2 with h | h
    ·exact hTnRc v c h hh.1
    ·exact(hRc v c hh.1).2 h.1)
  exact WL hB1 hBalT
   (λ u v hh=>by
    rcases (teU u v).mp hh.1 with h | h
    ·exact(hSE u v h).2.1 hh.2.1
    ·exact hh.2.2 h)
   (λ v c hh=>by
    rcases (tcU v c).mp hh.1 with h | h
    ·exact(hSC v c h).2.1 hh.2.1
    ·exact hh.2.2 h)
 have hDecR:=habs JDe JDc sJD (λ v c h=>h.1) hBalJD
 have hfin:=Qck hDecR hDecT
  (λ u v h=>by
   rcases h with h | h
   ·exact Or.inl (hRe u v h).1
   ·exact Or.inr (sJD u v h).1)
  (λ u v h=>Zw h)
  (λ u v hh=>by
   rcases hh.1 with h | h
   · exact(by
      rcases (teU u v).mp hh.2 with h' | h'
      ·exact(hSE u v h').2.2 h
      · rcases hKE u v h' with h'' | h''
        ·exact h''.2.2.1 h
        ·exact(hRe u v h).2.2 h'':False)
   · rcases (teU u v).mp hh.2 with h' | h'
     ·exact(hSE u v h').2.1 h.1
     ·exact h.2 h')
  (λ v c hh=>by
   rcases hh.1 with h | h
   · rcases (tcU v c).mp hh.2 with h' | h'
     ·exact(hSC v c h').2.2 h
     · rcases hKC v c h' with h'' | h''
       ·exact h''.2.2.1 h
       ·exact(hRc v c h).2 h''
   · rcases (tcU v c).mp hh.2 with h' | h'
     ·exact(hSC v c h').2.1 h.1
     ·exact h.2 h')
 have e1:(λ u v=>(Re u v\/JDe u v)\/TE (𝒮∪𝒦) u v)=H.Adj:=by
  funext u v;apply propext;constructor
  · rintro((h | h) | h)
    ·exact(hRe u v h).2.1
    ·exact(hDe u v h.1).2
    · rcases (teU u v).mp h with h | h
      ·exact(hSE u v h).1
      · rcases hKE u v h with h | h
        ·exact h.1
        ·exact(hDe u v h).2
  · intro h
    by_cases hr:Re u v
    ·exact Or.inl (Or.inl hr)
    by_cases hd:De u v
    · by_cases hk:TE 𝒦 u v
      ·exact Or.inr ((teU u v).mpr (Or.inr hk))
      ·exact Or.inl (Or.inr ⟨hd,hk⟩)
    · by_cases hs:TE 𝒮 u v
      ·exact Or.inr ((teU u v).mpr (Or.inl hs))
      ·exact Or.inr ((teU u v).mpr (Or.inr (hcovE u v h hd hr hs)))
 have e2:(λ v c=>(Rc v c\/JDc v c)\/TC (𝒮∪𝒦) v c)=λ v c=>c∈P v:=by
  funext v c;apply propext;constructor
  · rintro((h | h) | h)
    ·exact(hRc v c h).1
    ·exact hDc _ _ h.1
    · rcases (tcU v c).mp h with h | h
      ·exact(hSC v c h).1
      · rcases hKC v c h with h | h
        ·exact h.1
        ·exact hDc _ _ h
  · intro h
    by_cases hr:Rc v c
    ·exact Or.inl (Or.inl hr)
    by_cases hd:Dc v c
    · by_cases hk:TC 𝒦 v c
      ·exact Or.inr ((tcU v c).mpr (Or.inr hk))
      ·exact Or.inl (Or.inr ⟨hd,hk⟩)
    · by_cases hs:TC 𝒮 v c
      ·exact Or.inr ((tcU v c).mpr (Or.inl hs))
      ·exact Or.inr ((tcU v c).mpr (Or.inr (hcovC v c h hd hr hs)))
 rw[e1,e2] at hfin
 exact hfin
end QeG
end Qj
open Finset
namespace Qj
end Qj
open Finset
namespace Qj
end Qj
open Finset
open OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1
namespace Qj
end Qj
open Finset
namespace Qj
end Qj
open Finset
namespace Qj
end Qj
open Finset
open OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1
namespace Qj
lemma QbQ {V:Type} (E0:V->V->Prop) (hs: ∀u v,E0 u v->E0 v u) (hirr: ∀u,¬E0 u u) (u v:V):
  (SimpleGraph.fromRel E0).Adj u v↔E0 u v:=by
 rw[SimpleGraph.fromRel_adj]
 constructor
 · rintro⟨_,h | h⟩
   ·exact h
   ·exact hs _ _ h
 · intro h
   exact⟨λ e=>hirr u (e▸h),Or.inl h⟩
lemma Qay {V:Type} [Fintype V] [DecidableEq V] {Δ:ℕ} {𝒮:Finset (Finset (V⊕Fin Δ))}
  {R:V->V->Prop} (hR: ∀u v,R u v->R v u)
  (h: ∀s∈𝒮,∃a b c,R a b/\s={Sum.inl a,Sum.inl b,Sum.inr c}) {u v:V}
  (hT:TE 𝒮 u v):R u v:=by
 obtain⟨hne,t,ht,hu,hv⟩:=hT
 obtain⟨a,b,c,hab,rfl⟩:=h t ht
 simp only[mem_insert,mem_singleton,Sum.inl.injEq,reduceCtorEq,or_false] at hu hv
 rcases hu with rfl | rfl<;>rcases hv with rfl | rfl
 ·exact absurd rfl hne
 ·exact hab
 ·exact hR _ _ hab
 ·exact absurd rfl hne
lemma J9 {V:Type} [Fintype V] [DecidableEq V] {Δ:ℕ} {𝒮:Finset (Finset (V⊕Fin Δ))}
  {C:V->Fin Δ->Prop}
  (h: ∀s∈𝒮,∃a b c,C a c/\C b c/\s={Sum.inl a,Sum.inl b,Sum.inr c}) {v:V} {c:Fin Δ}
  (hT:TC 𝒮 v c):C v c:=by
 obtain⟨t,ht,hv,hc⟩:=hT
 obtain⟨a,b,c',ha,hb,rfl⟩:=h t ht
 simp only[mem_insert,mem_singleton,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,or_false,false_or] at hv hc
 subst hc
 rcases hv with rfl | rfl
 ·exact ha
 ·exact hb
end Qj
open Finset
namespace Qj
end Qj
open Finset
namespace Qj
section Qdw
open Cut
variable {V : Type} [Fintype V]
open scoped Classical
lemma WN (H:SimpleGraph V) (X Y:Finset (V×Bool)):eC H X Y=eC H Y X:=by
 classical
 unfold eC;refine Finset.card_bij (λ pq _=>pq.swap) ?_ ?_ ?_
 · intro pq h
   rw[mem_filter,mem_product] at h⊢
   unfold Qn at h⊢
   exact⟨⟨h.1.2,h.1.1⟩,h.2.1.symm,λ e=>h.2.2 e.symm⟩
 ·intro a _ b _ h;simpa using h
 · intro pq h
   refine⟨pq.swap, ?_,by simp⟩
   rw[mem_filter,mem_product] at h⊢
   unfold Qn at h⊢
   exact⟨⟨h.1.2,h.1.1⟩,h.2.1.symm,λ e=>h.2.2 e.symm⟩
lemma QP (H:SimpleGraph V) (X Y:Finset (V×Bool)):
  eC H X Y= ∑p∈X,(Y.filter λ q=>Qn H p q).card:=by
 classical
 unfold eC
 rw[Finset.card_filter,Finset.sum_product]
 refine Finset.sum_congr rfl λ p _=> ?_
 rw[Finset.card_filter]
lemma QbD (H:SimpleGraph V) [DecidableRel H.Adj] (Qc:Bool) (side:V->Bool)
  (hbip:Qc=true-> ∀u v,H.Adj u v->side u≠side v) (p:V×Bool) (hp:p∈Ql Qc side):
  H.degree p.1<=((Ql Qc side).filter λ q=>Qn H p q).card:=by
 classical
 rw[T2.Zj]
 refine Finset.card_le_card_of_injOn (λ w=>(w, !p.2)) ?_ ?_
 · intro w hw
   simp only[coe_filter,mem_univ,true_and,Set.mem_ofPred_eq] at hw
   rw[mem_coe,mem_filter]
   unfold Ql at hp⊢
   rw[mem_filter] at hp⊢
   unfold Qn
   simp only[mem_univ,true_and] at hp⊢
   refine⟨λ hb=> ?_,hw,by cases p.2<;>simp⟩
   have:=hbip hb _ _ hw
   rw[hp hb]
   revert this;cases side w<;>cases side p.1<;>simp
 ·intro a _ b _ h;simpa using h
lemma WR (H:SimpleGraph V) [DecidableRel H.Adj] (Qc:Bool) (side:V->Bool)
  (hbip:Qc=true-> ∀u v,H.Adj u v->side u≠side v) (d:ℝ)
  (hd: ∀v,d<=H.degree v) (X:Finset (V×Bool)) (hX:X⊆Ql Qc side):
  (X.card:ℝ)*(d-X.card)<=eC H X (Ql Qc side\X):=by
 classical
 rw[QP]
 push_cast
 have key: ∀p∈X,d-X.card<=(((Ql Qc side\X).filter λ q=>Qn H p q).card:ℝ):=by
  intro p hp;have h1:=QbD H Qc side hbip p (hX hp)
  have h2:((Ql Qc side).filter λ q=>Qn H p q)⊆
    ((Ql Qc side\X).filter λ q=>Qn H p q)∪X:=by
   intro q hq
   simp only[mem_filter,mem_union,mem_sdiff] at hq⊢
   by_cases h:q∈X
   ·exact Or.inr h
   ·exact Or.inl ⟨⟨hq.1,h⟩,hq.2⟩
  have h3:=(card_le_card h2).trans (card_union_le _ _)
  have h4:(H.degree p.1:ℝ)<=(((Ql Qc side\X).filter λ q=>Qn H p q).card:ℝ)+X.card:=by
   exact_mod_cast h1.trans h3
  have:=hd p.1;linarith
 calc(X.card:ℝ)*(d-X.card)= ∑_p∈X,(d-X.card):=by rw[sum_const,nsmul_eq_mul]
  _<=_:=sum_le_sum key
end Qdw
end Qj
open Finset
namespace Qj
end Qj
open Finset
namespace Qj
section QcL
open Cut
lemma Qab {V:Type} [Fintype V] [DecidableEq V] {Δ:ℕ} (H:SimpleGraph V)
  [DecidableRel H.Adj] (P:V->Finset (Fin Δ)) (Qc:Bool) (side:V->Bool) (r:ℝ)
  (hdeg: ∀v,(P v).card=H.degree v)
  (hcol: ∀c,if Qc then{v | side v/\c∈P v}.ncard={v | side v=false/\c∈P v}.ncard/\
    ({v | side v/\c∉P v}.ncard:ℝ)<=r/\
    ({v | side v=false/\c∉P v}.ncard:ℝ)<=r
   else Even {v | c∈P v}.ncard/\({v | c∉P v}.ncard:ℝ)<=r):
  Q4 Qc side H.Adj (λ v c=>c∈P v)/\
  (∀c,(({v | (Qc->side v)/\c∉P v}.ncard:ℕ):ℝ)<=r/\
   (({v | (Qc->side v=false)/\c∉P v}.ncard:ℕ):ℝ)<=r):=by
 by_cases hb:Qc=true
 · subst hb
   refine⟨⟨λ v=> ?_,λ c=> ?_⟩,λ c=> ?_⟩
   · show {w | H.Adj v w}.ncard={c | c∈P v}.ncard
     rw[T2.Qf,<-T2.Zj,<-hdeg v,T2.WD]
   ·have:=(hcol c).1;simpa using this
   · have h2:=hcol c
     simp only[if_true] at h2
     refine⟨?_, ?_⟩
     ·simpa using h2.2.1
     ·simpa using h2.2.2
 · have hb':Qc=false:=by simpa using hb
   subst hb'
   refine⟨⟨λ v=> ?_,λ c=> ?_⟩,λ c=> ?_⟩
   · show {w | H.Adj v w}.ncard={c | c∈P v}.ncard
     rw[T2.Qf,<-T2.Zj,<-hdeg v,T2.WD]
   ·have:=(hcol c).1;simpa using this
   · have h2:=hcol c
     simp only[Bool.false_eq_true,if_false] at h2
     refine⟨?_, ?_⟩<;>simpa using h2.2
end QcL
end Qj
namespace OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1
end OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1
end Qa.Qb.Qe
end
section
namespace Qa.Qb
open MeasureTheory ProbabilityTheory Real Finset
namespace T10
variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
section Qer
open Classical
variable {V : Type} [Fintype V] [DecidableEq V]
variable {Δ : ℕ} (H : SimpleGraph V) (P : V -> Finset (Fin Δ))
def Wi:V⊕Fin Δ->V⊕Fin Δ->Prop
 | .inl u, .inl v=>H.Adj u v
 | .inl v, .inr c=>c∈P v
 | .inr c, .inl v=>c∈P v
 | .inr _, .inr _=>False
def Gp:SimpleGraph (V⊕Fin Δ) where
 Adj:=Wi H P
 symm:=⟨by
  rintro(u | c) (v | d) h<;>simp_all[Wi,SimpleGraph.adj_comm]⟩
 loopless:=⟨by rintro(u | c)<;>simp[Wi]⟩
def Qz (a b z:V⊕Fin Δ):Prop:=
 (Gp H P).Adj a b/\(Gp H P).Adj a z/\(Gp H P).Adj b z/\(a.isRight\/b.isRight\/z.isRight)
end Qer
section main
open Classical
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}
end main
end T10
end Qa.Qb
end
section
section T11file
open Finset Matrix
namespace Qd
section QeH
variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
 {Δ:ℕ} (side:V->Bool)
abbrev SA:Finset V:=univ.filter (λ v=>side v=true)
abbrev SB:Finset V:=univ.filter (λ v=>side v=false)
noncomputable def sA (ρ:V->Fin Δ->ℝ) (c:Fin Δ):ℝ:= ∑v∈SA side,ρ v c
noncomputable def sB (ρ:V->Fin Δ->ℝ) (c:Fin Δ):ℝ:= ∑v∈SB side,ρ v c
variable {side}
end QeH
lemma Q6 {V:Type} [Fintype V] {Δ:ℕ} (f:V->Fin Δ->ℝ) (R:ℝ) (hR:0<=R):
  ‖f‖ <=R↔ ∀v c, |f v c| <=R:=by
 rw[pi_norm_le_iff_of_nonneg hR]
 refine forall_congr' λ v=> ?_
 rw[pi_norm_le_iff_of_nonneg hR];simp only[Real.norm_eq_abs]
lemma Wq {V:Type} [Fintype V] {Δ:ℕ} (f:V->V->Fin Δ->ℝ) (R:ℝ) (hR:0<=R):
  ‖f‖ <=R↔ ∀a b c, |f a b c| <=R:=by
 rw[pi_norm_le_iff_of_nonneg hR]
 refine forall_congr' λ a=> ?_
 rw[Q6 _ R hR]
section Main
variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
 {Δ:ℕ} (P:V->Finset (Fin Δ)) (side:V->Bool)
noncomputable def nn (a b:V):ℝ:=((P a∩P b).card:ℝ)
variable {H P side}
variable {L : ℕ} {m β γ ε : ℝ}
def Inv (H:SimpleGraph V) [DecidableRel H.Adj] (P:V->Finset (Fin Δ))
  (w:V->V->Fin Δ->ℝ):Prop:=
 (∀a b c,w a b c=w b a c)/\
 (∀a b c,¬(H.Adj a b/\c∈P a/\c∈P b)->w a b c=0)/\
 (∀a b,H.Adj a b-> ∑c,w a b c=1)
noncomputable def res (P:V->Finset (Fin Δ)) (w:V->V->Fin Δ->ℝ) (v:V) (c:Fin Δ):ℝ:=
 if c∈P v then 1- ∑u,w u v c else 0
lemma Inv.supp_right {w:V->V->Fin Δ->ℝ} (hw:Inv H P w) {a b:V} {c:Fin Δ}
  (hc:c∉P b):w a b c=0:=
 hw.2.1 a b c (λ h=>hc h.2.2)
lemma Inv.supp_adj {w:V->V->Fin Δ->ℝ} (hw:Inv H P w) {a b:V} {c:Fin Δ}
  (hc: ¬H.Adj a b):w a b c=0:=
 hw.2.1 a b c (λ h=>hc h.1)
lemma Inv.res_eq {w:V->V->Fin Δ->ℝ} (hw:Inv H P w) (v:V) (c:Fin Δ):
  res P w v c=(if c∈P v then 1 else 0)- ∑u,w u v c:=by
 unfold res
 by_cases hc:c∈P v
 ·simp[hc]
 ·simp[hc,hw.supp_right hc]
section Step
variable (H P side)
variable {H P side}
lemma QaV (a b:V):nn P a b=nn P b a:=by unfold nn;rw[Finset.inter_comm]
end Step
section Init
variable (H P)
noncomputable def w0:V->V->Fin Δ->ℝ:=λ a b c=>
 if(H.Adj a b/\c∈P a/\c∈P b) then 1/nn P a b else 0
variable {H P}
end Init
lemma Z7 {X:Type} [TopologicalSpace X] (p:Prop) (S:Set X) (hS:IsClosed S):
  IsClosed {x | p->x∈S}:=by
 by_cases hp:p
 ·simpa[hp] using hS
 ·simp[hp]
lemma Qbr:IsClosed {w:V->V->Fin Δ->ℝ | Inv H P w}:=by
 have h1:IsClosed {w:V->V->Fin Δ->ℝ | ∀a b c,w a b c=w b a c}:=by
  have:{w:V->V->Fin Δ->ℝ | ∀a b c,w a b c=w b a c}
    = ⋂a,⋂b,⋂c,{w | w a b c=w b a c}:=by ext;simp
  rw[this]
  exact isClosed_iInter λ a=>isClosed_iInter λ b=>isClosed_iInter λ c=>
   isClosed_eq (by fun_prop) (by fun_prop)
 have h2:IsClosed {w:V->V->Fin Δ->ℝ |
   ∀a b c,¬(H.Adj a b/\c∈P a/\c∈P b)->w a b c=0}:=by
  have:{w:V->V->Fin Δ->ℝ | ∀a b c,¬(H.Adj a b/\c∈P a/\c∈P b)->w a b c=0}
    = ⋂a,⋂b,⋂c,{w | ¬(H.Adj a b/\c∈P a/\c∈P b)->w∈{w | w a b c=0}}:=by
   ext;simp
  rw[this]
  exact isClosed_iInter λ a=>isClosed_iInter λ b=>isClosed_iInter λ c=>
   Z7 _ _ (isClosed_eq (by fun_prop) (by fun_prop))
 have h3:IsClosed {w:V->V->Fin Δ->ℝ | ∀a b,H.Adj a b-> ∑c,w a b c=1}:=by
  have:{w:V->V->Fin Δ->ℝ | ∀a b,H.Adj a b-> ∑c,w a b c=1}
    = ⋂a,⋂b,{w | H.Adj a b->w∈{w | ∑c,w a b c=1}}:=by ext;simp
  rw[this]
  exact isClosed_iInter λ a=>isClosed_iInter λ b=>
   Z7 _ _ (isClosed_eq (by fun_prop) (by fun_prop))
 exact h1.inter (h2.inter h3)
lemma Jw:Continuous (res (V:=V) (Δ:=Δ) P):=by
 refine continuous_pi λ v=>continuous_pi λ c=> ?_;by_cases hc:c∈P v
 ·simp only[res,hc,if_true];fun_prop
 ·simp only[res,hc,if_false];fun_prop
end Main
section Cover
variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
def cover:SimpleGraph (V×Bool) where
 Adj p q:=H.Adj p.1 q.1/\p.2≠q.2
 symm:=⟨λ p q h=>⟨h.1.symm,λ e=>h.2 e.symm⟩⟩
 loopless:=⟨λ p h=>h.2 rfl⟩
instance:DecidableRel (cover H).Adj:=λ p q=>by unfold cover;infer_instance
lemma Z8 (Q:V->Prop) [DecidablePred Q] (s:Bool):
  (univ.filter (λ p:V×Bool=>p.2=s/\Q p.1)).card=(univ.filter Q).card:=by
 refine Finset.card_nbij' (λ p=>p.1) (λ v=>(v,s)) ?_ ?_ ?_ ?_
 ·intro p hp;simp at hp⊢;exact hp.2
 ·intro v hv;simp at hv⊢;exact hv
 · intro p hp;simp at hp
   ext<;>simp[hp.1]
 ·intro v hv;rfl
lemma Qdf (p:V×Bool):
  (univ.filter ((cover H).Adj p)).card=(univ.filter (H.Adj p.1)).card:=by
 refine Finset.card_nbij' (λ q=>q.1) (λ v=>(v, !p.2)) ?_ ?_ ?_ ?_
 · intro q hq
   have hq':H.Adj p.1 q.1/\p.2≠q.2:=(mem_filter.mp hq).2
   exact mem_filter.mpr ⟨mem_univ _,hq'.1⟩
 · intro v hv
   have hv':H.Adj p.1 v:=(mem_filter.mp hv).2
   refine mem_filter.mpr ⟨mem_univ _, ?_⟩
   show H.Adj p.1 v/\p.2≠ !p.2
   exact⟨hv',by cases p.2<;>simp⟩
 · intro q hq
   have hq':H.Adj p.1 q.1/\p.2≠q.2:=(mem_filter.mp hq).2
   ext
   ·rfl
   ·have:=hq'.2;cases h1:p.2<;>cases h2:q.2<;>simp_all
 ·intro v hv;rfl
end Cover
end Qd
end T11file
end
section
section T11Cutfile
open Finset
namespace Jq
section Flow
variable {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
 (side:W->Bool)
noncomputable def Qr (S:Finset W):ℝ:=
 ∑x∈S,∑y∈Sᶜ,if G.Adj x y then(1:ℝ) else 0
lemma J8 (S:Finset W):Qr G Sᶜ=Qr G S:=by
 unfold Qr;rw[compl_compl,Finset.sum_comm];refine sum_congr rfl λ x _=>sum_congr rfl λ y _=> ?_;simp only[G.adj_comm]
noncomputable def sg (v:W):ℝ:=if side v then 1 else-1
lemma Qd4 (v:W):sg side v*sg side v=1:=by unfold sg;split_ifs<;>norm_num
lemma Qaz (v:W): |sg side v| =1:=by unfold sg;split_ifs<;>norm_num
variable {G side}
lemma Qb4 (Qc: ∀u v,G.Adj u v->side u≠side v) {u v:W} (h:G.Adj u v):
  sg side v= -sg side u:=by
 have:=Qc u v h;unfold sg
 cases hu:side u<;>cases hv:side v<;>simp_all
lemma Qds (f:W->ℝ):
  ∑v,sg side v*f v= ∑v∈Qd.SA side,f v- ∑v∈Qd.SB side,f v:=by
 simp only[Qd.SA,Qd.SB,Finset.sum_filter,<-sum_sub_distrib]
 refine sum_congr rfl λ v _=> ?_
 unfold sg;cases side v<;>simp
variable (G)
def QdE (ρ:W->ℝ) (C:ℝ) (g:W->W->ℝ):Prop:=
 (∀a b,g a b=g b a)/\(∀a b,¬G.Adj a b->g a b=0)/\(∀a b, |g a b| <=C)/\
  ∀v,∑u,g u v=ρ v
def box (C:ℝ):Set (W->W->ℝ):=
 {g | (∀a b,g a b=g b a)/\(∀a b,¬G.Adj a b->g a b=0)/\ ∀a b, |g a b| <=C}
noncomputable def Jt (ρ:W->ℝ) (g:W->W->ℝ):ℝ:= ∑v,(ρ v- ∑u,g u v)^2
lemma JW (f:W->W->ℝ) (R:ℝ) (hR:0<=R): ‖f‖ <=R↔ ∀a b, |f a b| <=R:=by
 rw[pi_norm_le_iff_of_nonneg hR];refine forall_congr' λ a=> ?_;rw[pi_norm_le_iff_of_nonneg hR];simp only[Real.norm_eq_abs]
lemma QaQ (C:ℝ) (hC:0<=C):IsCompact (box G C):=by
 apply Metric.isCompact_of_isClosed_isBounded
 · have h1:IsClosed {g:W->W->ℝ | ∀a b,g a b=g b a}:=by
    have:{g:W->W->ℝ | ∀a b,g a b=g b a}= ⋂a,⋂b,{g | g a b=g b a}:=by
     ext;simp
    rw[this];exact isClosed_iInter λ a=>isClosed_iInter λ b=>isClosed_eq (by fun_prop) (by fun_prop)
   have h2:IsClosed {g:W->W->ℝ | ∀a b,¬G.Adj a b->g a b=0}:=by
    have:{g:W->W->ℝ | ∀a b,¬G.Adj a b->g a b=0}
      = ⋂a,⋂b,{g | ¬G.Adj a b->g∈{g:W->W->ℝ | g a b=0}}:=by ext;simp
    rw[this]
    exact isClosed_iInter λ a=>isClosed_iInter λ b=>
     Qd.Z7 _ _ (isClosed_eq (by fun_prop) (by fun_prop))
   have h3:IsClosed {g:W->W->ℝ | ∀a b, |g a b| <=C}:=by
    have:{g:W->W->ℝ | ∀a b, |g a b| <=C}= ⋂a,⋂b,{g | |g a b| <=C}:=by ext;simp
    rw[this];exact isClosed_iInter λ a=>isClosed_iInter λ b=>isClosed_le (by fun_prop) (by fun_prop)
   exact h1.inter (h2.inter h3)
 · refine(Metric.isBounded_closedBall (x:=(0:W->W->ℝ)) (r:=C)).subset λ g hg=> ?_
   rw[mem_closedBall_zero_iff];exact(JW g C hC).mpr hg.2.2
lemma QcD (ρ:W->ℝ):Continuous (Jt ρ):=by unfold Jt;fun_prop
variable {G}
lemma Jk (Qc: ∀u v,G.Adj u v->side u≠side v) (g:W->W->ℝ)
  (hs: ∀a b,g a b=g b a) (hz: ∀a b,¬G.Adj a b->g a b=0) (S:Finset W):
  ∑v∈S,∑u∈S,sg side v*g u v=0:=by
 have h1: ∀v u,sg side v*g u v= -(sg side u*g v u):=by
  intro v u;by_cases h:G.Adj u v
  ·rw[Qb4 Qc h,hs u v];ring
  ·rw[hz u v h,hz v u (λ h'=>h h'.symm)];ring
 have h2: ∑v∈S,∑u∈S,sg side v*g u v= - ∑v∈S,∑u∈S,sg side v*g u v:=by
  calc _= ∑v∈S,∑u∈S,-(sg side u*g v u):=
        sum_congr rfl λ v _=>sum_congr rfl λ u _=>h1 v u
   _= - ∑u∈S,∑v∈S,sg side u*g v u:=by
        rw[Finset.sum_comm];simp only[Finset.sum_neg_distrib]
 linarith
lemma QaS (g:W->W->ℝ) {v w:W} (hvw:v≠w) (d:ℝ) (x:W):
  ∑y,(g y x+(if(y=v/\x=w)\/(y=w/\x=v) then d else 0))
   = ∑y,g y x+((if x=w then d else 0)+(if x=v then d else 0)):=by
 rw[sum_add_distrib];congr 1
 by_cases hxw:x=w
 · subst hxw
   have:x≠v:=λ h=>hvw h.symm
   simp[this]
 · by_cases hxv:x=v
   ·subst hxv;simp[hxw]
   ·simp[hxw,hxv]
lemma saturate (Qc: ∀u v,G.Adj u v->side u≠side v) (ρ:W->ℝ) (C:ℝ)
  {g:W->W->ℝ} (hg:g∈box G C) (hmin: ∀g'∈box G C,Jt ρ g<=Jt ρ g')
  {v w:W} (hadj:G.Adj v w)
  (hlt:sg side w*(ρ w- ∑u,g u w)<sg side v*(ρ v- ∑u,g u v)):
  sg side v*g w v=C:=by
 obtain⟨hs,hz,hb⟩:=hg
 have hvw:v≠w:=hadj.ne
 have hsw:sg side w= -sg side v:=Qb4 Qc hadj
 have hsq:=Qd4 side v
 have habs:=Qaz side v
 have hle: |sg side v*g w v| <=C:=by rw[abs_mul,habs,one_mul];exact hb w v
 rw[abs_le] at hle
 by_contra hne
 have hlt':sg side v*g w v<C:=lt_of_le_of_ne hle.2 hne
 set U:W->ℝ:=λ x=>ρ x- ∑u,g u x with hU
 set D:=sg side v*U v-sg side w*U w with hD
 have hD0:0<D:=by simp only[hD,hU];linarith
 set δ:=min (C-sg side v*g w v) (D/2) with QD
 have Zh:0<δ:=lt_min (by linarith) (by linarith)
 have ZF:δ<=C-sg side v*g w v:=min_le_left _ _
 have hδ2:δ<=D/2:=min_le_right _ _
 set d:=sg side v*δ with hd
 set g':W->W->ℝ:=λ a b=>g a b+(if(a=v/\b=w)\/(a=w/\b=v) then d else 0)
  with hg'
 have hmem:g'∈box G C:=by
  refine⟨?_, ?_, ?_⟩
  · intro a b
    simp only[hg']
    rw[hs a b]
    congr 1
    by_cases h1:a=v/\b=w
    ·simp[h1]
    · by_cases h2:a=w/\b=v
      ·simp[h2]
      · have h3: ¬((b=v/\a=w)\/(b=w/\a=v)):=by tauto
        rw[if_neg (by tauto),if_neg h3]
  · intro a b hab
    have h3: ¬((a=v/\b=w)\/(a=w/\b=v)):=by
     rintro(⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
     ·exact hab hadj
     ·exact hab hadj.symm
    simp only[hg',if_neg h3,add_zero];exact hz a b hab
  · intro a b
    simp only[hg']
    split_ifs with h3
    · have hgab:g a b=g w v:=by
       rcases h3 with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
       ·exact hs _ _
       ·rfl
      rw[hgab]
      have: |g w v+d| = |sg side v*g w v+δ| :=by
       rw[<-one_mul (|g w v+d|),<-habs,<-abs_mul,hd];congr 1;rw[mul_add,<-mul_assoc,hsq,one_mul]
      rw[this,abs_le];constructor<;>linarith
    ·rw[add_zero];exact hb a b
 have hPhi:Jt ρ g'=Jt ρ g+2*δ^2-2*δ*D:=by
  unfold Jt
  have e1: ∀x,ρ x- ∑u,g' u x=U x-((if x=w then d else 0)+(if x=v then d else 0)):=by
   intro x;simp only[hg',hU];rw[QaS g hvw d x];ring
  simp_rw [e1]
  have e2: ∀x,(U x-((if x=w then d else 0)+(if x=v then d else 0)))^2
    =U x^2+((if x=w then d^2-2*d*U w else 0)
     +(if x=v then d^2-2*d*U v else 0)):=by
   intro x
   by_cases hxw:x=w
   ·subst hxw;simp[hvw.symm];ring
   · by_cases hxv:x=v
     ·subst hxv;simp[hxw];ring
     ·simp[hxw,hxv]
  simp_rw [e2];rw[sum_add_distrib,sum_add_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq'];simp only[mem_univ,if_true];have hd2:d^2=δ^2:=by rw[hd,mul_pow,sq (sg side v),hsq,one_mul]
  rw[hd2,hD,hsw,hd];simp only[hU];ring
 have:=hmin g' hmem
 rw[hPhi] at this
 nlinarith
theorem QaF (Qc: ∀u v,G.Adj u v->side u≠side v) (κ r:ℝ) (QG:0<κ)
  (hr:0<=r) (cut: ∀S:Finset W,κ*min (S.card:ℝ) (Sᶜ.card:ℝ)<=Qr G S)
  (ρ:W->ℝ) (hρ: ∀v, |ρ v| <=r) (hs: ∑v,sg side v*ρ v=0):
  ∃g,QdE G ρ (r/κ) g:=by
 set C:=r/κ with hC
 have hC0:0<=C:=by positivity
 have hne:(box G C).Nonempty:=⟨0,λ _ _=>rfl,λ _ _ _=>rfl,λ _ _=>by simp[hC0]⟩
 obtain⟨g,hg,hmin⟩:=(QaQ G C hC0).exists_isMinOn hne (QcD ρ).continuousOn
 have hmin': ∀g'∈box G C,Jt ρ g<=Jt ρ g':=λ g' h'=>hmin h'
 obtain⟨hgs,hgz,hgb⟩:=hg
 refine⟨g,hgs,hgz,hgb, ?_⟩
 set U:W->ℝ:=λ x=>ρ x- ∑u,g u x with hU
 set ut:W->ℝ:=λ x=>sg side x*U x with hut
 have htot: ∑x,ut x=0:=by
  simp only[hut,hU,mul_sub,sum_sub_distrib,hs,Finset.mul_sum];have:=Jk Qc g hgs hgz univ;linarith
 by_contra hall
 push Not at hall
 obtain⟨v0,hv0⟩:=hall
 have hut0:ut v0≠0:=by
  simp only[hut,hU];exact mul_ne_zero (by unfold sg;split_ifs<;>norm_num) (sub_ne_zero.mpr hv0.symm)
 obtain⟨x,-,hx⟩:=Finset.exists_max_image univ ut ⟨v0,mem_univ _⟩
 set M:=ut x with hM
 have hM0:0<M:=by
  by_contra hle;push Not at hle;have hall: ∀y∈(univ:Finset W),ut y<=0:=λ y _=>(hx y (mem_univ _)).trans hle;have:=(Finset.sum_eq_zero_iff_of_nonpos hall).mp htot v0 (mem_univ _);exact hut0 this
 set S:=univ.filter (λ y=>ut y=M) with hS
 have hxS:x∈S:=by simp[hS,hM]
 have hSc:(1:ℝ)<=S.card:=by exact_mod_cast Finset.card_pos.mpr ⟨x,hxS⟩
 have hsumS: ∑y∈S,ut y=S.card*M:=by
  rw[Finset.sum_congr rfl λ y hy=>(mem_filter.mp hy).2,sum_const,nsmul_eq_mul]
 have hsplit: ∑y∈S,ut y= ∑y∈S,sg side y*ρ y-C*Qr G S:=by
  have e1: ∑y∈S,ut y= ∑y∈S,sg side y*ρ y
    - ∑y∈S,∑u,sg side y*g u y:=by
   simp only[hut,hU,mul_sub,sum_sub_distrib,Finset.mul_sum]
  have e2: ∀y,∑u,sg side y*g u y
    = ∑u∈S,sg side y*g u y+ ∑u∈Sᶜ,sg side y*g u y:=λ y=>
   (sum_add_sum_compl S _).symm
  have e3: ∑y∈S,∑u∈Sᶜ,sg side y*g u y=C*Qr G S:=by
   unfold Qr;rw[Finset.mul_sum];refine sum_congr rfl λ y hy=> ?_;rw[Finset.mul_sum];refine sum_congr rfl λ u hu=> ?_;by_cases hadj:G.Adj y u
   · rw[if_pos hadj,mul_one]
     refine saturate Qc ρ C ⟨hgs,hgz,hgb⟩ hmin' hadj ?_
     have h1:ut y=M:=(mem_filter.mp hy).2
     have h2:ut u≠M:=λ h=>(mem_compl.mp hu) (by simp[hS,h])
     have h3:ut u<=M:=hx u (mem_univ _)
     have:ut u<ut y:=by rw[h1];exact lt_of_le_of_ne h3 h2
     simpa[hut,hU] using this
   ·rw[if_neg hadj,mul_zero,hgz u y (λ h=>hadj h.symm),mul_zero]
  rw[e1,sum_congr rfl λ y _=>e2 y,sum_add_distrib,Jk Qc g hgs hgz S,e3];ring
 have QO: ∑y∈S,sg side y*ρ y<=r*S.card:=by
  calc _<= ∑y∈S,r:=sum_le_sum λ y _=>by
         have:=hρ y
         calc sg side y*ρ y<= |sg side y*ρ y| :=le_abs_self _
          _= |ρ y| :=by rw[abs_mul,Qaz,one_mul]
          _<=r:=this
   _=r*S.card:=by rw[sum_const,nsmul_eq_mul,mul_comm]
 have hb2: ∑y∈S,sg side y*ρ y<=r*Sᶜ.card:=by
  have e: ∑y∈S,sg side y*ρ y= - ∑y∈Sᶜ,sg side y*ρ y:=by
   have:=sum_add_sum_compl S (λ y=>sg side y*ρ y);rw[hs] at this;linarith
  rw[e]
  calc _<= ∑y∈Sᶜ,r:=by
         rw[<-Finset.sum_neg_distrib];refine sum_le_sum λ y _=> ?_;have:=hρ y
         calc-(sg side y*ρ y)<= |sg side y*ρ y| :=neg_le_abs _
          _= |ρ y| :=by rw[abs_mul,Qaz,one_mul]
          _<=r:=this
   _=r*Sᶜ.card:=by rw[sum_const,nsmul_eq_mul,mul_comm]
 have hbmin: ∑y∈S,sg side y*ρ y<=r*min (S.card:ℝ) (Sᶜ.card:ℝ):=by
  rw[mul_min_of_nonneg _ _ hr];exact le_min QO hb2
 have hcut:r*min (S.card:ℝ) (Sᶜ.card:ℝ)<=C*Qr G S:=by
  have:=cut S
  calc r*min (S.card:ℝ) (Sᶜ.card:ℝ)=C*(κ*min (S.card:ℝ) (Sᶜ.card:ℝ)):=by
        rw[hC];field_simp
   _<=C*Qr G S:=mul_le_mul_of_nonneg_left this hC0
 have:(S.card:ℝ)*M<=0:=by linarith
 nlinarith
end Flow
section Main
variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
 {Δ:ℕ} (P:V->Finset (Fin Δ)) (side:V->Bool)
variable {H P side}
variable {κ m ε : ℝ}
lemma Qdt (a b:V):Qd.nn P a b<=Δ:=by
 have:(P a∩P b).card<=Δ:=by
  simpa using Finset.card_le_univ (P a∩P b)
 unfold Qd.nn;exact_mod_cast this
end Main
section QdL
open Qa.Qb.Cut
section Gen
variable {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
lemma QP (X Y:Finset (V×Bool)):
  (eC H X Y:ℝ)= ∑p∈X,∑q∈Y,if H.Adj p.1 q.1/\p.2≠q.2 then(1:ℝ) else 0:=by
 classical
 unfold eC
 rw[Finset.card_filter,Finset.sum_product]
 push_cast
 refine sum_congr rfl λ p _=>sum_congr rfl λ q _=> ?_
 unfold Qn
 split_ifs<;>simp_all
open Classical in
lemma Ja {Qc:Bool} {side:V->Bool} {κ:ℝ} (hc:Zs H Qc side κ)
  (X Y:Finset (V×Bool)) (hX:X⊆Ql Qc side)
  (hY: ∀p,p∈Y↔p∈Ql Qc side/\p∉X):
  κ*min (X.card:ℝ) (Y.card:ℝ)<=eC H X Y:=by
 have:=hc X hX
 have e:Ql Qc side\X=Y:=Finset.ext λ p=>by rw[mem_sdiff,hY]
 rw[e] at this;exact this
end Gen
variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
lemma QbI (side:V->Bool) (κ:ℝ) (hc:Zs H false side κ) (S:Finset (V×Bool)):
  κ*min (S.card:ℝ) (Sᶜ.card:ℝ)<=Qr (Qd.cover H) S:=by
 have:=Ja H hc S Sᶜ (λ p _=>by simp[Ql]) (λ p=>by simp[Ql])
 rw[QP] at this
 refine this.trans (le_of_eq ?_)
 unfold Qr
 refine sum_congr rfl λ p _=>sum_congr rfl λ q _=> ?_
 rfl
lemma Qdi (side:V->Bool) (hbip: ∀u v,H.Adj u v->side u≠side v) (κ:ℝ)
  (hc:Zs H true side κ) (S:Finset V):
  κ*min (S.card:ℝ) (Sᶜ.card:ℝ)<=Qr H S:=by
 let f:V ↪V×Bool:=⟨λ v=>(v,side v),λ a b h=>(Prod.ext_iff.mp h).1⟩
 have hf: ∀v,f v=(v,side v):=λ _=>rfl
 have hsub:S.map f⊆Ql true side:=by
  intro p hp;obtain⟨v,-,rfl⟩:=mem_map.mp hp;simp[Ql,hf]
 have hdiff: ∀p,p∈Sᶜ.map f↔(p∈Ql true side/\p∉S.map f):=by
  intro p;simp only[Ql,mem_filter,mem_univ,true_and,mem_map,mem_compl,hf,forall_const];constructor
  · rintro⟨v,hv,rfl⟩
    refine⟨rfl, ?_⟩
    rintro⟨u,hu,he⟩
    have:u=v:=(Prod.ext_iff.mp he).1
    exact hv (this▸hu)
  · rintro⟨h1,h2⟩
    refine⟨p.1,λ h=>h2 ⟨p.1,h,by rw[<-h1]⟩,by rw[<-h1]⟩
 have:=Ja H hc (S.map f) (Sᶜ.map f) hsub hdiff
 rw[QP,card_map,card_map,sum_map] at this
 refine this.trans (le_of_eq ?_)
 unfold Qr
 refine sum_congr rfl λ v _=> ?_
 rw[sum_map]
 refine sum_congr rfl λ u _=> ?_
 simp only[hf]
 by_cases hadj:H.Adj v u
 ·rw[if_pos ⟨hadj,hbip v u hadj⟩,if_pos hadj]
 ·rw[if_neg (λ h=>hadj h.1),if_neg hadj]
end QdL
end Jq
end T11Cutfile
end
section
section T11Asymfile
open Finset
namespace Qa.Qb.Cut
end Qa.Qb.Cut
namespace Qa5
open Jq
section Main
variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
 {Δ:ℕ} (P:V->Finset (Fin Δ)) (side:V->Bool)
def QL (u v:V):ℕ:=((P v).filter (λ c=>c∉P u)).card
variable {H P side}
variable {κ r : ℝ}
lemma QaR (u v:V):Qd.nn P u v+(QL P u v:ℝ)=(P v).card:=by
 have h1:=Finset.card_filter_add_card_filter_not (s:=P v) (λ c=>c∈P u)
 have e1:(P v).filter (λ c=>c∈P u)=P u∩P v:=by
  ext c;simp[and_comm]
 rw[e1] at h1;unfold Qd.nn QL;exact_mod_cast h1
end Main
end Qa5
end T11Asymfile
end
section
namespace Qa.Qb
open Finset
open scoped Classical
noncomputable section
namespace T8
section T4
abbrev DA {X:Type} (D:X->X->Prop):={p:X×X//D p.1 p.2}
structure QK (X:Type) (D:X->X->Prop) where
 nW:ℕ
 nR:ℕ
 nF:ℕ
 rs:Fin nR->X⊕Fin nW
 rt:Fin nR->X⊕Fin nW
 mem:Fin nF->Finset (DA D⊕Fin nR)
namespace QK
variable {X : Type} {D : X -> X -> Prop} (c : QK X D)
def src:DA D⊕Fin c.nR->X⊕Fin c.nW
 | .inl p=> .inl p.1.1
 | .inr r=>c.rs r
def tgt:DA D⊕Fin c.nR->X⊕Fin c.nW
 | .inl p=> .inl p.1.2
 | .inr r=>c.rt r
def verts (f:Fin c.nF):Finset (X⊕Fin c.nW):=
 (c.mem f).image c.src∪(c.mem f).image c.tgt
end QK
namespace JI
end JI
namespace JI
section Qt
variable {X W : Type} [Fintype X] [Fintype W] {D : X -> X -> Prop}
structure Wx (X W:Type) (D:X->X->Prop) where
 Tri:Type
 U:Type
 [fTri:Fintype Tri]
 [fU:Fintype U]
 us:U->X⊕W
 ut:U->X⊕W
 tri:Tri->Fin 3->(DA D⊕U)
instance Qc7 {X W:Type} {D:X->X->Prop} (T:Wx X W D):Fintype T.Tri:=T.fTri
instance Qdx {X W:Type} {D:X->X->Prop} (T:Wx X W D):Fintype T.U:=T.fU
namespace Wx
variable (T : Wx X W D)
end Wx
structure WM (X W:Type) (D:X->X->Prop) where
 A:Type
 Fm:Type
 [fA:Fintype A]
 [fFm:Fintype Fm]
 Qe4:A->X⊕W
 Qe2:A->X⊕W
 mem:Fm->Finset (DA D⊕A)
instance Qdn {X W:Type} {D:X->X->Prop} (C:WM X W D):Fintype C.A:=C.fA
instance QcZ {X W:Type} {D:X->X->Prop} (C:WM X W D):Fintype C.Fm:=C.fFm
namespace WM
variable (c : WM X W D)
end WM
end Qt
end JI
namespace JI
section Qeq
variable {X W : Type} [Fintype X] [Fintype W] {D : X -> X -> Prop} (T : Wx X W D)
namespace Wx
variable {T}
end Wx
end Qeq
end JI
namespace T4B
open JI
end T4B
namespace T4T
open JI
section Transfer
variable {X W : Type} [Fintype X] [Fintype W] {D : X -> X -> Prop} (c : WM X W D)
end Transfer
end T4T
namespace T4C
open JI T4B T4T
end T4C
end T4
end T8
end
end Qa.Qb
end
section
namespace Qa.Qb
open Finset
open scoped Classical
noncomputable section
namespace T8
section Qh
structure Qh (V:Type) where
 H:SimpleGraph V
 Δ:ℕ
 P:V->Finset (Fin Δ)
 Qc:Bool
 side:V->Bool
 QeQ:Qc=true-> ∀u v,H.Adj u v->side u≠side v
variable {V : Type} [Fintype V]
namespace Qh
variable (S : Qh V)
end Qh
abbrev FV (V:Type) (Δ:ℕ):=(V×Bool)⊕Fin Δ
namespace Qh
variable (S : Qh V)
def inA (v:V):Prop:=S.Qc=false\/S.side v=true
def inB (v:V):Prop:=S.Qc=false\/S.side v=false
def Arc:FV V S.Δ×FV V S.Δ->Prop
 | (.inl (u,false), .inl (v,true))=>S.H.Adj u v/\S.inA u/\S.inB v
 | (.inl (v,true), .inr c)=>c∈S.P v/\S.inB v
 | (.inr c, .inl (v,false))=>c∈S.P v/\S.inA v
 | _=>False
def lift (E:V->V->Prop) (C:V->Fin S.Δ->Prop):FV V S.Δ×FV V S.Δ->Prop
 | (.inl (u,false), .inl (v,true))=>S.Arc (.inl (u,false), .inl (v,true))/\E u v
 | (.inl (v,true), .inr c)=>S.Arc (.inl (v,true), .inr c)/\C v c
 | (.inr c, .inl (v,false))=>S.Arc (.inr c, .inl (v,false))/\C v c
 | _=>False
def QN (E:V->V->Prop) (C:V->Fin S.Δ->Prop) (x y:FV V S.Δ):Prop:=S.lift E C (x,y)
end Qh
section Choice
variable {V : Type} [Fintype V] (S : Qh V)
variable (E : V -> V -> Prop) (C : V -> Fin S.Δ -> Prop) (o : V -> V -> Bool) (cc : V -> Fin S.Δ -> Bool)
end Choice
namespace Qh
variable (S : Qh V)
end Qh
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
namespace Qh
variable (S : Qh V)
end Qh
namespace Qh
variable (S : Qh V)
end Qh
section Qen
variable {Δ : ℕ}
end Qen
section Qbi
variable (S : Qh V)
variable {S}
variable {b η : ℝ} {Fb : Finset (V ⊕ Fin S.Δ)} {Ub : Finset (FV V S.Δ × FV V S.Δ)}
 {Lf:FV V S.Δ×FV V S.Δ->Prop} {B cap:ℝ}
def QeF {Δ:ℕ} (s t:FV V Δ):ℕ:=3+(cls t+3-cls s) % 3
end Qbi
section MM6
variable {S : Qh V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : QK (FV V S.Δ) (S.QN E C')} {ι : Fin c.nW -> Fin S.Δ}
variable {m : ℕ} {β C : ℝ} {μ : ℕ}
end MM6
end T6
end Qh
end T8
end
end Qa.Qb
end
section
namespace Qa.Qb.T9
open Finset
section Kernel
variable {σ : Type} [Fintype σ]
open Classical in
noncomputable def Pr (K:σ->σ->ℝ):ℕ->σ->(σ->Prop)->ℝ
 | 0,x,B=>if B x then 1 else 0
 | n+1,x,B=> ∑y,K x y*Pr K n y B
structure IsKernel (K:σ->σ->ℝ):Prop where
 nonneg: ∀x y,0<=K x y
 QE: ∀x,∑y,K x y=1
def Wa (K:σ->σ->ℝ):ℕ->σ->σ->Prop
 | 0,x,y=>y=x
 | n+1,x,y=> ∃z,0<K x z/\Wa K n z y
variable {K : σ -> σ -> ℝ}
theorem Qch (hK:IsKernel K) (n:ℕ) (x:σ) (B:σ->Prop):0<=Pr K n x B:=by
 induction n generalizing x with
 | zero=>simp only[Pr];split_ifs<;>norm_num
 | succ n ih=>exact Finset.sum_nonneg λ y _=>mul_nonneg (hK.nonneg _ _) (ih y)
theorem J5 (hK:IsKernel K) {ι:Type} (J:Finset ι) (B:ι->σ->Prop) (n:ℕ) (x:σ):
  Pr K n x (λ y=> ∃j∈J,B j y)<= ∑j∈J,Pr K n x (B j):=by
 classical
 induction n generalizing x with
 | zero=>
  simp only[Pr];by_cases h: ∃j∈J,B j x
  · obtain⟨j,hj,hB⟩:=h
    rw[if_pos ⟨j,hj,hB⟩]
    have:(if B j x then(1:ℝ) else 0)<= ∑j∈J,(if B j x then(1:ℝ) else 0):=
     Finset.single_le_sum (f:=λ j=>if B j x then(1:ℝ) else 0)
      (λ j _=>by split_ifs<;>norm_num) hj
    simpa[hB] using this
  · rw[if_neg h]
    exact Finset.sum_nonneg λ j _=>by split_ifs<;>norm_num
 | succ n ih=>
  simp only[Pr]
  calc ∑y,K x y*Pr K n y (λ y=> ∃j∈J,B j y)
     <= ∑y,K x y* ∑j∈J,Pr K n y (B j):=
        Finset.sum_le_sum λ y _=>mul_le_mul_of_nonneg_left (ih y) (hK.nonneg _ _)
   _= ∑j∈J,∑y,K x y*Pr K n y (B j):=by
        simp_rw [Finset.mul_sum];exact Finset.sum_comm
theorem Wm (hK:IsKernel K) (B:σ->Prop) (n:ℕ) (x:σ)
  (h:Pr K n x B<1): ∃y,Wa K n x y/\ ¬B y:=by
 induction n generalizing x with
 | zero=>
  refine⟨x,rfl,λ hB=> ?_⟩;simp[Pr,hB] at h
 | succ n ih=>
  by_contra hcon;push Not at hcon
  have key: ∀z,0<K x z->1<=Pr K n z B:=by
   intro z hz;by_contra hlt;push Not at hlt;obtain⟨y,hy,hnB⟩:=ih z hlt;exact hnB (hcon y ⟨z,hz,hy⟩)
  have:1<=Pr K (n+1) x B:=by
   simp only[Pr]
   calc(1:ℝ)= ∑y,K x y:=(hK.QE x).symm
    _<= ∑y,K x y*Pr K n y B:=Finset.sum_le_sum λ z _=>by
     rcases (hK.nonneg x z).eq_or_lt with h0 | h0
     ·rw[<-h0];simp
     ·nlinarith[key z h0]
  linarith
end Kernel
section Qdc
variable {σ : Type} [Fintype σ]
open Classical in
noncomputable def Qq (K:σ->σ->ℝ) (G:σ->Prop) (x y:σ):ℝ:=
 if G x then K x y else if y=x then 1 else 0
theorem ZU {K:σ->σ->ℝ} (hK:IsKernel K) (G:σ->Prop):
  IsKernel (Qq K G):=by
 classical
 constructor
 · intro x y
   unfold Qq
   split_ifs<;>first | exact hK.nonneg x y | norm_num
 · intro x
   unfold Qq
   by_cases h:G x
   ·simp only[h,if_true];exact hK.QE x
   ·simp[h]
theorem QB {K:σ->σ->ℝ} {G:σ->Prop} {x:σ} (h:G x) (y:σ):
  Qq K G x y=K x y:=by
 unfold Qq;rw[if_pos h]
theorem QbV {K:σ->σ->ℝ} (hK:IsKernel K) (n:ℕ) (x:σ) (B:σ->Prop):
  Pr K n x B<=1:=by
 induction n generalizing x with
 | zero=>simp only[Pr];split_ifs<;>norm_num
 | succ n ih=>
  simp only[Pr]
  calc ∑y,K x y*Pr K n y B<= ∑y,K x y*1:=
        Finset.sum_le_sum λ y _=>mul_le_mul_of_nonneg_left (ih y) (hK.nonneg _ _)
   _=1:=by simp[hK.QE x]
theorem QaK {K:σ->σ->ℝ} (hK:IsKernel K) (Inv:σ->Prop)
  (hInv: ∀x y,Inv x->0<K x y->Inv y) (B B':σ->Prop)
  (hBB: ∀y,Inv y->B y->B' y) (n:ℕ) (x:σ) (hx:Inv x):
  Pr K n x B<=Pr K n x B':=by
 classical
 induction n generalizing x with
 | zero=>
  simp only[Pr];by_cases h:B x
  ·rw[if_pos h,if_pos (hBB x hx h)]
  ·rw[if_neg h];split_ifs<;>norm_num
 | succ n ih=>
  simp only[Pr];refine Finset.sum_le_sum λ y _=> ?_;rcases (hK.nonneg x y).eq_or_lt with h0 | h0
  ·rw[<-h0];simp
  ·exact mul_le_mul_of_nonneg_left (ih y (hInv x y hx h0)) h0.le
theorem JF {K:σ->σ->ℝ} (hK:IsKernel K) (Inv Qk:σ->Prop) (size:σ->ℕ)
  (N0:ℕ)
  (hInv: ∀x y,Inv x->0<K x y->Inv y)
  (hsize: ∀x y,Inv x->Qk x->size x<N0->0<K x y->size y=size x+1)
  (B:σ->Prop) (T0:ℕ) (hT:T0<=N0)
  (hB: ∀y,Inv y->B y-> ¬Qk y\/size y≠T0):
  ∀(n:ℕ) (x:σ),Inv x->size x+n=T0->
   Pr K n x B<= ∑j∈Finset.range (n+1),
    Pr (Qq K (λ y=>Inv y/\Qk y/\size y<N0)) j x
     (λ y=> ¬Qk y/\size y=size x+j):=by
 classical
 have hK':=ZU hK (λ y=>Inv y/\Qk y/\size y<N0)
 intro n
 induction n with
 | zero=>
  intro x hx hs;show _<= ∑j∈Finset.range 1,_;rw[Finset.sum_range_one];simp only[Pr,Nat.add_zero];by_cases hb:B x
  · rcases hB x hx hb with h | h
    ·rw[if_pos hb,if_pos (by simp[h])]
    ·exact absurd (by omega) h
  ·rw[if_neg hb];split_ifs<;>norm_num
 | succ n ih=>
  intro x hx hs;by_cases hG:Qk x
  · have hlt:size x<N0:=by omega
    have hGx:Inv x/\Qk x/\size x<N0:=⟨hx,hG,hlt⟩
    rw[Finset.sum_range_succ']
    have h0:Pr (Qq K (λ y=>Inv y/\Qk y/\size y<N0)) 0 x
      (λ y=> ¬Qk y/\size y=size x+0)=0:=by
     simp[Pr,hG]
    rw[h0,add_zero]
    simp only[Pr]
    calc ∑y,K x y*Pr K n y B
       <= ∑y,K x y* ∑j∈Finset.range (n+1),
           Pr (Qq K (λ y=>Inv y/\Qk y/\size y<N0)) j y
            (λ z=> ¬Qk z/\size z=size x+(j+1)):=by
          refine Finset.sum_le_sum λ y _=> ?_
          rcases (hK.nonneg x y).eq_or_lt with h0 | h0
          ·rw[<-h0];simp
          · refine mul_le_mul_of_nonneg_left ?_ h0.le
            have hy:=hsize x y hx hG hlt h0
            have:=ih y (hInv x y hx h0) (by omega)
            refine this.trans (le_of_eq ?_)
            refine Finset.sum_congr rfl λ j _=> ?_
            congr 1
            funext z
            rw[hy]
            apply propext
            constructor<;>rintro⟨h1,h2⟩<;>exact⟨h1,by omega⟩
     _= ∑j∈Finset.range (n+1),∑y,Qq K (λ y=>Inv y/\Qk y/\size y<N0) x y*
           Pr (Qq K (λ y=>Inv y/\Qk y/\size y<N0)) j y
            (λ z=> ¬Qk z/\size z=size x+(j+1)):=by
          simp_rw [Finset.mul_sum,QB (G:=λ y=>Inv y/\Qk y/\size y<N0) hGx]
          exact Finset.sum_comm
  · have h1:(1:ℝ)<= ∑j∈Finset.range (n+1+1),
      Pr (Qq K (λ y=>Inv y/\Qk y/\size y<N0)) j x
       (λ y=> ¬Qk y/\size y=size x+j):=by
     rw[Finset.sum_range_succ']
     have h0:Pr (Qq K (λ y=>Inv y/\Qk y/\size y<N0)) 0 x
       (λ y=> ¬Qk y/\size y=size x+0)=1:=by
      simp[Pr,hG]
     rw[h0]
     have:0<= ∑j∈Finset.range (n+1),
       Pr (Qq K (λ y=>Inv y/\Qk y/\size y<N0)) (j+1) x
        (λ y=> ¬Qk y/\size y=size x+(j+1)):=
      Finset.sum_nonneg λ j _=>Qch hK' _ _ _
     linarith
    exact(QbV hK _ _ _).trans h1
end Qdc
section Qb9
open Classical
variable {X : Type} [Fintype X] [DecidableEq X]
end Qb9
section Qee
open Classical
variable {X : Type} [Fintype X] [DecidableEq X]
variable {D : SimpleGraph X} [DecidableRel D.Adj] {𝒯 : Finset (Finset X)} {ω : Finset X -> ℝ}
def Wf (b:Bool):ℝ:=if b then 1 else-1
theorem Qb0 (b:Bool):Wf b=1\/Wf b= -1:=by
 unfold Wf;split_ifs<;>simp
end Qee
end Qa.Qb.T9
end
section
namespace Qa.Qb.T9Eq
open Finset Qa.Qb.T9
section Qc2
variable {σ : Type} [Fintype σ]
theorem Jj {K:σ->σ->ℝ} (G:σ->Prop)
  (h: ∀x,G x->(∀y,0<=K x y)/\ ∑y,K x y=1):IsKernel (Qq K G):=by
 classical
 constructor
 · intro x y
   unfold Qq
   split_ifs with hx<;>first | exact(h x hx).1 y | norm_num
 · intro x
   unfold Qq
   by_cases hx:G x
   ·simp only[hx,if_true];exact(h x hx).2
   ·simp[hx]
end Qc2
section EvK
variable {σ ε : Type} [Fintype σ] [DecidableEq σ] [Fintype ε]
def JN (p:σ->ε->ℝ) (nx:σ->ε->σ) (x y:σ):ℝ:=
 ∑e,if nx x e=y then p x e else 0
theorem WI (p:σ->ε->ℝ) (nx:σ->ε->σ) (x:σ) (g:σ->ℝ):
  ∑y,JN p nx x y*g y= ∑e,p x e*g (nx x e):=by
 unfold JN
 simp_rw [Finset.sum_mul]
 rw[Finset.sum_comm]
 refine Finset.sum_congr rfl λ e _=> ?_
 simp[ite_mul]
theorem W8 (p:σ->ε->ℝ) (nx:σ->ε->σ) (x y:σ) (hp: ∀e,0<=p x e):
  0<=JN p nx x y:=
 Finset.sum_nonneg λ e _=>by split_ifs<;>first | exact hp e | exact le_rfl
theorem Qa2 (p:σ->ε->ℝ) (nx:σ->ε->σ) (x y:σ)
  (h:0<JN p nx x y): ∃e,p x e≠0/\nx x e=y:=by
 by_contra hcon
 push Not at hcon
 have:JN p nx x y=0:=by
  unfold JN;refine Finset.sum_eq_zero λ e _=> ?_;by_cases he:nx x e=y
  · rw[if_pos he]
    by_contra h0
    exact hcon e h0 he
  ·rw[if_neg he]
 linarith
end EvK
section QeM
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
abbrev Ev (α:Type):=Option (Finset α⊕α)
def ks:Ev α->Finset α
 | none=>∅
 | some (Sum.inl f)=>f
 | some (Sum.inr e)=>{e}
def dk:Ev α->Finset α
 | some (Sum.inr e)=>{e}
 | _=>∅
def tk:Ev α->Finset (Finset α)
 | some (Sum.inl f)=>{f}
 | _=>∅
structure Qt (𝒯:Finset (Finset α)) (w:Finset α->ℝ) (N:ι->Finset α) (m:ℝ):Prop where
 ZN: ∀f∈𝒯,f.card=3
 lin: ∀f∈𝒯,∀f'∈𝒯,∀g h,g≠h->g∈f->h∈f->g∈f'->h∈f'->f=f'
 w0: ∀f∈𝒯,0<=w f
 w8: ∀f∈𝒯,w f<=8/m
 WZ: ∀e,∑f∈𝒯 with e∈f,w f=1
 J7: ∀v,∀f∈𝒯,(f∩N v).card<=2
 nvm: ∀v,((N v).card:ℝ)<=4*m
 Qbd:(Fintype.card α:ℝ)<=8*m^2
 Qeh:(Fintype.card ι:ℝ)<=4*m
 hm:1<=m
variable {𝒯 : Finset (Finset α)} {w : Finset α -> ℝ} {N : ι -> Finset α} {m : ℝ}
noncomputable def Aw (𝒯:Finset (Finset α)) (w:Finset α->ℝ) (L:Finset α) (e:α):ℝ:=
 ∑f∈𝒯 with(e∈f/\f.erase e⊆L),w f
noncomputable def Dk (𝒯:Finset (Finset α)) (w:Finset α->ℝ) (L:Finset α) (e:α)
  (S:Finset α):ℝ:=
 ∑f∈𝒯 with(e∈f/\f.erase e⊆L),w f*(if Disjoint (f.erase e) S then 0 else 1)
omit [Fintype α] [Fintype ι] in
theorem Qcf (hw: ∀f∈𝒯,0<=w f) (L:Finset α) (e:α):0<=Aw 𝒯 w L e:=
 Finset.sum_nonneg λ f hf=>hw f (Finset.mem_filter.mp hf).1
theorem Qde (hS:Qt 𝒯 w N m) (e:α):Aw 𝒯 w Finset.univ e=1:=by
 rw[<-hS.WZ e];unfold Aw;congr 1;ext f;simp
omit [Fintype α] in
theorem Qam (L S:Finset α) (e:α):
  Aw 𝒯 w (L\S) e=Aw 𝒯 w L e-Dk 𝒯 w L e S:=by
 unfold Aw Dk
 have:𝒯.filter (λ f=>e∈f/\f.erase e⊆L\S)
   =(𝒯.filter (λ f=>e∈f/\f.erase e⊆L)).filter
     (λ f=>Disjoint (f.erase e) S):=by
  ext f
  simp only[Finset.mem_filter,Finset.subset_sdiff]
  tauto
 rw[this,Finset.sum_filter,<-Finset.sum_sub_distrib]
 refine Finset.sum_congr rfl λ f _=> ?_
 split_ifs<;>ring
omit [Fintype α] [Fintype ι] in
theorem Qbw (hw: ∀f∈𝒯,0<=w f) (L S:Finset α) (e:α):0<=Dk 𝒯 w L e S:=
 Finset.sum_nonneg λ f hf=>
  mul_nonneg (hw f (Finset.mem_filter.mp hf).1) (by split_ifs<;>norm_num)
theorem QaH (hS:Qt 𝒯 w N m) {g h:α} (hgh:g≠h):
  ∑f∈𝒯 with(g∈f/\h∈f),w f<=8/m:=by
 have hm:=hS.hm
 by_cases hex: ∃f0∈𝒯,g∈f0/\h∈f0
 · obtain⟨f0,hf0,hg0,hh0⟩:=hex
   have:𝒯.filter (λ f=>g∈f/\h∈f)={f0}:=by
    ext f;simp only[Finset.mem_filter,Finset.mem_singleton];constructor
    ·rintro⟨hf,hg,hh⟩;exact hS.lin f hf f0 hf0 g h hgh hg hh hg0 hh0
    ·rintro rfl;exact⟨hf0,hg0,hh0⟩
   rw[this,Finset.sum_singleton];exact hS.w8 f0 hf0
 · have:𝒯.filter (λ f=>g∈f/\h∈f)=∅:=by
    rw[Finset.filter_eq_empty_iff];intro f hf hc;exact hex ⟨f,hf,hc⟩
   rw[this,Finset.sum_empty];positivity
noncomputable def QV (𝒯:Finset (Finset α)) (w:Finset α->ℝ) (q den:ℝ) (L:Finset α):
  Finset α⊕α->ℝ
 | Sum.inl f=>if f∈𝒯 then(if f⊆L then q*w f/den else 0) else 0
 | Sum.inr e=>if e∈L then q*(1-Aw 𝒯 w L e/den) else 0
noncomputable def pe (𝒯:Finset (Finset α)) (w:Finset α->ℝ) (q den:ℝ) (L:Finset α):
  Ev α->ℝ
 | none=>1- ∑b,QV 𝒯 w q den L b
 | some b=>QV 𝒯 w q den L b
theorem WO (q den:ℝ) (L:Finset α) (φ:Ev α->ℝ):
  ∑b,QV 𝒯 w q den L b*φ (some b)
   =q/den* ∑f∈𝒯 with f⊆L,w f*φ (some (Sum.inl f))
    + ∑e∈L,q*(1-Aw 𝒯 w L e/den)*φ (some (Sum.inr e)):=by
 rw[Fintype.sum_sum_type]
 congr 1
 · simp only[QV]
   simp_rw [ite_mul,zero_mul]
   rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
   rw[<-Finset.sum_filter,Finset.mul_sum]
   refine Finset.sum_congr rfl λ f _=>by ring
 · simp only[QV]
   simp_rw [ite_mul,zero_mul]
   rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
theorem Ww (q den:ℝ) (L:Finset α) (φ:Ev α->ℝ):
  ∑ev,pe 𝒯 w q den L ev*φ ev
   =(1- ∑b,QV 𝒯 w q den L b)*φ none+ ∑b,QV 𝒯 w q den L b*φ (some b):=by
 rw[Fintype.sum_option]
 rfl
theorem JP (q den:ℝ) (hden:den≠0) (L:Finset α) {g:α} (hg:g∈L):
  ∑b,QV 𝒯 w q den L b*(if g∈ks (some b) then 1 else 0)=q:=by
 have hrs:=WO (𝒯:=𝒯) (w:=w) q den L (λ ev=>if g∈ks ev then 1 else 0)
 beta_reduce at hrs
 rw[hrs]
 have h1: ∑f∈𝒯 with f⊆L,w f*(if g∈ks (some (Sum.inl f)) then(1:ℝ) else 0)
   =Aw 𝒯 w L g:=by
  unfold Aw
  simp_rw [mul_ite,mul_one,mul_zero]
  rw[<-Finset.sum_filter,Finset.filter_filter]
  congr 1
  ext f
  rw[Finset.mem_filter,Finset.mem_filter]
  show f∈𝒯/\f⊆L/\g∈f↔f∈𝒯/\g∈f/\f.erase g⊆L
  have hsub:f⊆L↔f.erase g⊆L:=by
   rw[<-Finset.subset_insert_iff,Finset.insert_eq_of_mem hg]
  rw[hsub]
  tauto
 have h2: ∑e∈L,q*(1-Aw 𝒯 w L e/den)
   *(if g∈ks (some (Sum.inr e)) then(1:ℝ) else 0)=q*(1-Aw 𝒯 w L g/den):=by
  simp only[ks,Finset.mem_singleton]
  rw[Finset.sum_eq_single g]
  ·simp
  ·intro b _ hb;simp[Ne.symm hb]
  ·intro h;exact absurd hg h
 rw[h1,h2]
 field_simp
 ring
theorem Qcr (hS:Qt 𝒯 w N m) (q den:ℝ) (hq:0<=q) (hden:0<den) (L:Finset α)
  {g h:α} (hgh:g≠h):
  ∑b,QV 𝒯 w q den L b*(if g∈ks (some b)/\h∈ks (some b) then 1 else 0)
    <=q/den*(8/m):=by
 have hrs:=WO (𝒯:=𝒯) (w:=w) q den L
  (λ ev=>if g∈ks ev/\h∈ks ev then 1 else 0)
 beta_reduce at hrs
 rw[hrs]
 have h2: ∑e∈L,q*(1-Aw 𝒯 w L e/den)
   *(if g∈ks (some (Sum.inr e))/\h∈ks (some (Sum.inr e)) then(1:ℝ) else 0)=0:=by
  refine Finset.sum_eq_zero λ e _=> ?_
  simp only[ks,Finset.mem_singleton]
  rw[if_neg (λ hc=>hgh (hc.1.trans hc.2.symm)),mul_zero]
 rw[h2,add_zero]
 refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hq hden.le)
 refine le_trans ?_ (QaH hS hgh)
 simp_rw [mul_ite,mul_one,mul_zero]
 rw[<-Finset.sum_filter,Finset.filter_filter]
 refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
 · intro f hf
   rw[Finset.mem_filter] at hf⊢
   exact⟨hf.1,hf.2.2⟩
 · intro f hf _
   exact hS.w0 f (Finset.mem_filter.mp hf).1
structure OneStep (𝒯:Finset (Finset α)) (L:Finset α) (q ε:ℝ) (p:Ev α->ℝ):Prop where
 nonneg: ∀ev,0<=p ev
 QE: ∑ev,p ev=1
 Jl: ∀g∈L,∑ev,p ev*(if g∈ks ev then 1 else 0)=q
 pair: ∀g h,g≠h-> ∑ev,p ev*(if g∈ks ev/\h∈ks ev then 1 else 0)<=ε
 supp: ∀ev,p ev≠0->ks ev⊆L/\(ks ev∈𝒯\/(ks ev).card<=1)
 tks: ∀ev,p ev≠0-> ∀f∈tk ev,f∈𝒯/\f⊆L
theorem Jd (hS:Qt 𝒯 w N m) (q den:ℝ) (hq:0<=q) (hden:0<den) (L:Finset α)
  (hA: ∀e∈L,Aw 𝒯 w L e<=den) (b:Finset α⊕α):0<=QV 𝒯 w q den L b:=by
 rcases b with f | e
 · simp only[QV]
   split_ifs with h1 h2
   ·exact div_nonneg (mul_nonneg hq (hS.w0 f h1)) hden.le
   ·exact le_rfl
   ·exact le_rfl
 · simp only[QV]
   split_ifs with h1
   · refine mul_nonneg hq ?_
     have:=(div_le_one hden).mpr (hA e h1)
     linarith
   ·exact le_rfl
theorem WY (hS:Qt 𝒯 w N m) (q den:ℝ) (L:Finset α) (b:Finset α⊕α)
  (hb:QV 𝒯 w q den L b≠0):
  ks (some b)⊆L/\(ks (some b)∈𝒯\/(ks (some b)).card<=1)/\(ks (some b)).Nonempty/\
   ∀f∈tk (some b),f∈𝒯/\f⊆L:=by
 rcases b with f | e
 · simp only[QV] at hb
   have h1:f∈𝒯:=by by_contra h;simp[h] at hb
   have h2:f⊆L:=by by_contra h;simp[h] at hb
   refine⟨h2,Or.inl h1, ?_, ?_⟩
   · show f.Nonempty
     rw[<-Finset.card_pos,hS.ZN f h1];norm_num
   · intro f' hf'
     simp only[tk,Finset.mem_singleton] at hf'
     subst hf';exact⟨h1,h2⟩
 · simp only[QV] at hb
   have h1:e∈L:=by by_contra h;simp[h] at hb
   refine⟨?_,Or.inr ?_, ?_, ?_⟩
   ·simpa[ks] using h1
   ·simp[ks]
   ·simp[ks]
   ·intro f' hf';simp[tk] at hf'
theorem QbZ (hS:Qt 𝒯 w N m) (q den:ℝ) (hq:0<=q) (hden:0<den) (L:Finset α)
  (hA: ∀e∈L,Aw 𝒯 w L e<=den):
  ∑b,QV 𝒯 w q den L b<=q*L.card:=by
 calc ∑b,QV 𝒯 w q den L b
    <= ∑b,∑g∈L,QV 𝒯 w q den L b*(if g∈ks (some b) then 1 else 0):=by
       refine Finset.sum_le_sum λ b _=> ?_;have h0:=Jd hS q den hq hden L hA b;by_cases hb:QV 𝒯 w q den L b=0
       ·rw[hb];simp
       · obtain⟨hsub,-,⟨g,hg⟩,-⟩:=WY hS q den L b hb
         have:=Finset.single_le_sum
          (f:=λ g=>QV 𝒯 w q den L b*(if g∈ks (some b) then(1:ℝ) else 0))
          (λ g _=>mul_nonneg h0 (by split_ifs<;>norm_num)) (hsub hg)
         simpa[hg] using this
  _= ∑g∈L,q:=by
       rw[Finset.sum_comm];exact Finset.sum_congr rfl λ g hg=>JP q den hden.ne' L hg
  _=q*L.card:=by rw[Finset.sum_const,nsmul_eq_mul];ring
theorem Jo (hS:Qt 𝒯 w N m) (q den:ℝ) (hq:0<=q) (hden:0<den) (L:Finset α)
  (hA: ∀e∈L,Aw 𝒯 w L e<=den) (hL:q*L.card<=1):
  OneStep 𝒯 L q (q/den*(8/m)) (pe 𝒯 w q den L):=by
 refine⟨?_, ?_, ?_, ?_, ?_, ?_⟩
 · rintro(_ | b)
   · have:=QbZ hS q den hq hden L hA
     show 0<=1- ∑b,QV 𝒯 w q den L b
     linarith
   ·exact Jd hS q den hq hden L hA b
 · have:=Ww (𝒯:=𝒯) (w:=w) q den L (λ _=>1)
   simp only[mul_one] at this
   rw[this];ring
 · intro g hg
   rw[Ww]
   simp only[ks,Finset.notMem_empty,if_false,mul_zero,zero_add]
   exact JP q den hden.ne' L hg
 · intro g h hgh
   rw[Ww]
   simp only[ks,Finset.notMem_empty,false_and,if_false,mul_zero,zero_add]
   exact Qcr hS q den hq hden L hgh
 · rintro(_ | b) hb
   ·simp[ks]
   · have:=WY hS q den L b hb
     exact⟨this.1,this.2.1⟩
 · rintro(_ | b) hb
   ·intro f hf;simp[tk] at hf
   ·exact(WY hS q den L b hb).2.2.2
theorem Qa4 (q den κ:ℝ) (hq:0<=q) (L:Finset α)
  (hA: ∀e∈L,0<=1-Aw 𝒯 w L e/den/\1-Aw 𝒯 w L e/den<=κ) (v:ι):
  ∑ev,pe 𝒯 w q den L ev*((dk ev∩N v).card:ℝ)<=q*κ*(N v∩L).card:=by
 have hrs:=WO (𝒯:=𝒯) (w:=w) q den L (λ ev=>((dk ev∩N v).card:ℝ))
 beta_reduce at hrs
 rw[Ww,hrs]
 simp only[dk,Finset.empty_inter,Finset.card_empty,Nat.cast_zero,mul_zero,
  Finset.sum_const_zero,zero_add]
 have:((N v∩L).card:ℝ)= ∑e∈L,if e∈N v then(1:ℝ) else 0:=by
  rw[Finset.inter_comm,<-Finset.filter_mem_eq_inter,Finset.card_filter];push_cast;rfl
 rw[this,Finset.mul_sum]
 refine Finset.sum_le_sum λ e he=> ?_
 obtain⟨h0,h1⟩:=hA e he
 by_cases hv:e∈N v
 · have:({e}∩N v).card=1:=by
    rw[Finset.singleton_inter_of_mem hv];simp
   rw[this,if_pos hv];push_cast;nlinarith
 · have:({e}∩N v).card=0:=by
    rw[Finset.singleton_inter_of_notMem hv];simp
   rw[this,if_neg hv];simp
end QeM
section Moments
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α -> ℝ} {N : ι -> Finset α} {m : ℝ}
variable {L : Finset α} {q ε : ℝ} {p : Ev α -> ℝ}
theorem WU {ε:Type} [Fintype ε] (p ξ β:ε->ℝ) (b:ℝ) (hp: ∀ev,0<=p ev)
  (h1: ∀ev, |ξ ev| <=β ev) (h2: ∀ev,p ev≠0->β ev<=b):
  ∑ev,p ev*ξ ev^2<=b* ∑ev,p ev*β ev:=by
 rw[Finset.mul_sum]
 refine Finset.sum_le_sum λ ev _=> ?_
 by_cases h0:p ev=0
 ·rw[h0];simp
 · have hβ:=h2 ev h0
   have hβ0:0<=β ev:=(abs_nonneg _).trans (h1 ev)
   have h4:ξ ev^2<=b*β ev:=by
    have h5:=h1 ev;have h3:ξ ev^2= |ξ ev| ^2:=(sq_abs _).symm;nlinarith[abs_nonneg (ξ ev)]
   calc p ev*ξ ev^2<=p ev*(b*β ev):=mul_le_mul_of_nonneg_left h4 (hp ev)
    _=b*(p ev*β ev):=by ring
theorem Jb (hS:Qt 𝒯 w N m) (hp:OneStep 𝒯 L q ε p)
  {f:Finset α} (hf:f∈𝒯) {e:α} (he:e∈f) (hL:f.erase e⊆L):
  2*q-ε<= ∑ev,p ev*(if Disjoint (f.erase e) (ks ev) then 0 else 1)/\
  ∑ev,p ev*(if Disjoint (f.erase e) (ks ev) then 0 else 1)<=2*q:=by
 have hc:(f.erase e).card=2:=by rw[Finset.card_erase_of_mem he,hS.ZN f hf]
 obtain⟨g,h,hgh,hE⟩:=Finset.card_eq_two.mp hc
 have hg:g∈L:=hL (by rw[hE];simp)
 have hh:h∈L:=hL (by rw[hE];simp)
 have key: ∀ev,p ev*(if Disjoint (f.erase e) (ks ev) then(0:ℝ) else 1)
   =p ev*(if g∈ks ev then 1 else 0)+p ev*(if h∈ks ev then 1 else 0)
    -p ev*(if g∈ks ev/\h∈ks ev then 1 else 0):=by
  intro ev
  rw[hE]
  by_cases h1:g∈ks ev<;>by_cases h2:h∈ks ev<;>simp[h1,h2]
 simp_rw [key]
 rw[Finset.sum_sub_distrib,Finset.sum_add_distrib,hp.Jl g hg,hp.Jl h hh]
 have h1:=hp.pair g h hgh
 have h0:0<= ∑ev,p ev*(if g∈ks ev/\h∈ks ev then(1:ℝ) else 0):=
  Finset.sum_nonneg λ ev _=>mul_nonneg (hp.nonneg ev) (by split_ifs<;>norm_num)
 constructor<;>linarith
theorem QbO (hS:Qt 𝒯 w N m) (hp:OneStep 𝒯 L q ε p) (e:α):
  (2*q-ε)*Aw 𝒯 w L e<= ∑ev,p ev*Dk 𝒯 w L e (ks ev)/\
  ∑ev,p ev*Dk 𝒯 w L e (ks ev)<=2*q*Aw 𝒯 w L e:=by
 have hswap: ∑ev,p ev*Dk 𝒯 w L e (ks ev)
   = ∑f∈𝒯 with(e∈f/\f.erase e⊆L),
     w f* ∑ev,p ev*(if Disjoint (f.erase e) (ks ev) then 0 else 1):=by
  unfold Dk
  simp_rw [Finset.mul_sum]
  rw[Finset.sum_comm]
  refine Finset.sum_congr rfl λ f _=>Finset.sum_congr rfl λ ev _=>by ring
 rw[hswap]
 unfold Aw
 rw[Finset.mul_sum,Finset.mul_sum]
 constructor
 · refine Finset.sum_le_sum λ f hf=> ?_
   obtain⟨hf1,hf2,hf3⟩:=Finset.mem_filter.mp hf
   have h1:=(Jb hS hp hf1 hf2 hf3).1
   have hw:=hS.w0 f hf1
   nlinarith
 · refine Finset.sum_le_sum λ f hf=> ?_
   obtain⟨hf1,hf2,hf3⟩:=Finset.mem_filter.mp hf
   have h1:=(Jb hS hp hf1 hf2 hf3).2
   have hw:=hS.w0 f hf1
   nlinarith
theorem Qeg (hp:OneStep 𝒯 L q ε p) (v:ι):
  ∑ev,p ev*(((N v∩L)∩ks ev).card:ℝ)=q*(N v∩L).card:=by
 have: ∀ev,(((N v∩L)∩ks ev).card:ℝ)
   = ∑g∈N v∩L,if g∈ks ev then(1:ℝ) else 0:=by
  intro ev
  rw[<-Finset.filter_mem_eq_inter,Finset.card_filter];push_cast;rfl
 simp_rw [this,Finset.mul_sum]
 rw[Finset.sum_comm]
 rw[Finset.sum_congr rfl (λ g hg=>hp.Jl g (Finset.mem_inter.mp hg).2)]
 rw[Finset.sum_const,nsmul_eq_mul];ring
theorem Qed (hS:Qt 𝒯 w N m) (hp:OneStep 𝒯 L q ε p) (v:ι) (ev:Ev α)
  (h:p ev≠0):((N v∩L)∩ks ev).card<=2:=by
 obtain⟨-,h1 | h1⟩:=hp.supp ev h
 · refine le_trans (Finset.card_le_card ?_) (hS.J7 v _ h1)
   intro g hg
   simp only[Finset.mem_inter] at hg⊢
   tauto
 ·exact(Finset.card_le_card Finset.inter_subset_right).trans (h1.trans (by norm_num))
omit [Fintype ι] in
theorem Z2 (hp:OneStep 𝒯 L q ε p) (κ c:ℝ) (F:Ev α->ℝ):
  ∑ev,p ev*(κ+c*F ev)=κ+c* ∑ev,p ev*F ev:=by
 simp_rw [mul_add]
 rw[Finset.sum_add_distrib,<-Finset.sum_mul,hp.QE,one_mul,Finset.mul_sum]
 congr 1
 exact Finset.sum_congr rfl λ ev _=>by ring
theorem Qdo (hS:Qt 𝒯 w N m) (hp:OneStep 𝒯 L q ε p) (v:ι) (s:ℝ)
  (hq:q=1/(16*m^2)) (hs0:0<s) (hs1:s<=1)
  (Jy:((N v∩L).card:ℝ)<=5*m*s)
  (ξ:Ev α->ℝ)
  (hξ: ∀ev,ξ ev=((N v∩(L\ks ev)).card:ℝ)/(m*((1-q)*s))
    -((N v∩L).card:ℝ)/(m*s)):
  ∑ev,p ev*ξ ev<=0/\ ∑ev,p ev*ξ ev^2<=120*q/(m*s)/\
  ∀ev,p ev≠0-> |ξ ev| <=6/(m*s):=by
 have hm:=hS.hm
 have hm0:0< m:=by linarith
 have hq0:0<q:=by rw[hq];positivity
 have hqm:q*m<=1/16:=by
  rw[hq,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith
 have hq16:q<=1/16:=by nlinarith
 have h1q:0<1-q:=by linarith
 set ℓ:ℝ:=((N v∩L).card:ℝ) with hℓdef
 have hℓ0:0<=ℓ:=Nat.cast_nonneg _
 set K:Ev α->ℝ:=λ ev=>(((N v∩L)∩ks ev).card:ℝ) with hK
 have hK0: ∀ev,0<=K ev:=λ ev=>Nat.cast_nonneg _
 have hcard: ∀ev,((N v∩(L\ks ev)).card:ℝ)=ℓ-K ev:=by
  intro ev
  have h1:N v∩(L\ks ev)=(N v∩L)\ks ev:=by
   ext x;simp only[Finset.mem_inter,Finset.mem_sdiff];tauto
  have h2:=Finset.card_sdiff_add_card_inter (N v∩L) (ks ev);rw[h1]
  have:(((N v∩L)\ks ev).card:ℝ)+(((N v∩L)∩ks ev).card:ℝ)
    =((N v∩L).card:ℝ):=by exact_mod_cast h2
  linarith
 set c2:=1/(m*s*(1-q)) with hc2
 have hc20:0<c2:=by rw[hc2];positivity
 have hc2s:c2<=2/(m*s):=by
  rw[hc2,div_le_div_iff₀ (by positivity) (by positivity)]
  have:0< m*s:=by positivity
  nlinarith
 have hξ': ∀ev,ξ ev=c2*(q*ℓ-K ev):=by
  intro ev;rw[hξ ev,hcard,hc2];field_simp;ring
 have hqℓ0:0<=q*ℓ:=mul_nonneg hq0.le hℓ0
 have hqℓ:q*ℓ<=5*q*(m*s):=by nlinarith
 have hqℓ1:q*ℓ<=1:=by
  have:5*q*(m*s)<=5*(q*m):=by nlinarith
  linarith
 set β:Ev α->ℝ:=λ ev=>c2*(q*ℓ+K ev) with hβ
 have habs: ∀ev, |ξ ev| <=β ev:=by
  intro ev;rw[hξ' ev,hβ,abs_mul,abs_of_pos hc20];refine mul_le_mul_of_nonneg_left ?_ hc20.le;rw[abs_le];have:=hK0 ev;constructor<;>linarith
 have hsup: ∀ev,p ev≠0->β ev<=6/(m*s):=by
  intro ev hev
  have hK2:K ev<=2:=by
   have:=Qed hS hp v ev hev;show (((N v∩L)∩ks ev).card:ℝ)<=2;exact_mod_cast this
  calc β ev<=(2/(m*s))*3:=
        mul_le_mul hc2s (by linarith) (by have:=hK0 ev;linarith) (by positivity)
   _=6/(m*s):=by ring
 have hEK: ∑ev,p ev*K ev=q*ℓ:=Qeg hp v
 refine⟨?_, ?_,λ ev hev=>(habs ev).trans (hsup ev hev)⟩
 · have e1: ∑ev,p ev*ξ ev=c2*(q*ℓ+(-1)* ∑ev,p ev*K ev):=by
    have: ∀ev,p ev*ξ ev=c2*(p ev*(q*ℓ+(-1)*K ev)):=by
     intro ev;rw[hξ' ev];ring
    simp_rw [this];rw[<-Finset.mul_sum,Z2 hp]
   rw[e1,hEK];have:q*ℓ+(-1)*(q*ℓ)=0:=by ring
   rw[this,mul_zero]
 · refine(WU p ξ β _ hp.nonneg habs hsup).trans ?_
   have hEβ: ∑ev,p ev*β ev<=20*q:=by
    have e1: ∑ev,p ev*β ev=c2*(q*ℓ+1* ∑ev,p ev*K ev):=by
     have: ∀ev,p ev*β ev=c2*(p ev*(q*ℓ+1*K ev)):=by
      intro ev;rw[hβ];ring
     simp_rw [this];rw[<-Finset.mul_sum,Z2 hp]
    rw[e1,hEK]
    calc c2*(q*ℓ+1*(q*ℓ))<=(2/(m*s))*(10*q*(m*s)):=
          mul_le_mul hc2s (by linarith) (by linarith) (by positivity)
     _=20*q:=by field_simp;ring
   have QM:(0:ℝ)<=6/(m*s):=by positivity
   calc 6/(m*s)* ∑ev,p ev*β ev
      <=6/(m*s)*(20*q):=mul_le_mul_of_nonneg_left hEβ QM
    _=120*q/(m*s):=by ring
theorem QdM (hS:Qt 𝒯 w N m) (hp:OneStep 𝒯 L q ε p) (v:ι) (W:Finset α) (i a:ℝ)
  (hq:q=1/(16*m^2)) (Qy:0<a) (ha1:a<=1)
  (hdisc: ∑ev,p ev*((dk ev∩N v).card:ℝ)<=10*q*a*m)
  (ξ:Ev α->ℝ)
  (hξ: ∀ev,ξ ev=(((N v∩(W∪dk ev)).card:ℝ)/m-10*q*a*(i+1))
    -(((N v∩W).card:ℝ)/m-10*q*a*i)):
  ∑ev,p ev*ξ ev<=0/\ ∑ev,p ev*ξ ev^2<=40*q/m/\
  ∀ev,p ev≠0-> |ξ ev| <=2/m:=by
 have hm:=hS.hm
 have hm0:0< m:=by linarith
 have hq0:0<q:=by rw[hq];positivity
 have hqm:q*m<=1/16:=by
  rw[hq,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith
 set Kd:Ev α->ℝ:=λ ev=>((dk ev∩N v).card:ℝ) with hKd
 have hKd0: ∀ev,0<=Kd ev:=λ ev=>Nat.cast_nonneg _
 have hKd1: ∀ev,Kd ev<=1:=by
  intro ev;have h1:(dk ev∩N v).card<=(dk ev).card:=Finset.card_le_card Finset.inter_subset_left
  have h2:(dk ev).card<=1:=by
   rcases ev with _ | (f | e)<;>simp[dk]
  show ((dk ev∩N v).card:ℝ)<=1;exact_mod_cast h1.trans h2
 have hlow: ∀ev,((N v∩W).card:ℝ)<=((N v∩(W∪dk ev)).card:ℝ):=by
  intro ev
  have:(N v∩W).card<=(N v∩(W∪dk ev)).card:=Finset.card_le_card (by
   intro x hx;simp only[Finset.mem_inter,Finset.mem_union] at hx⊢;tauto)
  exact_mod_cast this
 have Zo: ∀ev,((N v∩(W∪dk ev)).card:ℝ)<=((N v∩W).card:ℝ)+Kd ev:=by
  intro ev
  have h1:(N v∩(W∪dk ev)).card<=((N v∩W)∪(dk ev∩N v)).card:=
   Finset.card_le_card (by
    intro x hx;simp only[Finset.mem_inter,Finset.mem_union] at hx⊢;tauto)
  have h2:=Finset.card_union_le (N v∩W) (dk ev∩N v);show ((N v∩(W∪dk ev)).card:ℝ)<=((N v∩W).card:ℝ)+((dk ev∩N v).card:ℝ);exact_mod_cast h1.trans h2
 have h10:10*q*a<=10*q:=by nlinarith
 have h10m:10*q<=1/m:=by
  rw[le_div_iff₀ hm0];nlinarith
 have h10':0<=10*q*a:=by positivity
 set β:Ev α->ℝ:=λ ev=>10*q*a+(1/m)*Kd ev with hβ
 have hξ1: ∀ev,ξ ev<= -(10*q*a)+(1/m)*Kd ev:=by
  intro ev;rw[hξ ev];have:=Zo ev
  have h3:((N v∩(W∪dk ev)).card:ℝ)/m<=(((N v∩W).card:ℝ)+Kd ev)/m:=by
   rw[div_le_div_iff_of_pos_right hm0];exact this
  have h4:(((N v∩W).card:ℝ)+Kd ev)/m=((N v∩W).card:ℝ)/m+1/m*Kd ev:=by
   ring
  linarith
 have hξ2: ∀ev,-(10*q*a)<=ξ ev:=by
  intro ev;rw[hξ ev]
  have h3:((N v∩W).card:ℝ)/m<=((N v∩(W∪dk ev)).card:ℝ)/m:=by
   rw[div_le_div_iff_of_pos_right hm0];exact hlow ev
  linarith
 have hKm: ∀ev,0<=(1/m)*Kd ev:=λ ev=>mul_nonneg (by positivity) (hKd0 ev)
 have habs: ∀ev, |ξ ev| <=β ev:=by
  intro ev;rw[abs_le,hβ];have:=hξ1 ev;have:=hξ2 ev;have:=hKm ev;constructor<;>linarith
 have hsup: ∀ev,p ev≠0->β ev<=2/m:=by
  intro ev _
  have h1:(1/m)*Kd ev<=1/m:=by
   have:=mul_le_mul_of_nonneg_left (hKd1 ev) (by positivity:(0:ℝ)<=1/m)
   linarith
  have h2:(2:ℝ)/m=1/m+1/m:=by ring
  rw[hβ];linarith
 have hd':(1/m)* ∑ev,p ev*Kd ev<=10*q*a:=by
  rw[one_div,inv_mul_le_iff₀ hm0];linarith
 refine⟨?_, ?_,λ ev hev=>(habs ev).trans (hsup ev hev)⟩
 · calc ∑ev,p ev*ξ ev<= ∑ev,p ev*(-(10*q*a)+(1/m)*Kd ev):=
         Finset.sum_le_sum λ ev _=>mul_le_mul_of_nonneg_left (hξ1 ev) (hp.nonneg ev)
    _= -(10*q*a)+(1/m)* ∑ev,p ev*Kd ev:=Z2 hp _ _ _
    _<=0:=by linarith
 · refine(WU p ξ β _ hp.nonneg habs hsup).trans ?_
   have hEβ: ∑ev,p ev*β ev<=20*q:=by
    rw[hβ,Z2 hp];linarith
   have QM:(0:ℝ)<=2/m:=by positivity
   calc 2/m* ∑ev,p ev*β ev<=2/m*(20*q):=mul_le_mul_of_nonneg_left hEβ QM
    _=40*q/m:=by ring
end Moments
section Core
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α -> ℝ} {N : ι -> Finset α} {m q a : ℝ} {T : ℕ}
abbrev St (α:Type) (T:ℕ):=Finset α×Finset α×Finset (Finset α)×Fin (T+1)
def ck (x:St α T):ℕ:=x.2.2.2.val
def nx (T:ℕ) (x:St α T) (ev:Ev α):St α T:=
 (x.1\ks ev,x.2.1∪dk ev,x.2.2.1∪tk ev,⟨min (x.2.2.2.val+1) T,by omega⟩)
def x0 (α:Type) [Fintype α] (T:ℕ):St α T:=(Finset.univ,∅,∅,0)
noncomputable def sq (q:ℝ) (i:ℕ):ℝ:=(1-q)^i
theorem Zx (q:ℝ) (i:ℕ):sq q (i+1)=(1-q)*sq q i:=by
 unfold sq;ring
omit [Fintype α] in
theorem Q2 {x:St α T} (hT:ck x<T) (ev:Ev α):ck (nx T x ev)=ck x+1:=by
 show min (x.2.2.2.val+1) T=x.2.2.2.val+1;exact min_eq_left hT
structure ZC (m q a:ℝ) (T:ℕ):Prop where
 hq:q=1/(16*m^2)
 Qy:0<a
 haT:a<=sq q T
 QeE:144<=m*a*sq q T
theorem Z6 (hm:1<=m) (hP:ZC m q a T):0<q/\q<=1/16/\q*(8*m^2)=1/2:=by
 have hq:=hP.hq;have hm0:0< m:=by linarith
 refine⟨by rw[hq];positivity, ?_,by rw[hq];field_simp;norm_num⟩
 rw[hq,div_le_div_iff₀ (by positivity) (by norm_num)]
 nlinarith
theorem Zd (hm:1<=m) (hP:ZC m q a T) {i:ℕ} (hi:i<=T):
  0<sq q i/\sq q i<=1/\a<=sq q i/\144<=m*a*sq q i/\144<=m*sq q i^2/\
   a<=1/\sq q T<=sq q i:=by
 obtain⟨hq0,hq16,-⟩:=Z6 hm hP
 have h1q:0<1-q:=by linarith
 have h1q':1-q<=1:=by linarith
 have hs0:0<sq q i:=pow_pos h1q i
 have hs1:sq q i<=1:=pow_le_one₀ h1q.le h1q'
 have hsT:sq q T<=sq q i:=pow_le_pow_of_le_one h1q.le h1q' hi
 have ha:=hP.haT
 have Qy:=hP.Qy
 have hmas:=hP.QeE
 have hm0:0< m:=by linarith
 have h1:m*a*sq q T<=m*a*sq q i:=
  mul_le_mul_of_nonneg_left hsT (by positivity)
 have h2:m*a*sq q i<=m*sq q i^2:=by
  have:a*sq q i<=sq q i*sq q i:=mul_le_mul_of_nonneg_right (by linarith) hs0.le
  nlinarith
 exact⟨hs0,hs1,by linarith,by linarith,by linarith,by linarith,hsT⟩
def GoodS (𝒯:Finset (Finset α)) (w:Finset α->ℝ) (N:ι->Finset α) (m q a:ℝ) (T:ℕ)
  (x:St α T):Prop:=
 (∀e, |Aw 𝒯 w x.1 e-sq q (ck x)^2| <=a*sq q (ck x))/\
 (∀v,((N v∩x.1).card:ℝ)<=5*m*sq q (ck x))/\
 (∀v,((N v∩x.2.1).card:ℝ)<=m*(10*q*a*(ck x:ℝ)+a/2))
noncomputable def pS (𝒯:Finset (Finset α)) (w:Finset α->ℝ) (q a:ℝ) (T:ℕ)
  (x:St α T):Ev α->ℝ:=
 pe 𝒯 w q (sq q (ck x)^2+a*sq q (ck x)) x.1
noncomputable def KK (𝒯:Finset (Finset α)) (w:Finset α->ℝ) (N:ι->Finset α)
  (m q a:ℝ) (T:ℕ):St α T->St α T->ℝ:=
 Qq (JN (pS 𝒯 w q a T) (nx T)) (λ x=>GoodS 𝒯 w N m q a T x/\ck x<T)
theorem Zp (hS:Qt 𝒯 w N m) (hP:ZC m q a T) (x:St α T)
  (hG:GoodS 𝒯 w N m q a T x) (hT:ck x<T):
  OneStep 𝒯 x.1 q (q/(sq q (ck x)^2+a*sq q (ck x))*(8/m)) (pS 𝒯 w q a T x)/\
  q/(sq q (ck x)^2+a*sq q (ck x))*(8/m)*sq q (ck x)^2<=8*q/m/\
  (∀e,Aw 𝒯 w x.1 e<=2*sq q (ck x)^2)/\
  ∀v,∑ev,pS 𝒯 w q a T x ev*((dk ev∩N v).card:ℝ)<=10*q*a*m:=by
 have hm:=hS.hm
 have hm0:0< m:=by linarith
 obtain⟨hq0,hq16,hq8⟩:=Z6 hm hP
 obtain⟨hs0,hs1,has,hmas,hms,ha1,-⟩:=Zd hm hP hT.le
 obtain⟨hGE,hGY,hGW⟩:=hG
 have Qy:=hP.Qy
 set s:=sq q (ck x) with hs
 set den:=s^2+a*s with hden
 have hden0:0<den:=by positivity
 have hsden:s^2<=den:=by rw[hden];nlinarith
 have hA: ∀e,Aw 𝒯 w x.1 e<=den:=λ e=>by
  have:=(abs_le.mp (hGE e)).2;rw[hden];linarith
 have hAl: ∀e,s^2-a*s<=Aw 𝒯 w x.1 e:=λ e=>by
  have:=(abs_le.mp (hGE e)).1;linarith
 have hL:q*x.1.card<=1:=by
  have h1:(x.1.card:ℝ)<=Fintype.card α:=by exact_mod_cast Finset.card_le_univ x.1
  have h2:=hS.Qbd;nlinarith
 refine⟨Jo hS q den hq0.le hden0 x.1 (λ e _=>hA e) hL, ?_, ?_, ?_⟩
 · have e1:q/den*(8/m)*s^2=(8*q/m)*(s^2/den):=by ring
   rw[e1]
   exact mul_le_of_le_one_right (by positivity) ((div_le_one hden0).mpr hsden)
 · intro e
   have:=hA e
   have:a*s<=s*s:=mul_le_mul_of_nonneg_right has hs0.le
   rw[hden] at*
   nlinarith
 · intro v
   have QG: ∀e∈x.1,0<=1-Aw 𝒯 w x.1 e/den/\1-Aw 𝒯 w x.1 e/den<=2*a/s:=by
    intro e _;have h1:=(div_le_one hden0).mpr (hA e);refine⟨by linarith, ?_⟩
    have h2:1-Aw 𝒯 w x.1 e/den=(den-Aw 𝒯 w x.1 e)/den:=by field_simp
    rw[h2,div_le_div_iff₀ hden0 hs0];have h3:=hAl e;have h4:den-Aw 𝒯 w x.1 e<=2*a*s:=by rw[hden];linarith
    have h5:(den-Aw 𝒯 w x.1 e)*s<=2*a*s*s:=
     mul_le_mul_of_nonneg_right h4 hs0.le
    have h6:2*a*s*s<=2*a*den:=by
     have:0<=2*a:=by positivity
     nlinarith
    linarith
   refine(Qa4 (𝒯:=𝒯) (w:=w) (N:=N) q den (2*a/s) hq0.le x.1 QG v).trans ?_
   have h1:=hGY v
   have h2:q*(2*a/s)*((N v∩x.1).card:ℝ)<=q*(2*a/s)*(5*m*s):=
    mul_le_mul_of_nonneg_left h1 (by positivity)
   have h3:q*(2*a/s)*(5*m*s)=10*q*a*m:=by field_simp;ring
   linarith
theorem ZT (hS:Qt 𝒯 w N m) (hP:ZC m q a T):
  IsKernel (KK 𝒯 w N m q a T):=by
 refine Jj _ λ x hx=> ?_
 have hos:=(Zp hS hP x hx.1 hx.2).1
 refine⟨λ y=>W8 _ _ x y hos.nonneg, ?_⟩
 have:=WI (pS 𝒯 w q a T) (nx T) x (λ _=>1)
 simp only[mul_one] at this
 rw[this];exact hos.QE
theorem Qag {x:St α T} (hG:GoodS 𝒯 w N m q a T x) (hT:ck x<T) (F:St α T->ℝ):
  ∑y,KK 𝒯 w N m q a T x y*F y= ∑ev,pS 𝒯 w q a T x ev*F (nx T x ev):=by
 unfold KK
 simp only[QB (G:=λ x=>GoodS 𝒯 w N m q a T x/\ck x<T) ⟨hG,hT⟩]
 exact WI _ _ x F
theorem Jf {x:St α T} (hG:GoodS 𝒯 w N m q a T x) (hT:ck x<T) (y:St α T)
  (h:0<KK 𝒯 w N m q a T x y): ∃ev,pS 𝒯 w q a T x ev≠0/\nx T x ev=y:=by
 unfold KK at h
 rw[QB (G:=λ x=>GoodS 𝒯 w N m q a T x/\ck x<T) ⟨hG,hT⟩] at h
 exact Qa2 _ _ x y h
theorem Wv {x:St α T} (hx: ¬(GoodS 𝒯 w N m q a T x/\ck x<T)) (y:St α T)
  (h:0<KK 𝒯 w N m q a T x y):y=x:=by
 classical
 unfold KK Qq at h
 rw[if_neg hx] at h
 by_contra hyx
 rw[if_neg hyx] at h
 exact lt_irrefl _ h
noncomputable def ZY (N:ι->Finset α) (m q:ℝ) (T:ℕ) (v:ι) (x:St α T):ℝ:=
 ((N v∩x.1).card:ℝ)/(m*sq q (ck x))
noncomputable def ZW (N:ι->Finset α) (m q a:ℝ) (T:ℕ) (v:ι) (x:St α T):ℝ:=
 ((N v∩x.2.1).card:ℝ)/m-10*q*a*(ck x:ℝ)
theorem Qel (hS:Qt 𝒯 w N m) (hP:ZC m q a T) (x:St α T)
  (hG:GoodS 𝒯 w N m q a T x) (hT:ck x<T) (v:ι):
  ∑ev,pS 𝒯 w q a T x ev*(ZY N m q T v (nx T x ev)-ZY N m q T v x)<=0/\
  ∑ev,pS 𝒯 w q a T x ev*(ZY N m q T v (nx T x ev)-ZY N m q T v x)^2
    <=120*q/(m*sq q (ck x))/\
  ∀ev,pS 𝒯 w q a T x ev≠0->
   |ZY N m q T v (nx T x ev)-ZY N m q T v x| <=6/(m*sq q (ck x)):=by
 obtain⟨hos,-,-,-⟩:=Zp hS hP x hG hT
 obtain⟨hs0,hs1,-,-,-,-,-⟩:=Zd hS.hm hP hT.le
 exact Qdo hS hos v (sq q (ck x)) hP.hq hs0 hs1 (hG.2.1 v) _
  (λ ev=>by simp only[ZY,Q2 hT,Zx];rfl)
end Core
section W2
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α -> ℝ} {N : ι -> Finset α} {m q a : ℝ} {T : ℕ}
abbrev Kind (α ι:Type):=(α×Bool)⊕ι⊕ι
def Qaj (𝒯:Finset (Finset α)) (x:St α T):Prop:=
 x.2.2.1⊆𝒯/\(∀f∈x.2.2.1,∀f'∈x.2.2.1,f≠f'->Disjoint f f')/\
  (∀f∈x.2.2.1,Disjoint f x.1)/\ ∀e,e∈x.1\/e∈x.2.1\/ ∃f∈x.2.2.1,e∈f
omit [Fintype α] in
theorem Qc5 (x:St α T) (ev:Ev α) (h:Qaj 𝒯 x)
  (htk: ∀f∈tk ev,f∈𝒯/\f⊆x.1):Qaj 𝒯 (nx T x ev):=by
 obtain⟨h1,h2,h3,h4⟩:=h
 rcases ev with _ | (f | e)
 · refine⟨?_, ?_, ?_, ?_⟩
   · show x.2.2.1∪∅⊆𝒯
     simpa using h1
   · show ∀g∈x.2.2.1∪∅,∀g'∈x.2.2.1∪∅,g≠g'->Disjoint g g'
     simpa using h2
   · show ∀g∈x.2.2.1∪∅,Disjoint g (x.1\∅)
     simpa using h3
   · show ∀e',e'∈x.1\∅\/e'∈x.2.1∪∅\/ ∃g∈x.2.2.1∪∅,e'∈g
     simpa using h4
 · have hf:=htk f (by simp[tk])
   refine⟨?_, ?_, ?_, ?_⟩
   · show x.2.2.1∪{f}⊆𝒯
     exact Finset.union_subset h1 (Finset.singleton_subset_iff.mpr hf.1)
   · show ∀g∈x.2.2.1∪{f},∀g'∈x.2.2.1∪{f},g≠g'->Disjoint g g'
     intro g hg g' hg' hne
     simp only[Finset.mem_union,Finset.mem_singleton] at hg hg'
     rcases hg with hg | rfl<;>rcases hg' with hg' | rfl
     ·exact h2 g hg g' hg' hne
     ·exact(h3 g hg).mono_right hf.2
     ·exact((h3 g' hg').mono_right hf.2).symm
     ·exact absurd rfl hne
   · show ∀g∈x.2.2.1∪{f},Disjoint g (x.1\f)
     intro g hg
     simp only[Finset.mem_union,Finset.mem_singleton] at hg
     rcases hg with hg | rfl
     ·exact(h3 g hg).mono_right Finset.sdiff_subset
     ·exact Finset.disjoint_sdiff
   · show ∀e,e∈x.1\f\/e∈x.2.1∪∅\/ ∃g∈x.2.2.1∪{f},e∈g
     intro e
     by_cases hef:e∈f
     ·exact Or.inr (Or.inr ⟨f,by simp,hef⟩)
     · rcases h4 e with h | h | ⟨g,hg,hge⟩
       ·exact Or.inl (Finset.mem_sdiff.mpr ⟨h,hef⟩)
       ·exact Or.inr (Or.inl (by simp[h]))
       ·exact Or.inr (Or.inr ⟨g,by simp[hg],hge⟩)
 · refine⟨?_, ?_, ?_, ?_⟩
   · show x.2.2.1∪∅⊆𝒯
     simpa using h1
   · show ∀g∈x.2.2.1∪∅,∀g'∈x.2.2.1∪∅,g≠g'->Disjoint g g'
     simpa using h2
   · show ∀g∈x.2.2.1∪∅,Disjoint g (x.1\{e})
     intro g hg
     rw[Finset.union_empty] at hg
     exact(h3 g hg).mono_right Finset.sdiff_subset
   · show ∀e',e'∈x.1\{e}\/e'∈x.2.1∪{e}\/ ∃g∈x.2.2.1∪∅,e'∈g
     intro e'
     by_cases he:e'=e
     ·exact Or.inr (Or.inl (by simp[he]))
     · rcases h4 e' with h | h | ⟨g,hg,hge⟩
       ·exact Or.inl (by simp[h,he])
       ·exact Or.inr (Or.inl (by simp[h]))
       ·exact Or.inr (Or.inr ⟨g,by simp[hg],hge⟩)
theorem J4: ∀(n:ℕ) (x y:St α T),¬(GoodS 𝒯 w N m q a T x/\ck x<T)->
  Wa (KK 𝒯 w N m q a T) n x y->y=x:=by
 intro n
 induction n with
 | zero=>intro x y _ h;exact h
 | succ n ih=>
  intro x y hx h;obtain⟨z,hz,hr⟩:=h;have:=Wv hx z hz;subst this;exact ih z y hx hr
theorem QbS (hS:Qt 𝒯 w N m) (hP:ZC m q a T): ∀(n:ℕ) (x y:St α T),
  Qaj 𝒯 x->Wa (KK 𝒯 w N m q a T) n x y->Qaj 𝒯 y:=by
 intro n
 induction n with
 | zero=>intro x y hx h;rw[show y=x from h];exact hx
 | succ n ih=>
  intro x y hx h;obtain⟨z,hz,hr⟩:=h;by_cases hG:GoodS 𝒯 w N m q a T x/\ck x<T
  · obtain⟨ev,hev,rfl⟩:=Jf hG.1 hG.2 z hz
    exact ih _ y (Qc5 x ev hx ((Zp hS hP x hG.1 hG.2).1.tks ev hev)) hr
  · have:=Wv hG z hz
    subst this
    exact ih z y hx hr
theorem QcO: ∀(n:ℕ) (x y:St α T),Wa (KK 𝒯 w N m q a T) n x y->
  GoodS 𝒯 w N m q a T y->ck x+n<=T->ck y=ck x+n:=by
 intro n
 induction n with
 | zero=>intro x y h _ _;rw[show y=x from h];rfl
 | succ n ih=>
  intro x y h hy hn;obtain⟨z,hz,hr⟩:=h;by_cases hG:GoodS 𝒯 w N m q a T x/\ck x<T
  · obtain⟨ev,hev,rfl⟩:=Jf hG.1 hG.2 z hz
    have h1:=Q2 hG.2 ev
    have h2:=ih _ y hr hy (by omega)
    omega
  · exfalso
    have:=J4 (n+1) x y hG ⟨z,hz,hr⟩
    subst this
    exact hG ⟨hy,by omega⟩
end W2
section QcF
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α -> ℝ} {N : ι -> Finset α}
theorem Qcs (q c:ℝ) (hq0:0<q) (hq1:q<=1/16) (hc0:0<c) (hc1:c<1):
  ∃T:ℕ,sq q (T+1)<=c/\c/2<=sq q (T+1)/\c<sq q T:=by
 classical
 have hex: ∃n,sq q n<=c:=by
  obtain⟨n,hn⟩:=exists_pow_lt_of_lt_one hc0 (by linarith:1-q<1)
  exact⟨n,hn.le⟩
 have h0:Nat.find hex≠0:=by
  intro h;have:=Nat.find_spec hex;rw[h] at this;simp[sq] at this;linarith
 obtain⟨T,hT⟩:=Nat.exists_eq_succ_of_ne_zero h0
 have h1:sq q (T+1)<=c:=by
  have:=Nat.find_spec hex;rwa[hT] at this
 have h2:c<sq q T:=by
  have:=Nat.find_min hex (m:=T) (by omega)
  exact not_le.mp this
 refine⟨T,h1, ?_,h2⟩
 rw[Zx]
 nlinarith
end QcF
section Graph
variable {X : Type} [Fintype X] [DecidableEq X] (D : SimpleGraph X) [DecidableRel D.Adj]
def Qm (t:Finset X):Finset D.edgeSet:=Finset.univ.filter (λ e=>e.1∈t.sym2)
def Nx (x:X):Finset D.edgeSet:=Finset.univ.filter (λ e=>x∈e.1)
noncomputable def W1 (𝒯:Finset (Finset X)) (ω:Finset X->ℝ) (F:Finset D.edgeSet):ℝ:=
 ∑t∈𝒯 with Qm D t=F,ω t
noncomputable def ZE (v:X) (e:D.edgeSet):X:=
 if h:v∈e.1 then Sym2.Mem.other h else v
variable {D}
theorem Qx {v:X} {e:D.edgeSet} (h:v∈e.1):s(v,ZE D v e)=e.1:=by
 unfold ZE;rw[dif_pos h];exact Sym2.other_spec h
theorem Qp {t:Finset X} {x y:X} (h:s(x,y)∈D.edgeSet):
  (⟨s(x,y),h⟩:D.edgeSet)∈Qm D t↔x∈t/\y∈t:=by
 simp[Qm]
theorem Wk {v x y:X} (h:s(x,y)∈D.edgeSet):
  (⟨s(x,y),h⟩:D.edgeSet)∈Nx D v↔v=x\/v=y:=by
 simp[Nx]
omit [Fintype X] in
theorem WE {t t':Finset X} (h3:t.card=3) (h3':t'.card=3) {p r c:X}
  (hpr:p≠r) (hc1:c≠p) (hc2:c≠r) (hp:p∈t) (hr:r∈t) (hc:c∈t)
  (hp':p∈t') (hr':r∈t') (hc':c∈t'):t=t':=by
 have hcard:({p,r,c}:Finset X).card=3:=
  Finset.card_eq_three.mpr ⟨p,r,c,hpr,hc1.symm,hc2.symm,rfl⟩
 have e1:({p,r,c}:Finset X)=t:=Finset.eq_of_subset_of_card_le (by
  intro z hz;simp only[Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz with rfl | rfl | rfl<;>assumption) (by rw[hcard,h3])
 have e2:({p,r,c}:Finset X)=t':=Finset.eq_of_subset_of_card_le (by
  intro z hz;simp only[Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz with rfl | rfl | rfl<;>assumption) (by rw[hcard,h3'])
 exact e1.symm.trans e2
omit [Fintype X] in
theorem QbJ {t t':Finset X} (h3:t.card=3) (h3':t'.card=3) {p r p' r':X}
  (hpr:p≠r) (hpr':p'≠r') (hne:s(p,r)≠s(p',r'))
  (hp:p∈t) (hr:r∈t) (hp2:p'∈t) (hr2:r'∈t)
  (hp':p∈t') (hr':r∈t') (hp2':p'∈t') (hr2':r'∈t'):t=t':=by
 by_cases h:p'=p\/p'=r
 · have h1:r'≠p:=by
    intro h1;rcases h with h | h
    ·exact hpr' (h.trans h1.symm)
    ·apply hne;rw[h,h1];exact Sym2.eq_swap
   have h2:r'≠r:=by
    intro h2;rcases h with h | h
    ·apply hne;rw[h,h2]
    ·exact hpr' (h.trans h2.symm)
   exact WE h3 h3' hpr h1 h2 hp hr hr2 hp' hr' hr2'
 · push Not at h
   exact WE h3 h3' hpr h.1 h.2 hp hr hp2 hp' hr' hp2'
theorem hat_sub {t t':Finset X} (h3:t.card=3)
  (hcl: ∀x∈t,∀y∈t,x≠y->D.Adj x y) (h:Qm D t⊆Qm D t'):t⊆t':=by
 intro x hx
 have hc:0<(t.erase x).card:=by rw[Finset.card_erase_of_mem hx,h3];norm_num
 obtain⟨y,hy⟩:=Finset.card_pos.mp hc
 have hyx:=Finset.ne_of_mem_erase hy
 have hyt:=Finset.mem_of_mem_erase hy
 have hadj:s(x,y)∈D.edgeSet:=hcl x hx y hyt (Ne.symm hyx)
 exact((Qp hadj).mp (h ((Qp hadj).mpr ⟨hx,hyt⟩))).1
theorem WW {t:Finset X} (h3:t.card=3)
  (hcl: ∀x∈t,∀y∈t,x≠y->D.Adj x y):(Qm D t).card=3:=by
 obtain⟨x,y,z,hxy,hxz,hyz,rfl⟩:=Finset.card_eq_three.mp h3
 have axy:s(x,y)∈D.edgeSet:=hcl x (by simp) y (by simp) hxy
 have axz:s(x,z)∈D.edgeSet:=hcl x (by simp) z (by simp) hxz
 have ayz:s(y,z)∈D.edgeSet:=hcl y (by simp) z (by simp) hyz
 have:Qm D {x,y,z}
   ={(⟨s(x,y),axy⟩:D.edgeSet),⟨s(x,z),axz⟩,⟨s(y,z),ayz⟩}:=by
  ext ⟨e,he⟩
  induction e using Sym2.ind with
  | _ p r=>
   have hpr:p≠r:=D.ne_of_adj he;rw[Qp];simp only[Finset.mem_insert,Finset.mem_singleton,Subtype.mk.injEq,Sym2.eq_iff];constructor
   ·rintro⟨(rfl | rfl | rfl),(rfl | rfl | rfl)⟩<;>simp_all
   · rintro((⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) | (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩))
      <;> simp
 rw[this]
 refine Finset.card_eq_three.mpr ⟨_,_,_, ?_, ?_, ?_,rfl⟩
 ·simp only[ne_eq,Subtype.mk.injEq,Sym2.eq_iff];tauto
 ·simp only[ne_eq,Subtype.mk.injEq,Sym2.eq_iff];tauto
 ·simp only[ne_eq,Subtype.mk.injEq,Sym2.eq_iff];tauto
theorem Qbj (v:X):(Nx D v).card<=Fintype.card X:=by
 rw[<-Finset.card_univ];refine Finset.card_le_card_of_injOn (ZE D v) (λ _ _=>Finset.mem_univ _) ?_;intro e1 h1 e2 h2 h;have m1:v∈e1.1:=(Finset.mem_filter.mp h1).2;have m2:v∈e2.1:=(Finset.mem_filter.mp h2).2;apply Subtype.ext;rw[<-Qx m1,<-Qx m2,h]
end Graph
end Qa.Qb.T9Eq
end
section
namespace Qa.Qb.Qe
open Finset
open OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1
namespace Qe
end Qe
open Finset
open OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1
namespace Qe
section B3b
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}
lemma ZI (q:V⊕Fin Δ->Prop) [DecidablePred q]:
  (univ.filter q).card=(univ.filter λ w=>q (Sum.inl w)).card+
   (univ.filter λ c=>q (Sum.inr c)).card:=by
 simp only[Finset.card_filter];rw[Fintype.sum_sum_type]
end B3b
end Qe
open Finset
open OMA.R_wp_overfull_conjecture_R1_H1_R1_H1_R1_H4_R1
namespace Qe
end Qe
open Finset Matrix
namespace Qe
end Qe
namespace Qe
end Qe
namespace Qe
end Qe
namespace Qe
open T8
end Qe
end Qa.Qb.Qe
end
section
namespace Qa.Qb.T9Eq
open Finset Qa.Qb.T9
section Alg
lemma Qd6 (z:ℝ) (hz:0<=z): ∀Y:ℕ,2<=Y->1+(Y:ℝ)/2*(z^2-1)<=z^Y:=by
 intro Y
 induction Y using Nat.strong_induction_on with
 | _ Y ih=>
 intro hY;rcases (show Y=2\/Y=3\/4<=Y by omega) with rfl | rfl | h4
 ·norm_num
 · push_cast
   nlinarith[sq_nonneg (z-1),mul_nonneg hz (sq_nonneg (z-1))]
 · obtain⟨Y',rfl⟩: ∃Y',Y=Y'+2:=⟨Y-2,by omega⟩
   have h:=ih Y' (by omega) (by omega)
   have hz2:0<=z^2:=sq_nonneg z
   have h1:z^2*(1+(Y':ℝ)/2*(z^2-1))<=z^2*z^Y':=
    mul_le_mul_of_nonneg_left h hz2
   have hY0:(0:ℝ)<=Y':=Nat.cast_nonneg _
   have h2:1+((Y'+2:ℕ):ℝ)/2*(z^2-1)<=z^2*(1+(Y':ℝ)/2*(z^2-1)):=by
    push_cast;nlinarith[mul_nonneg hY0 (sq_nonneg (z^2-1))]
   calc _<=_:=h2
    _<=z^2*z^Y':=h1
    _=z^(Y'+2):=by ring
end Alg
section Qdm
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α -> ℝ} {N : ι -> Finset α} {m q a : ℝ} {T : ℕ}
lemma ZZ (hq0:0<=q) (hq1:q<1) (i:ℕ):0<sq q i:=pow_pos (by linarith) i
omit [Fintype ι] in
lemma JU (L M:Finset α) (ev:Ev α) (h:ks ev⊆L):
  ((ks ev∩M).card:ℝ)= ∑g∈M∩L,(if g∈ks ev then(1:ℝ) else 0):=by
 rw[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,mul_one]
 congr 2
 ext g
 simp only[Finset.mem_inter,Finset.mem_filter]
 constructor
 ·rintro⟨h1,h2⟩;exact⟨⟨h2,h h1⟩,h1⟩
 ·rintro⟨⟨h1,_⟩,h2⟩;exact⟨h2,h1⟩
lemma QdJ {L:Finset α} {ε:ℝ} {p:Ev α->ℝ} (hp:OneStep 𝒯 L q ε p) (M:Finset α):
  ∑ev,p ev*((ks ev∩M).card:ℝ)=q*(M∩L).card:=by
 have h1: ∀ev,p ev*((ks ev∩M).card:ℝ)=
   p ev* ∑g∈M∩L,(if g∈ks ev then(1:ℝ) else 0):=by
  intro ev
  by_cases h:p ev=0
  ·rw[h,zero_mul,zero_mul]
  ·rw[JU L M ev (hp.supp ev h).1]
 rw[Finset.sum_congr rfl λ ev _=>h1 ev]
 simp_rw [Finset.mul_sum]
 rw[Finset.sum_comm]
 rw[Finset.sum_congr rfl λ g hg=>hp.Jl g (Finset.mem_inter.mp hg).2]
 rw[Finset.sum_const,nsmul_eq_mul];ring
omit [Fintype ι] in
lemma QaD {L:Finset α} {ε:ℝ} {p:Ev α->ℝ} (hp:OneStep 𝒯 L q ε p) (M:Finset α)
  (hM2: ∀f∈𝒯,(f∩M).card<=2) (ev:Ev α) (hev:p ev≠0):
  ((dk ev∩M).card=0/\(ks ev∩M).card<=2)\/
   ((dk ev∩M).card=1/\(ks ev∩M).card=1):=by
 rcases ev with _ | (f | e)
 ·left;simp[ks,dk]
 · left
   refine⟨by simp[dk], ?_⟩
   rcases (hp.supp _ hev).2 with h | h
   ·exact hM2 _ h
   ·exact(Finset.card_le_card Finset.inter_subset_left).trans (h.trans (by norm_num))
 · simp only[ks,dk]
   by_cases he:e∈M
   ·right;rw[Finset.singleton_inter_of_mem he];simp
   ·left;rw[Finset.singleton_inter_of_notMem he];simp
lemma Q1 {ε':Type} [Fintype ε'] (p F G:ε'->ℝ) (hp: ∀e,0<=p e)
  (h: ∀e,p e≠0->F e<=G e): ∑e,p e*F e<= ∑e,p e*G e:=by
 refine Finset.sum_le_sum λ e _=> ?_
 by_cases he:p e=0
 ·rw[he,zero_mul,zero_mul]
 ·exact mul_le_mul_of_nonneg_left (h e he) (hp e)
end Qdm
section Markov
variable {σ : Type} [Fintype σ]
theorem QaB {K:σ->σ->ℝ} (hK:IsKernel K) (Φ:σ->ℝ) (hΦ0: ∀x,0<=Φ x)
  (hsup: ∀x,∑y,K x y*Φ y<=Φ x) (c:ℝ) (hc:0<c):
  ∀(n:ℕ) (x:σ),Pr K n x (λ y=>c<=Φ y)<=Φ x/c:=by
 classical
 intro n
 induction n with
 | zero=>
  intro x;simp only[Pr];split_ifs with h
  ·rw[le_div_iff₀ hc];linarith
  ·exact div_nonneg (hΦ0 x) hc.le
 | succ n ih=>
  intro x;simp only[Pr]
  calc ∑y,K x y*Pr K n y (λ y=>c<=Φ y)<= ∑y,K x y*(Φ y/c):=
        Finset.sum_le_sum λ y _=>mul_le_mul_of_nonneg_left (ih y) (hK.nonneg x y)
   _=(∑y,K x y*Φ y)/c:=by rw[Finset.sum_div];congr 1;ext y;ring
   _<=Φ x/c:=div_le_div_of_nonneg_right (hsup x) hc.le
end Markov
end Qa.Qb.T9Eq
namespace Qa.Qb.Cut
end Qa.Qb.Cut
end
section
namespace Qa.Qb.Greedy
open Finset
variable {X : Type} [Fintype X] [DecidableEq X]
lemma Qar (x0:X) (J:Finset (Sym2 X)) (Qg:Sym2 X->Finset X) (θ P:ℝ)
  (hθ0:0<θ)
  (hP: ∀e∈J,∀z∈Qg e,(((Partners J e z).filter (λ q=>q.2∈Qg q.1)).card:ℝ)<=P)
  (Qo: ∀e∈J,θ<=(Qg e).card) (hnum:4*P<=θ):
  ∀n,∀S:Finset (Sym2 X),S.card=n->S⊆J-> ∀e∈S,
   θ/2*((Qk x0 Qg (S.erase e)).card:ℝ)<=(Qk x0 Qg S).card:=by
 classical
 intro n
 induction n using Nat.strong_induction_on with
 | _ n ih=>
 intro S hSn hSJ e he
 set S':=S.erase e with hS'
 have hS'J:S'⊆J:=(erase_subset _ _).trans hSJ
 have heJ:e∈J:=hSJ he
 have heS':e∉S':=Finset.notMem_erase e S
 have IH: ∀e'∈S',((Qk x0 Qg (S'.erase e')).card:ℝ)<=
   2/θ*(Qk x0 Qg S').card:=by
  intro e' he'
  have hlt:S'.card<n:=by rw[<-hSn,hS'];exact card_erase_lt_of_mem he
  have:=ih S'.card hlt S' rfl hS'J e' he'
  rw[div_mul_eq_mul_div,le_div_iff₀ hθ0]
  linarith
 set G':=Qk x0 Qg S' with hG'
 set F':ℝ:=(G'.card:ℝ) with hF'
 set Pairs:=G'×ˢ Qg e with hPairs
 set GoodP:=Pairs.filter (λ p=> ∀e'∈S',¬Wu e p.2 e' (p.1 e')) with hGoodP
 set BadP:=Pairs.filter (λ p=> ∃e'∈S',Wu e p.2 e' (p.1 e')) with hBadP
 have hsplit:Pairs.card=GoodP.card+BadP.card:=by
  rw[hGoodP,hBadP,<-card_union_of_disjoint (disjoint_filter.mpr λ p _ h1 h2=>by
   obtain⟨e',he',hc⟩:=h2;exact h1 e' he' hc)]
  congr 1;ext p;simp only[mem_union,mem_filter];constructor
  · intro hp
    by_cases h: ∃e'∈S',Wu e p.2 e' (p.1 e')
    ·exact Or.inr ⟨hp,h⟩
    ·push Not at h;exact Or.inl ⟨hp,h⟩
  ·rintro(h | h)<;>exact h.1
 have hG1:GoodP.card<=(Qk x0 Qg S).card:=by
  refine card_le_card_of_injOn (λ p=>Function.update p.1 e p.2) ?_ ?_
  · intro p hp
    simp only[hGoodP,hPairs,coe_filter,mem_product,Set.mem_ofPred_eq] at hp
    obtain⟨⟨hp1,hp2⟩,hp3⟩:=hp
    rw[hG',QI] at hp1
    simp only[mem_coe,QI]
    refine⟨λ e2=>⟨λ he2=> ?_,λ he2=> ?_⟩,λ e1 he1 e2 he2 hne=> ?_⟩
    · by_cases h:e2=e
      ·subst h;simp[hp2]
      ·rw[Function.update_of_ne h];exact(hp1.1 e2).1 (mem_erase.mpr ⟨h,he2⟩)
    · have h:e2≠e:=λ h=>he2 (h▸he)
      rw[Function.update_of_ne h]
      exact(hp1.1 e2).2 (λ h'=>he2 (mem_of_mem_erase h'))
    · by_cases h1:e1=e
      · subst h1
        have h2:e2≠e1:=λ h=>hne h.symm
        rw[Function.update_self,Function.update_of_ne h2]
        exact hp3 e2 (mem_erase.mpr ⟨h2,he2⟩)
      · by_cases h2:e2=e
        · subst h2
          rw[Function.update_self,Function.update_of_ne h1]
          exact λ hc=>hp3 e1 (mem_erase.mpr ⟨h1,he1⟩) (Qcb hc)
        · rw[Function.update_of_ne h1,Function.update_of_ne h2]
          exact hp1.2 e1 (mem_erase.mpr ⟨h1,he1⟩) e2 (mem_erase.mpr ⟨h2,he2⟩) hne
  · intro p hp q hq heq
    simp only[hGoodP,hPairs,coe_filter,mem_product,Set.mem_ofPred_eq] at hp hq
    have hpe:p.1 e=x0:=((QI.mp hp.1.1).1 e).2 heS'
    have hqe:q.1 e=x0:=((QI.mp hq.1.1).1 e).2 heS'
    have h2:p.2=q.2:=by
     have:=congrFun heq e;simpa using this
    have h1:p.1=q.1:=by
     funext e2;by_cases h:e2=e
     ·subst h;rw[hpe,hqe]
     · have:=congrFun heq e2
       simp only[Function.update_of_ne h] at this
       exact this
    exact Prod.ext h1 h2
 have hB1:BadP⊆(Qg e).biUnion (λ z=>((Partners J e z).filter
   (λ q=>q.2∈Qg q.1/\q.1∈S')).biUnion
   (λ q=>(G'.filter (λ ψ=>ψ q.1=q.2))×ˢ {z})):=by
  intro p hp
  simp only[hBadP,hPairs,mem_filter,mem_product] at hp
  obtain⟨⟨hp1,hp2⟩,e',he',hc⟩:=hp
  rw[mem_biUnion]
  refine⟨p.2,hp2, ?_⟩
  rw[mem_biUnion]
  have hcand:p.1 e'∈Qg e':=by
   rw[hG',QI] at hp1;exact(hp1.1 e').1 he'
  refine⟨(e',p.1 e'),mem_filter.mpr ⟨Qaw (hS'J he') hc,hcand,he'⟩, ?_⟩
  rw[mem_product,mem_filter]
  exact⟨⟨hp1,rfl⟩,mem_singleton_self _⟩
 have hB2:(BadP.card:ℝ)<= ∑z∈Qg e,∑q∈(Partners J e z).filter
   (λ q=>q.2∈Qg q.1/\q.1∈S'),(2/θ*F'):=by
  have c1:=(card_le_card hB1).trans card_biUnion_le
  have c2: ∀z∈Qg e,(((Partners J e z).filter (λ q=>q.2∈Qg q.1/\q.1∈S')).biUnion
    (λ q=>(G'.filter (λ ψ=>ψ q.1=q.2))×ˢ ({z}:Finset X))).card<=
    ∑q∈(Partners J e z).filter (λ q=>q.2∈Qg q.1/\q.1∈S'),
     (Qk x0 Qg (S'.erase q.1)).card:=by
   intro z _
   refine card_biUnion_le.trans (sum_le_sum λ q _=> ?_)
   rw[card_product,card_singleton,mul_one]
   exact QaI x0 Qg S' q.1 q.2
  have c3:=c1.trans (sum_le_sum c2)
  have c4:(BadP.card:ℝ)<= ∑z∈Qg e,∑q∈(Partners J e z).filter
    (λ q=>q.2∈Qg q.1/\q.1∈S'),((Qk x0 Qg (S'.erase q.1)).card:ℝ):=by
   exact_mod_cast c3
  refine c4.trans (sum_le_sum λ z _=>sum_le_sum λ q hq=> ?_)
  exact IH q.1 (mem_filter.mp hq).2.2
 have hB3:(BadP.card:ℝ)<=(Qg e).card*(P*(2/θ*F')):=by
  refine hB2.trans ?_;rw[<-nsmul_eq_mul,<-sum_const];refine sum_le_sum λ z hz=> ?_;rw[sum_const,nsmul_eq_mul]
  have h1:(((Partners J e z).filter (λ q=>q.2∈Qg q.1/\q.1∈S')).card:ℝ)<=P:=by
   refine le_trans ?_ (hP e heJ z hz)
   exact_mod_cast card_le_card (λ q hq=>by
    simp only[mem_filter] at hq⊢;exact⟨hq.1,hq.2.1⟩)
  have h2:0<=2/θ*F':=by positivity
  exact mul_le_mul_of_nonneg_right h1 h2
 have hP':(Pairs.card:ℝ)=F'*(Qg e).card:=by
  rw[hPairs,card_product];push_cast;rfl
 have hF0:0<=F':=by positivity
 have key:P*(2/θ*F')<=F'/2:=by
  rw[show P*(2/θ*F')=(2*P/θ)*F' by ring]
  have:2*P/θ<=1/2:=by rw[div_le_iff₀ hθ0];linarith
  nlinarith
 have hsplitR:(Pairs.card:ℝ)=GoodP.card+BadP.card:=by exact_mod_cast hsplit
 have hG1R:(GoodP.card:ℝ)<=(Qk x0 Qg S).card:=by exact_mod_cast hG1
 have hc0:(0:ℝ)<=(Qg e).card:=by positivity
 have hB4:(BadP.card:ℝ)<=(Qg e).card*(F'/2):=
  hB3.trans (mul_le_mul_of_nonneg_left key hc0)
 have hce:=Qo e heJ
 have:θ/2*F'<=(Qg e).card*(F'/2):=by nlinarith
 nlinarith
lemma count_cover_P (x0:X) (J:Finset (Sym2 X)) (Qg:Sym2 X->Finset X) (θ P:ℝ)
  (hθ0:0<θ)
  (hP: ∀e∈J,∀z∈Qg e,(((Partners J e z).filter (λ q=>q.2∈Qg q.1)).card:ℝ)<=P)
  (Qo: ∀e∈J,θ<=(Qg e).card) (hnum:4*P<=θ):
  ∃ψ:Sym2 X->X,(∀e∈J,ψ e∈Qg e)/\
   (∀e∈J,∀e'∈J,e≠e'-> ∀a∈e,∀a'∈e',s(a,ψ e)≠s(a',ψ e')):=by
 classical
 have hpos: ∀S:Finset (Sym2 X),S⊆J->0<(Qk x0 Qg S).card:=by
  intro S
  induction S using Finset.induction_on with
  | empty=>
   intro _;apply card_pos.mpr;refine⟨λ _=>x0, ?_⟩;rw[QI];simp
  | insert e S he ih=>
   intro hS;have h1:=ih ((subset_insert _ _).trans hS);have h2:=Qar x0 J Qg θ P hθ0 hP Qo hnum _ (insert e S) rfl hS e (mem_insert_self _ _);rw[erase_insert he] at h2;have h3:(0:ℝ)<(Qk x0 Qg S).card:=by exact_mod_cast h1
   have:(0:ℝ)<(Qk x0 Qg (insert e S)).card:=lt_of_lt_of_le (by positivity) h2
   exact_mod_cast this
 obtain⟨ψ,hψ⟩:=card_pos.mp (hpos J subset_rfl)
 rw[QI] at hψ
 refine⟨ψ,λ e he=>(hψ.1 e).1 he,λ e he e' he' hne a ha a' ha' h=> ?_⟩
 exact hψ.2 e he e' he' hne ⟨a,ha,a',ha',h⟩
lemma card_Partners_win (J:Finset (Sym2 X)) (Qg:Sym2 X->Finset X)
  (Win:X->X->Finset (Sym2 X)) (Wb:ℝ)
  (hW: ∀e' a z,a∈e'->z∈Qg e'->e'∈Win a z)
  (hWb: ∀a z,(((J.filter λ e'=>e'∈Win a z)).card:ℝ)<=Wb) (e:Sym2 X) (z:X):
  (((Partners J e z).filter (λ q=>q.2∈Qg q.1)).card:ℝ)<=4*Wb:=by
 classical
 have hsub:(Partners J e z).filter (λ q=>q.2∈Qg q.1)⊆(vs e).biUnion (λ a=>
   ((J.filter λ e'=>e'∈Win a z)×ˢ {z})∪((J.filter λ e'=>e'∈Win z a)×ˢ {a})):=by
  intro q hq
  rw[mem_filter] at hq
  obtain⟨hq1,hq2⟩:=hq
  unfold Partners at hq1
  rw[mem_biUnion] at hq1⊢
  obtain⟨a,ha,hq1⟩:=hq1
  refine⟨a,ha, ?_⟩
  rw[mem_union,mem_product,mem_product] at hq1⊢
  rcases hq1 with⟨h1,h2⟩ | ⟨h1,h2⟩
  · left
    rw[mem_filter] at h1⊢
    rw[mem_singleton] at h2
    refine⟨⟨h1.1,hW q.1 a z h1.2 (h2▸hq2)⟩,by rw[mem_singleton];exact h2⟩
  · right
    rw[mem_filter] at h1⊢
    rw[mem_singleton] at h2
    refine⟨⟨h1.1,hW q.1 z a h1.2 (h2▸hq2)⟩,by rw[mem_singleton];exact h2⟩
 have h1:=(card_le_card hsub).trans card_biUnion_le
 have h2: ∀a∈vs e,(((J.filter λ e'=>e'∈Win a z)×ˢ ({z}:Finset X))∪
   ((J.filter λ e'=>e'∈Win z a)×ˢ {a})).card<=
   (J.filter λ e'=>e'∈Win a z).card+(J.filter λ e'=>e'∈Win z a).card:=by
  intro a _
  refine(card_union_le _ _).trans ?_
  simp
 have h3:=h1.trans (sum_le_sum h2)
 have h4:(((Partners J e z).filter (λ q=>q.2∈Qg q.1)).card:ℝ)<=
   ∑a∈vs e,(((J.filter λ e'=>e'∈Win a z).card:ℝ)+
    (J.filter λ e'=>e'∈Win z a).card):=by exact_mod_cast h3
 have h5: ∑a∈vs e,(((J.filter λ e'=>e'∈Win a z).card:ℝ)+
   (J.filter λ e'=>e'∈Win z a).card)<= ∑a∈vs e,(2*Wb):=
  sum_le_sum λ a _=>by have:=hWb a z;have:=hWb z a;linarith
 have h6:((vs e).card:ℝ)<=2:=by exact_mod_cast Qbt e
 have hW0:0<=Wb:=le_trans (by positivity) (hWb z z)
 rw[sum_const,nsmul_eq_mul] at h5
 nlinarith
end Qa.Qb.Greedy
namespace Qa.Qb.Qe
open Finset Greedy
namespace Qj
end Qj
end Qa.Qb.Qe
end
section
namespace Qa.Qb
open Finset
open scoped Classical
noncomputable section
namespace T8
namespace Qh
variable {V : Type} [Fintype V] (S : Qh V)
def Qcu {D:FV V S.Δ->FV V S.Δ->Prop} (c:QK (FV V S.Δ) D) (ψ:Fin c.nW->FV V S.Δ):
  FV V S.Δ⊕Fin c.nW->FV V S.Δ:=
 Sum.elim id ψ
end Qh
namespace A2
section T6A
variable {V : Type} [Fintype V]
section Qd3
variable (S : Qh V) {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable (c : QK (FV V S.Δ) (S.QN E C')) (ψ : Fin c.nW -> FV V S.Δ)
def es (r:Fin c.nR):FV V S.Δ:=S.Qcu c ψ (c.rs r)
def et (r:Fin c.nR):FV V S.Δ:=S.Qcu c ψ (c.rt r)
def Jr (r:Fin c.nR):ℕ:=QeF (es S c ψ r) (et S c ψ r)
def Mates (r r':Fin c.nR):Prop:= ∃f,Sum.inr r∈c.mem f/\Sum.inr r'∈c.mem f
def Qej (r:Fin c.nR):Finset (V⊕Fin S.Δ):=
 (univ.filter λ f:Fin c.nF=>Sum.inr r∈c.mem f).biUnion
  λ f=>(c.verts f).image λ v=>el (S.Qcu c ψ v)
variable {S c ψ}
variable {m : ℕ} {β C : ℝ} {μ : ℕ}
end Qd3
section QeC
variable (S : Qh V) {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable (c : QK (FV V S.Δ) (S.QN E C')) (ψ : Fin c.nW -> FV V S.Δ)
variable (zz : Fin c.nR -> ℕ -> FV V S.Δ)
def Qc0 (k:ℕ) (e:V⊕Fin S.Δ):Finset (Fin c.nR×ℕ):=
 ((univ:Finset (Fin c.nR))×ˢ range 6).filter λ p=>
  p.1.val<k/\0<p.2/\p.2<Jr S c ψ p.1/\el (zz p.1 p.2)=e
structure Qe6 (Q:ℝ) (k:ℕ):Prop where
 Qe5 : ∀ r : Fin c.nR, r.val < k -> zz r 0 = es S c ψ r /\ zz r (Jr S c ψ r) = et S c ψ r
 arcs: ∀r:Fin c.nR,r.val<k-> ∀i<Jr S c ψ r,
  S.Arc (zz r i,zz r (i+1))/\ ¬S.lift E C' (zz r i,zz r (i+1))
 inner: ∀r:Fin c.nR,r.val<k-> ∀i,0< i->i<Jr S c ψ r->
  el (zz r i)≠el (es S c ψ r)/\el (zz r i)≠el (et S c ψ r)/\el (zz r i)∉Qej S c ψ r
 dist: ∀r:Fin c.nR,r.val<k-> ∀i j,0< i->i<j->j<Jr S c ψ r->
  el (zz r i)≠el (zz r j)
 sep: ∀r r':Fin c.nR,r'.val<r.val->r.val<k-> ∀i<Jr S c ψ r,∀i'<Jr S c ψ r',
  ep (zz r i,zz r (i+1))≠ep (zz r' i',zz r' (i'+1))
 Qe3: ∀r r':Fin c.nR,r'.val<r.val->r.val<k->Mates S c r r'->
  ∀i,0< i->i<Jr S c ψ r-> ∀j≤Jr S c ψ r',el (zz r i)≠el (zz r' j)
 free: ∀e,(#(Qc0 S c ψ zz k e):ℝ)<=Q
variable {S c ψ zz}
variable {m : ℕ} {β C : ℝ} {μ : ℕ}
end QeC
section QdY
variable {S : Qh V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : QK (FV V S.Δ) (S.QN E C')} {ψ : Fin c.nW -> FV V S.Δ}
variable {zz : Fin c.nR -> ℕ -> FV V S.Δ} {Q : ℝ} {k : ℕ}
end QdY
section QdC
variable {μ : ℕ}
variable (S : Qh V) {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable (c : QK (FV V S.Δ) (S.QN E C')) (ψ : Fin c.nW -> FV V S.Δ)
variable (zz : Fin c.nR -> ℕ -> FV V S.Δ)
variable {S c ψ zz} {Q : ℝ} {k : ℕ}
end QdC
section QeJ
variable (S : Qh V) {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable (c : QK (FV V S.Δ) (S.QN E C')) (ψ : Fin c.nW -> FV V S.Δ)
variable (zz : Fin c.nR -> ℕ -> FV V S.Δ)
variable {S c ψ zz} {Q : ℝ} {k : ℕ}
end QeJ
section MM6
variable {S : Qh V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : QK (FV V S.Δ) (S.QN E C')} {ψ : Fin c.nW -> FV V S.Δ}
variable {m : ℕ} {β C : ℝ} {μ : ℕ}
end MM6
section QdA
variable {S : Qh V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : QK (FV V S.Δ) (S.QN E C')}
variable {m : ℕ} {β C : ℝ} {μ : ℕ}
end QdA
section VD6
variable {S : Qh V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : QK (FV V S.Δ) (S.QN E C')} {ψ : Fin c.nW -> FV V S.Δ}
variable {zz : Fin c.nR -> ℕ -> FV V S.Δ} {Q : ℝ}
variable {m : ℕ} {β C : ℝ} {μ : ℕ}
end VD6
section QdG
variable {S : Qh V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : QK (FV V S.Δ) (S.QN E C')} {ψ : Fin c.nW -> FV V S.Δ}
variable {zz : Fin c.nR -> ℕ -> FV V S.Δ} {Q : ℝ}
variable {m : ℕ} {β C : ℝ} {μ : ℕ}
end QdG
section Qc6
variable {S : Qh V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : QK (FV V S.Δ) (S.QN E C')} {ψ : Fin c.nW -> FV V S.Δ}
variable {zz : Fin c.nR -> ℕ -> FV V S.Δ} {Q : ℝ}
variable {m : ℕ} {β C : ℝ} {μ : ℕ}
end Qc6
section QeP
variable {V : Type} [Fintype V]
variable {S : Qh V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : QK (FV V S.Δ) (S.QN E C')} {ψ : Fin c.nW -> FV V S.Δ}
variable {m : ℕ} {β C : ℝ} {μ : ℕ}
end QeP
end T6A
section Qd7
variable {V : Type} [Fintype V]
variable {S : Qh V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : QK (FV V S.Δ) (S.QN E C')} {ψ : Fin c.nW -> FV V S.Δ}
variable {zz : Fin c.nR -> ℕ -> FV V S.Δ} {Q : ℝ} {k : ℕ}
variable {m : ℕ} {β C : ℝ}
end Qd7
section Qdg
variable {V : Type} [Fintype V]
end Qdg
section QeO
variable {V : Type} [Fintype V]
variable {S : Qh V} {E : V -> V -> Prop} {C' : V -> Fin S.Δ -> Prop}
variable {c : QK (FV V S.Δ) (S.QN E C')}
end QeO
end A2
end T8
end
end Qa.Qb
end
section
namespace Qa.Qb.Cut
end Qa.Qb.Cut
namespace Qa.Qb.Qe
open Finset
namespace Qj
section QdH
open Cut
variable {V : Type} [Fintype V]
open scoped Classical
lemma QaY (H H0:SimpleGraph V) [DecidableRel H.Adj] [DecidableRel H0.Adj] (X Y:Finset (V×Bool)):
  (eC H X Y:ℝ)<=eC H0 X Y+
   ∑p∈X,((univ.filter λ y=>H.Adj p.1 y/\ ¬H0.Adj p.1 y).card:ℝ):=by
 classical
 rw[QP,QP]
 have key: ∀p∈X,((Y.filter λ q=>Qn H p q).card:ℝ)<=
   (Y.filter λ q=>Qn H0 p q).card+
    ((univ.filter λ y=>H.Adj p.1 y/\ ¬H0.Adj p.1 y).card:ℝ):=by
  intro p _
  have h1:(Y.filter λ q=>Qn H p q)⊆(Y.filter λ q=>Qn H0 p q)∪
    (univ.filter λ q:V×Bool=>H.Adj p.1 q.1/\ ¬H0.Adj p.1 q.1/\p.2≠q.2):=by
   intro q hq
   rw[mem_filter] at hq
   rw[mem_union,mem_filter,mem_filter]
   unfold Qn at hq⊢
   simp only[mem_univ,true_and]
   by_cases h:H0.Adj p.1 q.1
   ·exact Or.inl ⟨hq.1,h,hq.2.2⟩
   ·exact Or.inr ⟨hq.2.1,h,hq.2.2⟩
  have h2:(univ.filter λ q:V×Bool=>H.Adj p.1 q.1/\ ¬H0.Adj p.1 q.1/\p.2≠q.2).card<=
    (univ.filter λ y=>H.Adj p.1 y/\ ¬H0.Adj p.1 y).card:=by
   refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
   · intro q hq
     simp only[coe_filter,mem_univ,true_and,Set.mem_ofPred_eq] at hq⊢
     exact⟨hq.1,hq.2.1⟩
   · intro q hq q' hq' h
     simp only[coe_filter,mem_univ,true_and,Set.mem_ofPred_eq] at hq hq'
     refine Prod.ext h ?_
     have a:=hq.2.2;have b:=hq'.2.2
     cases hp:p.2<;>cases h1:q.2<;>cases h2:q'.2<;>simp_all
  have h3:=(card_le_card h1).trans (card_union_le _ _)
  have h4:((Y.filter λ q=>Qn H p q).card:ℝ)<=(Y.filter λ q=>Qn H0 p q).card+
    (univ.filter λ q:V×Bool=>H.Adj p.1 q.1/\ ¬H0.Adj p.1 q.1/\p.2≠q.2).card:=by
   exact_mod_cast h3
  have h5:((univ.filter λ q:V×Bool=>H.Adj p.1 q.1/\ ¬H0.Adj p.1 q.1/\p.2≠q.2).card:ℝ)<=
    (univ.filter λ y=>H.Adj p.1 y/\ ¬H0.Adj p.1 y).card:=by exact_mod_cast h2
  linarith
 push_cast
 calc ∑p∈X,((Y.filter λ q=>Qn H p q).card:ℝ)
    <= ∑p∈X,(((Y.filter λ q=>Qn H0 p q).card:ℝ)+
       ((univ.filter λ y=>H.Adj p.1 y/\ ¬H0.Adj p.1 y).card:ℝ)):=sum_le_sum key
  _=_:=by rw[sum_add_distrib]
end QdH
end Qj
namespace Qj
end Qj
end Qa.Qb.Qe
end
section
namespace Qa.Qb.Freedman
open Finset Qa.Qb.T9
noncomputable def bk (b:ℝ):ℝ:=1/2+2*b/9
lemma Jz {b:ℝ} (hb:0<=b):1/2<=bk b:=by
 unfold bk;linarith
lemma JM {b:ℝ} (hb:b<=1):bk b<=1:=by
 unfold bk;linarith
lemma QQ {b:ℝ} (hb:0<=b):0<=bk b:=by
 unfold bk;positivity
lemma exp_le_quad_neg {t:ℝ} (ht:t<=0):Real.exp t<=1+t+t^2/2:=by
 set u:= -t with hu;have hu0:0<=u:=by rw[hu];linarith
 have h1: ∑i∈Finset.range 4,u^i/(i.factorial:ℝ)<=Real.exp u:=
  Real.sum_le_exp_of_nonneg hu0 4
 simp[Finset.sum_range_succ,Nat.factorial] at h1;have hpos:0<1-u+u^2/2:=by nlinarith[sq_nonneg (u-1)]
 have hprod:1<=(1-u+u^2/2)*Real.exp u:=by
  have h2:(1-u+u^2/2)*(1+u+u^2/2+u^3/6)
     <=(1-u+u^2/2)*Real.exp u:=by
   apply mul_le_mul_of_nonneg_left _ hpos.le
   have:(1:ℝ)+u+u^2*(1/2)+u^3*(1/6)<=Real.exp u:=by
    convert h1 using 1;ring
   linarith
  have h3:1<=(1-u+u^2/2)*(1+u+u^2/2+u^3/6):=by
   have:(1-u+u^2/2)*(1+u+u^2/2+u^3/6)
     =1+u^3/6+u^4/12+u^5/12:=by ring
   rw[this];have:=pow_nonneg hu0 3;have:=pow_nonneg hu0 4;have:=pow_nonneg hu0 5;linarith
  linarith
 have ht':t= -u:=by rw[hu];ring
 rw[ht',Real.exp_neg];have hE:=Real.exp_pos u;rw[inv_le_iff_one_le_mul₀ hE];nlinarith
theorem Qb5 {t b:ℝ} (QM:0<=b) (QO:b<=1) (ht:t<=b):
  Real.exp t<=1+t+bk b*t^2:=by
 rcases le_or_gt t 0 with h | h
 · refine(exp_le_quad_neg h).trans ?_
   have:=Jz QM
   nlinarith[sq_nonneg t]
 · have h1:=Real.exp_bound' h.le (ht.trans QO) (n:=3) (by norm_num)
   simp[Finset.sum_range_succ,Nat.factorial] at h1
   have h2:t^3<=b*t^2:=by
    have:t^3=t*t^2:=by ring
    rw[this];exact mul_le_mul_of_nonneg_right ht (sq_nonneg t)
   unfold bk
   nlinarith
theorem Qby {ε:Type} [Fintype ε] (p ξ:ε->ℝ) (hp0: ∀y,0<=p y)
  (hp1: ∑y,p y=1) (θ v b:ℝ) (Qo:0<=θ) (QM:0<=b) (QO:b<=1)
  (hmean: ∑y,p y*ξ y<=0) (hvar: ∑y,p y*ξ y^2<=v)
  (hbd: ∀y,p y≠0->θ*ξ y<=b):
  ∑y,p y*Real.exp (θ*ξ y)<=Real.exp (bk b*θ^2*v):=by
 have h1: ∑y,p y*Real.exp (θ*ξ y)
    <= ∑y,(p y+θ*(p y*ξ y)+bk b*θ^2*(p y*ξ y^2)):=by
  refine Finset.sum_le_sum λ y _=> ?_
  by_cases h0:p y=0
  ·rw[h0];simp
  · have:=mul_le_mul_of_nonneg_left (Qb5 QM QO (hbd y h0)) (hp0 y)
    nlinarith[this]
 have h2: ∑y,(p y+θ*(p y*ξ y)+bk b*θ^2*(p y*ξ y^2))
   =1+θ* ∑y,p y*ξ y+bk b*θ^2* ∑y,p y*ξ y^2:=by
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,hp1]
 have h3:bk b*θ^2* ∑y,p y*ξ y^2<=bk b*θ^2*v:=
  mul_le_mul_of_nonneg_left hvar (mul_nonneg (QQ QM) (sq_nonneg θ))
 have h4:θ* ∑y,p y*ξ y<=0:=mul_nonpos_of_nonneg_of_nonpos Qo hmean
 linarith[Real.add_one_le_exp (bk b*θ^2*v)]
theorem QaE {σ:Type} [Fintype σ] {K:σ->σ->ℝ} (hK:IsKernel K) (x:σ)
  (ξ:σ->ℝ) (θ v b:ℝ) (Qo:0<=θ) (QM:0<=b) (QO:b<=1)
  (hmean: ∑y,K x y*ξ y<=0) (hvar: ∑y,K x y*ξ y^2<=v)
  (hbd: ∀y,0<K x y->θ*ξ y<=b):
  ∑y,K x y*Real.exp (θ*ξ y)<=Real.exp (bk b*θ^2*v):=
 Qby (K x) ξ (hK.nonneg x) (hK.QE x) θ v b Qo QM QO hmean hvar
  (λ y hy=>hbd y (lt_of_le_of_ne (hK.nonneg x y) (Ne.symm hy)))
section Tail
variable {σ : Type} [Fintype σ]
open Classical in
theorem QdD {K:σ->σ->ℝ} (hK:IsKernel K) (size:σ->ℕ) (h:ℕ) (Z:σ->ℝ)
  (θ c:ℝ) (u:ℕ->ℝ) (Qo:0<=θ) (hu: ∀k,0<=u k)
  (hrow: ∀x,size x<h->(∀y,K x y=if y=x then 1 else 0)\/
   ((∀y,0<K x y->size y=size x+1)/\
    ∑y,K x y*Real.exp (θ*(Z y-Z x))<=Real.exp (u (size x)))):
  ∀(n:ℕ) (x:σ),size x+n<=h->
   Pr K n x (λ y=>c<=Z y)<=
    Real.exp (-θ*(c-Z x)+ ∑k∈Finset.Ico (size x) h,u k):=by
 classical
 have hS0: ∀x,0<= ∑k∈Finset.Ico (size x) h,u k:=
  λ x=>Finset.sum_nonneg λ k _=>hu k
 intro n
 induction n with
 | zero=>
  intro x _;simp only[Pr];split_ifs with hc
  · apply Real.one_le_exp
    have:=hS0 x
    nlinarith
  ·exact(Real.exp_pos _).le
 | succ n ih=>
  intro x hx;have hxh:size x<h:=by omega
  rcases hrow x hxh with hfr | ⟨Q7,hmom⟩
  · have:Pr K (n+1) x (λ y=>c<=Z y)=Pr K n x (λ y=>c<=Z y):=by
     simp only[Pr,hfr,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,
      if_true]
    rw[this];exact ih x (by omega)
  · simp only[Pr]
    set S1:= ∑k∈Finset.Ico (size x+1) h,u k with hS1
    have hsplit: ∑k∈Finset.Ico (size x) h,u k=u (size x)+S1:=by
     rw[hS1,Finset.sum_eq_sum_Ico_succ_bot hxh]
    have e: ∀y,K x y*Pr K n y (λ y=>c<=Z y)
       <=Real.exp (-θ*(c-Z x)+S1)*(K x y*Real.exp (θ*(Z y-Z x))):=by
     intro y
     rcases (hK.nonneg x y).eq_or_lt with h0 | h0
     ·rw[<-h0];simp
     · have hy:=Q7 y h0
       have h1:=mul_le_mul_of_nonneg_left (ih y (by omega)) h0.le
       rw[hy] at h1
       refine h1.trans (le_of_eq ?_)
       have:Real.exp (-θ*(c-Z y)+S1)
         =Real.exp (-θ*(c-Z x)+S1)*Real.exp (θ*(Z y-Z x)):=by
        rw[<-Real.exp_add];congr 1;ring
       rw[this];ring
    calc ∑y,K x y*Pr K n y (λ y=>c<=Z y)
       <= ∑y,Real.exp (-θ*(c-Z x)+S1)*(K x y*Real.exp (θ*(Z y-Z x))):=
          Finset.sum_le_sum λ y _=>e y
     _=Real.exp (-θ*(c-Z x)+S1)* ∑y,K x y*Real.exp (θ*(Z y-Z x)):=by
          rw[Finset.mul_sum]
     _<=Real.exp (-θ*(c-Z x)+S1)*Real.exp (u (size x)):=
          mul_le_mul_of_nonneg_left hmom (Real.exp_pos _).le
     _=_:=by rw[<-Real.exp_add,hsplit];ring_nf
theorem ZA {ι:Type} {K:σ->σ->ℝ} (hK:IsKernel K) (Inv Qk:σ->Prop)
  (size:σ->ℕ) (N0:ℕ) (J:Finset ι) (H:ι->ℕ) (Z:ι->σ->ℝ) (θ c b:ι->ℝ)
  (v:ι->ℕ->ℝ)
  (hInv: ∀x y,Inv x->0<K x y->Inv y)
  (hsize: ∀x y,Inv x->Qk x->size x<N0->0<K x y->size y=size x+1)
  (Qo: ∀q∈J,0<=θ q) (hv: ∀q∈J,∀k,0<=v q k)
  (QM: ∀q∈J,0<=b q) (QO: ∀q∈J,b q<=1)
  (hmean: ∀q∈J,∀x,Inv x->Qk x->size x<N0->size x<H q->
   ∑y,K x y*(Z q y-Z q x)<=0)
  (hvar: ∀q∈J,∀x,Inv x->Qk x->size x<N0->size x<H q->
   ∑y,K x y*(Z q y-Z q x)^2<=v q (size x))
  (hb: ∀q∈J,∀x y,Inv x->Qk x->size x<N0->size x<H q->0<K x y->
   θ q*(Z q y-Z q x)<=b q)
  (hbad: ∀y,Inv y-> ¬Qk y->size y<=N0-> ∃q∈J,H q=size y/\c q<=Z q y)
  (B:σ->Prop) (T0:ℕ) (hT:T0<=N0)
  (hB: ∀y,Inv y->B y-> ¬Qk y\/size y≠T0)
  (n:ℕ) (x0:σ) (hx0:Inv x0) (hn:size x0+n=T0):
  Pr K n x0 B<= ∑q∈J,Real.exp (-θ q*(c q-Z q x0)
   +bk (b q)*θ q^2* ∑k∈Finset.Ico (size x0) (H q),v q k):=by
 classical
 set G:σ->Prop:=λ y=>Inv y/\Qk y/\size y<N0 with hG
 have hK':=ZU hK G
 have hInv': ∀x y,Inv x->0<Qq K G x y->Inv y:=by
  intro x y hx hxy;by_cases h:G x
  ·rw[QB h] at hxy;exact hInv x y hx hxy
  · unfold Qq at hxy
    rw[if_neg h] at hxy
    by_cases hyx:y=x
    ·rw[hyx];exact hx
    ·rw[if_neg hyx] at hxy;exact absurd hxy (lt_irrefl _)
 refine(JF hK Inv Qk size N0 hInv hsize B T0 hT hB n x0 hx0 hn).trans ?_
 set E:ι->ℝ:=λ q=>Real.exp (-θ q*(c q-Z q x0)
   +bk (b q)*θ q^2* ∑k∈Finset.Ico (size x0) (H q),v q k) with hE
 have hstepj: ∀j∈Finset.range (n+1),
   Pr (Qq K G) j x0 (λ y=> ¬Qk y/\size y=size x0+j)
     <= ∑q∈J,if H q=size x0+j then E q else 0:=by
  intro j hj
  have hjn:j<=n:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw[<-Finset.sum_filter]
  calc Pr (Qq K G) j x0 (λ y=> ¬Qk y/\size y=size x0+j)
     <=Pr (Qq K G) j x0
         (λ y=> ∃q∈J.filter (λ q=>H q=size x0+j),c q<=Z q y):=by
        refine QaK hK' Inv hInv' _ _ ?_ j x0 hx0
        intro y hy ⟨hg,hs⟩
        obtain⟨q,hq,hH,hc⟩:=hbad y hy hg (by omega)
        exact⟨q,Finset.mem_filter.mpr ⟨hq,by omega⟩,hc⟩
   _<= ∑q∈J.filter (λ q=>H q=size x0+j),
         Pr (Qq K G) j x0 (λ y=>c q<=Z q y):=
        J5 hK' _ (λ q y=>c q<=Z q y) j x0
   _<=_:=by
        refine Finset.sum_le_sum λ q hq'=> ?_;obtain⟨hq,hHq⟩:=Finset.mem_filter.mp hq'
        have hu: ∀k,0<=bk (b q)*θ q^2*v q k:=λ k=>
         mul_nonneg (mul_nonneg (QQ (QM q hq)) (sq_nonneg _)) (hv q hq k)
        have h1:=QdD hK' size (H q) (Z q) (θ q) (c q)
         (λ k=>bk (b q)*θ q^2*v q k) (Qo q hq) hu ?_ j x0 (by omega)
        · refine h1.trans (le_of_eq ?_)
          rw[hE]
          congr 2
          rw[Finset.mul_sum]
        · intro x hxH
          by_cases hx:G x
          · right
            refine⟨λ y hy=> ?_, ?_⟩
            · rw[QB hx] at hy
              exact hsize x y hx.1 hx.2.1 hx.2.2 hy
            · refine QaE hK' x (λ y=>Z q y-Z q x) (θ q) (v q (size x)) (b q)
               (Qo q hq) (QM q hq) (QO q hq) ?_ ?_ ?_
              ·simp only[QB hx];exact hmean q hq x hx.1 hx.2.1 hx.2.2 hxH
              ·simp only[QB hx];exact hvar q hq x hx.1 hx.2.1 hx.2.2 hxH
              · intro y hy
                rw[QB hx] at hy
                exact hb q hq x y hx.1 hx.2.1 hx.2.2 hxH hy
          · left
            intro y;unfold Qq;rw[if_neg hx]
 refine(Finset.sum_le_sum hstepj).trans ?_
 rw[Finset.sum_comm]
 refine Finset.sum_le_sum λ q _=> ?_
 rw[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
 have hE0:0<=E q:=(Real.exp_pos _).le
 have hc:((Finset.range (n+1)).filter (λ j=>H q=size x0+j)).card<=1:=by
  rw[Finset.card_le_one];intro a ha b hb;have:=(Finset.mem_filter.mp ha).2;have:=(Finset.mem_filter.mp hb).2;omega
 have hc':(((Finset.range (n+1)).filter (λ j=>H q=size x0+j)).card:ℝ)<=1:=by
  exact_mod_cast hc
 nlinarith
end Tail
end Qa.Qb.Freedman
end
section
namespace Qa.Qb.T9G
open Finset Qa.Qb.T9 Qa.Qb.T9Eq
open Qa.Qb.Freedman
section WC
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α -> ℝ} {N : ι -> Finset α} {m : ℝ}
def Zz (𝒯:Finset (Finset α)) (w:Finset α->ℝ) (D ω:ℝ):Prop:= ∀f∈𝒯,w f<=ω/D
def Geo (𝒯:Finset (Finset α)) (kc:ℕ):Prop:=
 ∀e,∀f∈𝒯,(f.filter (λ g=>g≠e/\ ∃f'∈𝒯,e∈f'/\g∈f')).card<=kc
theorem Wl (hS:Qt 𝒯 w N m) {D ω:ℝ} (hW:Zz 𝒯 w D ω) (QF:0<=ω)
  (hD:0<D) {g h:α} (hgh:g≠h):
  ∑f∈𝒯 with(g∈f/\h∈f),w f<=ω/D:=by
 by_cases hex: ∃f0∈𝒯,g∈f0/\h∈f0
 · obtain⟨f0,hf0,hg0,hh0⟩:=hex
   have:𝒯.filter (λ f=>g∈f/\h∈f)={f0}:=by
    ext f;simp only[Finset.mem_filter,Finset.mem_singleton];constructor
    ·rintro⟨hf,hg,hh⟩;exact hS.lin f hf f0 hf0 g h hgh hg hh hg0 hh0
    ·rintro rfl;exact⟨hf0,hg0,hh0⟩
   rw[this,Finset.sum_singleton];exact hW f0 hf0
 · have:𝒯.filter (λ f=>g∈f/\h∈f)=∅:=by
    rw[Finset.filter_eq_empty_iff];intro f hf hc;exact hex ⟨f,hf,hc⟩
   rw[this,Finset.sum_empty];positivity
theorem Qca (hS:Qt 𝒯 w N m) {D ω:ℝ} (hW:Zz 𝒯 w D ω) (QF:0<=ω) (hD:0<D)
  (L S:Finset α) (e:α):
  Dk 𝒯 w L e S<=
   (S.filter (λ g=>g≠e/\ ∃f'∈𝒯,e∈f'/\g∈f')).card*(ω/D):=by
 classical
 have h1:Dk 𝒯 w L e S<= ∑g∈S,∑f∈𝒯 with(e∈f/\f.erase e⊆L),
   w f*(if g∈f.erase e then 1 else 0):=by
  unfold Dk
  rw[Finset.sum_comm]
  refine Finset.sum_le_sum λ f hf=> ?_
  have hw:=hS.w0 f (Finset.mem_filter.mp hf).1
  rw[<-Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hw
  split_ifs with hd
  ·exact Finset.sum_nonneg λ g _=>by split_ifs<;>norm_num
  · rw[Finset.not_disjoint_iff] at hd
    obtain⟨g,hg1,hg2⟩:=hd
    have:=Finset.single_le_sum (f:=λ g=>if g∈f.erase e then(1:ℝ) else 0)
     (λ g _=>by split_ifs<;>norm_num) hg2
    simpa[hg1] using this
 refine h1.trans ?_
 rw[Finset.card_filter,Nat.cast_sum,Finset.sum_mul]
 refine Finset.sum_le_sum λ g _=> ?_
 by_cases hP:g≠e/\ ∃f'∈𝒯,e∈f'/\g∈f'
 · rw[if_pos hP]
   push_cast
   rw[one_mul]
   refine le_trans ?_ (Wl hS hW QF hD (Ne.symm hP.1))
   rw[Finset.sum_filter,Finset.sum_filter]
   refine Finset.sum_le_sum λ f hf=> ?_
   have hw:=hS.w0 f hf
   by_cases c2:e∈f/\g∈f
   · rw[if_pos c2]
     split_ifs<;>simp[hw]
   · rw[if_neg c2]
     by_cases he:e∈f
     · have:g∉f.erase e:=λ hc=>c2 ⟨he,Finset.mem_of_mem_erase hc⟩
       simp[this]
     ·simp[he]
 · rw[if_neg hP]
   push_cast
   rw[zero_mul]
   refine le_of_eq (Finset.sum_eq_zero λ f hf=> ?_)
   obtain⟨hf1,hef,-⟩:=Finset.mem_filter.mp hf
   by_cases hg:g∈f.erase e
   ·exact absurd ⟨Finset.ne_of_mem_erase hg,f,hf1,hef,Finset.mem_of_mem_erase hg⟩ hP
   ·simp[hg]
theorem Qb3 (hS:Qt 𝒯 w N m) {D ω:ℝ} (hW:Zz 𝒯 w D ω) (QF:0<=ω) (hD:0<D)
  (q den:ℝ) (hq:0<=q) (hden:0<den) (L:Finset α) {g h:α} (hgh:g≠h):
  ∑b,QV 𝒯 w q den L b*(if g∈ks (some b)/\h∈ks (some b) then 1 else 0)
    <=q/den*(ω/D):=by
 have hrs:=WO (𝒯:=𝒯) (w:=w) q den L
  (λ ev=>if g∈ks ev/\h∈ks ev then 1 else 0)
 beta_reduce at hrs
 rw[hrs]
 have h2: ∑e∈L,q*(1-Aw 𝒯 w L e/den)
   *(if g∈ks (some (Sum.inr e))/\h∈ks (some (Sum.inr e)) then(1:ℝ) else 0)=0:=by
  refine Finset.sum_eq_zero λ e _=> ?_
  simp only[ks,Finset.mem_singleton]
  rw[if_neg (λ hc=>hgh (hc.1.trans hc.2.symm)),mul_zero]
 rw[h2,add_zero]
 refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hq hden.le)
 refine le_trans ?_ (Wl hS hW QF hD hgh)
 simp_rw [mul_ite,mul_one,mul_zero]
 rw[<-Finset.sum_filter,Finset.filter_filter]
 refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
 · intro f hf
   rw[Finset.mem_filter] at hf⊢
   exact⟨hf.1,hf.2.2⟩
 · intro f hf _
   exact hS.w0 f (Finset.mem_filter.mp hf).1
theorem QaL (hS:Qt 𝒯 w N m) {D ω:ℝ} (hW:Zz 𝒯 w D ω) (QF:0<=ω) (hD:0<D)
  (q den:ℝ) (hq:0<=q) (hden:0<den) (L:Finset α)
  (hA: ∀e∈L,Aw 𝒯 w L e<=den) (hL:q*L.card<=1):
  OneStep 𝒯 L q (q/den*(ω/D)) (pe 𝒯 w q den L):=by
 have h:=Jo hS q den hq hden L hA hL
 refine⟨h.nonneg,h.QE,h.Jl, ?_,h.supp,h.tks⟩
 intro g h' hgh
 rw[Ww]
 simp only[ks,Finset.notMem_empty,false_and,if_false,mul_zero,zero_add]
 exact Qb3 hS hW QF hD q den hq hden L hgh
end WC
section Qcw
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α -> ℝ} {N : ι -> Finset α} {m : ℝ}
variable {L : Finset α} {q ε : ℝ} {p : Ev α -> ℝ}
omit [Fintype ι] in
lemma JB {ε':Type} [Fintype ε'] (p F G:ε'->ℝ) (hp: ∀e,0<=p e)
  (h: ∀e,p e≠0->F e<=G e): ∑e,p e*F e<= ∑e,p e*G e:=by
 refine Finset.sum_le_sum λ e _=> ?_
 by_cases he:p e=0
 ·rw[he,zero_mul,zero_mul]
 ·exact mul_le_mul_of_nonneg_left (h e he) (hp e)
set_option maxHeartbeats 1600000 in
theorem Qbb (hS:Qt 𝒯 w N m) (hp:OneStep 𝒯 L q ε p) (e:α)
  (s σ D ℓ c ρ V0 M0:ℝ) (hq0:0<q) (hq1:q<=1/2) (hs0:0<s) (hs1:s<=1)
  (hD:0<D) (hDs:1<=D*s^2)
  (hA:Aw 𝒯 w L e<=(1+ρ)*s^2) (Zg:0<=ρ) (ZR:ρ<=1)
  (hε:ε*Aw 𝒯 w L e<=c*q/D) (hc:2*q*D<=c)
  (hloss: ∀ev,p ev≠0->Dk 𝒯 w L e (ks ev)<=ℓ/D) (Jy:0<=ℓ)
  (hV:2*ℓ*(1+ρ)+16*q*D+32*q*c+4*q*c^2<=(1-q)^4*V0)
  (hM:ℓ+4*q*D+2*q*c<=(1-q)^2*M0)
  (hσ:σ=1\/σ= -1) (ξ:Ev α->ℝ)
  (hξ: ∀ev,ξ ev=(σ*(Aw 𝒯 w (L\ks ev) e/((1-q)*s)^2-1)
    -c/(D*((1-q)*s)^2))-(σ*(Aw 𝒯 w L e/s^2-1)-c/(D*s^2))):
  ∑ev,p ev*ξ ev<=0/\ ∑ev,p ev*ξ ev^2<=V0*q/(D*s^2)/\
  ∀ev,p ev≠0-> |ξ ev| <=M0/(D*s^2):=by
 have h1q:0<1-q:=by linarith
 have hc0:0<=c:=by linarith[mul_pos hq0 hD]
 set A:=Aw 𝒯 w L e with hAdef
 have hA0:0<=A:=Qcf hS.w0 L e
 have hs2:0<s^2:=by positivity
 have hs21:s^2<=1:=pow_le_one₀ hs0.le hs1
 have hA2:A<=2*s^2:=by linarith[mul_le_mul_of_nonneg_right ZR hs2.le]
 set r:=2*q-q^2 with hr
 have hr1:q<=r:=by rw[hr];linarith[mul_le_mul_of_nonneg_left hq1 hq0.le]
 have hr2:r<=2*q:=by rw[hr];linarith[sq_nonneg q]
 have hr0:0<=r:=by linarith
 set c1:=1/((1-q)^2*s^2) with hc1
 have hc10:0<c1:=by rw[hc1];positivity
 set κ0:=c*r/D with QJ
 have hκ00:0<=κ0:=by rw[QJ];positivity
 have hκ0le:κ0<=2*c*q/D:=by
  rw[QJ,div_le_div_iff_of_pos_right hD];linarith[mul_nonneg hc0 (sq_nonneg q)]
 set Y:Ev α->ℝ:=λ ev=>Dk 𝒯 w L e (ks ev) with hY
 have hY0: ∀ev,0<=Y ev:=λ ev=>Qbw hS.w0 L (ks ev) e
 have hξ': ∀ev,ξ ev=c1*(σ*(A*r-Y ev)-κ0):=by
  intro ev;rw[hξ ev,Qam,hc1,hr,QJ];field_simp;ring
 obtain⟨hED1,hED2⟩:=QbO hS hp e
 have hEY: ∑ev,p ev*Y ev<=2*q*A:=hED2
 have hEY0:0<= ∑ev,p ev*Y ev:=
  Finset.sum_nonneg λ ev _=>mul_nonneg (hp.nonneg ev) (hY0 ev)
 have hsum: ∀(κ:ℝ) (F:Ev α->ℝ),∑ev,p ev*(κ+F ev)=κ+ ∑ev,p ev*F ev:=by
  intro κ F;simp_rw [mul_add];rw[Finset.sum_add_distrib,<-Finset.sum_mul,hp.QE,one_mul]
 refine⟨?_, ?_, ?_⟩
 ·
  have e1: ∑ev,p ev*ξ ev=c1*(σ*(A*r- ∑ev,p ev*Y ev)-κ0):=by
   have: ∀ev,p ev*ξ ev=c1*(p ev*((σ*A*r-κ0)+(-σ)*Y ev)):=by
    intro ev;rw[hξ' ev];ring
   simp_rw [this];rw[<-Finset.mul_sum,hsum];simp_rw [mul_comm (-σ) _,<-mul_assoc];rw[<-Finset.sum_mul];ring
  rw[e1];refine mul_nonpos_of_nonneg_of_nonpos hc10.le ?_
  have hqr:c*q/D<=κ0:=by
   rw[QJ,div_le_div_iff_of_pos_right hD];linarith[mul_le_mul_of_nonneg_left hr1 hc0]
  rcases hσ with h | h<;>rw[h]
  · have h1:A*r- ∑ev,p ev*Y ev<=ε*A:=by
     have:A*r=2*q*A-q^2*A:=by rw[hr];ring
     have:0<=q^2*A:=mul_nonneg (sq_nonneg q) hA0;linarith[hED1]
    linarith
  · have h1: -1*(A*r- ∑ev,p ev*Y ev)<=q^2*A:=by
     have:A*r=2*q*A-q^2*A:=by rw[hr];ring
     linarith
    have h2:q^2*A<=2*q^2:=by linarith[mul_le_mul_of_nonneg_left hA2 (sq_nonneg q),mul_le_mul_of_nonneg_left hs21 (sq_nonneg q)]
    have h3:2*q^2<=c*q/D:=by
     rw[le_div_iff₀ hD];linarith[mul_le_mul_of_nonneg_left hc hq0.le]
    linarith
 ·
  have hpt: ∀ev,p ev≠0->ξ ev^2<=c1^2*(A^2*r^2+2*κ0*A*r+κ0^2
    +(ℓ/D+2*κ0)*Y ev):=by
   intro ev hev
   have hl:=hloss ev hev
   have hy:=hY0 ev
   rw[hξ' ev,mul_pow]
   refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
   have hYY:Y ev^2<=ℓ/D*Y ev:=by
    have:=mul_le_mul_of_nonneg_right hl hy;linarith
   have hAr:0<=A*r:=mul_nonneg hA0 hr0
   rcases hσ with h | h<;>rw[h]<;>linarith[mul_nonneg hAr hy,mul_nonneg hκ00 hy,
    mul_nonneg hκ00 hAr]
  refine(JB p _ _ hp.nonneg hpt).trans ?_
  have e1: ∑ev,p ev*(c1^2*(A^2*r^2+2*κ0*A*r+κ0^2
    +(ℓ/D+2*κ0)*Y ev))=c1^2*((A^2*r^2+2*κ0*A*r+κ0^2)
    +(ℓ/D+2*κ0)* ∑ev,p ev*Y ev):=by
   have: ∀ev,p ev*(c1^2*(A^2*r^2+2*κ0*A*r+κ0^2
     +(ℓ/D+2*κ0)*Y ev))=c1^2*(p ev*((A^2*r^2+2*κ0*A*r
     +κ0^2)+(ℓ/D+2*κ0)*Y ev)):=λ ev=>by ring
   simp_rw [this]
   rw[<-Finset.mul_sum,hsum]
   congr 2
   rw[Finset.mul_sum]
   exact Finset.sum_congr rfl λ ev _=>by ring
  rw[e1];have hℓD:0<=ℓ/D+2*κ0:=by positivity
  have h2:(A^2*r^2+2*κ0*A*r+κ0^2)+(ℓ/D+2*κ0)* ∑ev,p ev*Y ev
     <=(A^2*r^2+2*κ0*A*r+κ0^2)+(ℓ/D+2*κ0)*(2*q*A):=
   by linarith[mul_le_mul_of_nonneg_left hEY hℓD]
  set B:=q*s^2/D with hB;have hB0:0<B:=by rw[hB];positivity
  have t1:A^2*r^2<=B*(16*q*D):=by
   have:A^2*r^2<=(2*s^2)^2*(2*q)^2:=
    mul_le_mul (pow_le_pow_left₀ hA0 hA2 2) (pow_le_pow_left₀ hr0 hr2 2) (by positivity)
     (by positivity)
   have e:B*(16*q*D)=16*q^2*s^2:=by rw[hB];field_simp
   rw[e];have:s^4<=s^2:=by linarith[mul_le_mul_of_nonneg_left hs21 hs2.le]
   linarith[mul_le_mul_of_nonneg_left this (sq_nonneg q)]
  have t2:ℓ/D*(2*q*A)<=B*(2*ℓ*(1+ρ)):=by
   have e:B*(2*ℓ*(1+ρ))=ℓ/D*(2*q*((1+ρ)*s^2)):=by
    rw[hB];field_simp
   rw[e];exact mul_le_mul_of_nonneg_left (by linarith[mul_le_mul_of_nonneg_left hA hq0.le]) (by positivity)
  have t3:2*κ0*A*r+2*κ0*(2*q*A)<=B*(32*q*c):=by
   have h1:2*κ0*A*r+2*κ0*(2*q*A)<=2*κ0*A*(4*q):=by
    have:=mul_nonneg hκ00 hA0;linarith[mul_nonneg (sq_nonneg q) this]
   have h2:2*κ0*A*(4*q)<=2*(2*c*q/D)*(2*s^2)*(4*q):=by
    have:=mul_le_mul hκ0le hA2 hA0 (by positivity)
    linarith[mul_le_mul_of_nonneg_right this hq0.le]
   have e:B*(32*q*c)=2*(2*c*q/D)*(2*s^2)*(4*q):=by
    rw[hB];field_simp;ring
   linarith
  have t4:κ0^2<=B*(4*q*c^2):=by
   have h1:κ0^2<=(2*c*q/D)^2:=pow_le_pow_left₀ hκ00 hκ0le 2
   have e:B*(4*q*c^2)*(D*s^2)=(2*c*q/D)^2*D^2*s^4:=by
    rw[hB];field_simp;ring
   have h2:(2*c*q/D)^2<=B*(4*q*c^2):=by
    have h3:(2*c*q/D)^2*1<=(2*c*q/D)^2*(D*s^2):=
     mul_le_mul_of_nonneg_left hDs (sq_nonneg _)
    have h4:(2*c*q/D)^2*(D*s^2)=B*(4*q*c^2):=by
     rw[hB];field_simp;ring
    linarith
   linarith
  have hsumB:(A^2*r^2+2*κ0*A*r+κ0^2)+(ℓ/D+2*κ0)*(2*q*A)
     <=B*((1-q)^4*V0):=by
   have:B*(16*q*D)+B*(2*ℓ*(1+ρ))+B*(32*q*c)+B*(4*q*c^2)
      <=B*((1-q)^4*V0):=by
    have:=mul_le_mul_of_nonneg_left hV hB0.le
    linarith
   linarith
  have hfin:c1^2*(B*((1-q)^4*V0))=V0*q/(D*s^2):=by
   rw[hc1,hB];field_simp
  calc c1^2*((A^2*r^2+2*κ0*A*r+κ0^2)
        +(ℓ/D+2*κ0)* ∑ev,p ev*Y ev)
     <=c1^2*(B*((1-q)^4*V0)):=
        mul_le_mul_of_nonneg_left (h2.trans hsumB) (sq_nonneg _)
   _=V0*q/(D*s^2):=hfin
 ·
  intro ev hev;have hl:=hloss ev hev;have hy:=hY0 ev;rw[hξ' ev,abs_mul,abs_of_pos hc10]
  have hu: |σ*(A*r-Y ev)-κ0| <=4*q*s^2+ℓ/D+2*c*q/D:=by
   have hAr:A*r<=4*q*s^2:=by linarith[mul_nonneg (sq_nonneg q) hA0,mul_le_mul_of_nonneg_left hA2 hq0.le]
   have hAr0:0<=A*r:=mul_nonneg hA0 hr0;rw[abs_le];rcases hσ with h | h<;>rw[h]<;>constructor<;>linarith
  have e:c1*(4*q*s^2+ℓ/D+2*c*q/D)
    =(4*q*s^2*D+ℓ+2*c*q)/((1-q)^2*(D*s^2)):=by
   rw[hc1];field_simp
  calc c1* |σ*(A*r-Y ev)-κ0| <=c1*(4*q*s^2+ℓ/D+2*c*q/D):=
        mul_le_mul_of_nonneg_left hu hc10.le
   _=(4*q*s^2*D+ℓ+2*c*q)/((1-q)^2*(D*s^2)):=e
   _<=((1-q)^2*M0)/((1-q)^2*(D*s^2)):=by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have:4*q*s^2*D<=4*q*D:=by
         have:=mul_le_mul_of_nonneg_left hs21 (by positivity:(0:ℝ)<=4*q*D)
         linarith
        linarith
   _=M0/(D*s^2):=by
        field_simp
end Qcw
section Qeb
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α -> ℝ} {N : ι -> Finset α} {m : ℝ}
variable {L : Finset α} {q ε : ℝ} {p : Ev α -> ℝ}
theorem Qc4 (hS:Qt 𝒯 w N m) (hp:OneStep 𝒯 L q ε p) (v:ι) (W:Finset α) (i a:ℝ)
  (hq:q=1/(16*m^2)) (hm7:7<=m) (Qy:0<a) (ha1:a<=1)
  (hdisc: ∑ev,p ev*((dk ev∩N v).card:ℝ)<=10*q*a*m)
  (ξ:Ev α->ℝ)
  (hξ: ∀ev,ξ ev=(((N v∩(W∪dk ev)).card:ℝ)/m-10*q*a*(i+1))
    -(((N v∩W).card:ℝ)/m-10*q*a*i)):
  ∑ev,p ev*ξ ev<=0/\ ∑ev,p ev*ξ ev^2<=11*q*a/m/\
  ∀ev,p ev≠0->ξ ev<=1/m:=by
 have hm0:0< m:=by linarith
 have hq0:0<q:=by rw[hq];positivity
 obtain⟨hmean,-,-⟩:=QdM hS hp v W i a hq Qy ha1 hdisc ξ hξ
 set Kd:Ev α->ℝ:=λ ev=>((dk ev∩N v).card:ℝ) with hKd
 have hKd0: ∀ev,0<=Kd ev:=λ ev=>Nat.cast_nonneg _
 have hKd1: ∀ev,Kd ev<=1:=by
  intro ev;have h1:(dk ev∩N v).card<=(dk ev).card:=Finset.card_le_card Finset.inter_subset_left
  have h2:(dk ev).card<=1:=by
   rcases ev with _ | (f | e)<;>simp[dk]
  show ((dk ev∩N v).card:ℝ)<=1;exact_mod_cast h1.trans h2
 set X:Ev α->ℝ:=λ ev=>((N v∩(W∪dk ev)).card:ℝ)/m-((N v∩W).card:ℝ)/m
  with hX
 have hX0: ∀ev,0<=X ev:=by
  intro ev
  have:(N v∩W).card<=(N v∩(W∪dk ev)).card:=Finset.card_le_card (by
   intro x hx;simp only[Finset.mem_inter,Finset.mem_union] at hx⊢;tauto)
  have:((N v∩W).card:ℝ)<=(N v∩(W∪dk ev)).card:=by exact_mod_cast this
  rw[hX];rw[sub_nonneg];exact div_le_div_of_nonneg_right this hm0.le
 have hXK: ∀ev,X ev<=Kd ev/m:=by
  intro ev
  have h1:(N v∩(W∪dk ev)).card<=((N v∩W)∪(dk ev∩N v)).card:=
   Finset.card_le_card (by
    intro x hx;simp only[Finset.mem_inter,Finset.mem_union] at hx⊢;tauto)
  have h2:=Finset.card_union_le (N v∩W) (dk ev∩N v)
  have h3:((N v∩(W∪dk ev)).card:ℝ)<=((N v∩W).card:ℝ)+Kd ev:=by
   show ((N v∩(W∪dk ev)).card:ℝ)<=((N v∩W).card:ℝ)+((dk ev∩N v).card:ℝ);exact_mod_cast h1.trans h2
  show ((N v∩(W∪dk ev)).card:ℝ)/m-((N v∩W).card:ℝ)/m<=Kd ev/m;rw[<-sub_div];exact div_le_div_of_nonneg_right (by linarith) hm0.le
 have hξX: ∀ev,ξ ev=X ev-10*q*a:=by intro ev;rw[hξ ev,hX];ring
 have h10:10*q*a<=1/m:=by
  rw[hq,le_div_iff₀ hm0];have:10*(1/(16*m^2))*a*m=10*a/(16*m):=by field_simp
  rw[this,div_le_one (by positivity)];linarith
 refine⟨hmean, ?_,λ ev _=> ?_⟩
 · have hpt: ∀ev,ξ ev^2<=Kd ev/m^2+(10*q*a)^2:=by
    intro ev;rw[hξX ev];have h1:=hX0 ev;have h2:=hXK ev
    have h3:X ev^2<=Kd ev/m^2:=by
     have:X ev^2<=(Kd ev/m)^2:=pow_le_pow_left₀ h1 h2 2
     have h4:(Kd ev/m)^2<=Kd ev/m^2:=by
      rw[div_pow];apply div_le_div_of_nonneg_right _ (by positivity)
      linarith[mul_le_mul_of_nonneg_left (hKd1 ev) (hKd0 ev)]
     linarith
    have h5:0<=10*q*a:=by positivity
    linarith[mul_nonneg h1 h5]
   calc ∑ev,p ev*ξ ev^2<= ∑ev,p ev*(Kd ev/m^2+(10*q*a)^2):=
         Finset.sum_le_sum λ ev _=>mul_le_mul_of_nonneg_left (hpt ev) (hp.nonneg ev)
    _=(1/m^2)* ∑ev,p ev*Kd ev+(10*q*a)^2:=by
         rw[add_comm,<-Z2 hp ((10*q*a)^2) (1/m^2) Kd];exact Finset.sum_congr rfl λ ev _=>by ring
    _<=(1/m^2)*(10*q*a*m)+(10*q*a)^2:=by
         gcongr
    _<=11*q*a/m:=by
         have e1:(1/m^2)*(10*q*a*m)=10*q*a/m:=by field_simp
         have e2:(10*q*a)^2<=q*a/m:=by
          have h100:100*q<=1/m:=by
           rw[hq,le_div_iff₀ hm0];have:100*(1/(16*m^2))*m=100/(16*m):=by field_simp
           rw[this,div_le_one (by positivity)];linarith
          have h3:100*q*a<=1/m:=by linarith[mul_le_mul_of_nonneg_left ha1 (by linarith:(0:ℝ)<=100*q)]
          have:(10*q*a)^2=(q*a)*(100*q*a):=by ring
          rw[this,show q*a/m=(q*a)*(1/m) by ring]
          exact mul_le_mul_of_nonneg_left h3 (by positivity)
         rw[e1];have:10*q*a/m+q*a/m=11*q*a/m:=by ring
         linarith
 · rw[hξX ev]
   have:=hXK ev
   have h1:Kd ev/m<=1/m:=div_le_div_of_nonneg_right (hKd1 ev) hm0.le
   have h5:0<=10*q*a:=by positivity
   linarith
end Qeb
section Chain
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α -> ℝ} {N : ι -> Finset α} {D q a : ℝ} {T : ℕ}
def WC (𝒯:Finset (Finset α)) (w:Finset α->ℝ) (D ℓ:ℝ):Prop:=
 ∀(L:Finset α) (e:α) (S:Finset α),(S∈𝒯\/S.card<=1)->Dk 𝒯 w L e S<=ℓ/D
theorem QaM {m:ℝ} (hS:Qt 𝒯 w N m) {ω:ℝ} (hW:Zz 𝒯 w D ω) (QF:0<=ω)
  (hD:0<D) {kc:ℕ} (hG:Geo 𝒯 kc) (hkc:1<=kc):WC 𝒯 w D (kc*ω):=by
 classical
 intro L e S hSc
 refine(Qca hS hW QF hD L S e).trans ?_
 have hc:(S.filter (λ g=>g≠e/\ ∃f'∈𝒯,e∈f'/\g∈f')).card<=kc:=by
  rcases hSc with h | h
  ·exact hG e _ h
  ·exact(Finset.card_filter_le _ _).trans (h.trans hkc)
 have hc':((S.filter (λ g=>g≠e/\ ∃f'∈𝒯,e∈f'/\g∈f')).card:ℝ)<=kc:=by
  exact_mod_cast hc
 have:(0:ℝ)<=ω/D:=by positivity
 calc _<=(kc:ℝ)*(ω/D):=mul_le_mul_of_nonneg_right hc' this
  _=kc*ω/D:=by ring
structure Zy (D q a:ℝ) (T:ℕ) (ω ℓ ρ c V0 M0 b0 δ:ℝ):Prop where
 QF:0<=ω
 Jy:0<=ℓ
 Zg:0<=ρ
 ZR:ρ<=1
 Qba:a<=ρ*sq q T
 QeK:ω<=c
 hcq:2*q*D<=c
 hV:2*ℓ*(1+ρ)+16*q*D+32*q*c+4*q*c^2<=(1-q)^4*V0
 hM:ℓ+4*q*D+2*q*c<=(1-q)^2*M0
 QM:0<=b0
 QO:b0<=1
 hbM:(1-δ)*M0*ρ<=bk b0*V0*b0
 Zh:0<=δ
 ZF:δ<=1
 QD:c<=δ*(a*sq q T*D)
theorem geom_sum (q:ℝ) (hq0:0<=q) (hq1:q<=1/2) (j:ℕ):
  ∑k∈Finset.range j,q/sq q k^2<=1/(2*sq q j^2):=by
 have h1q:0<1-q:=by linarith
 induction j with
 | zero=>simp only[Finset.range_zero,Finset.sum_empty];positivity
 | succ j ih=>
  rw[Finset.sum_range_succ];have hs:0<sq q j:=pow_pos h1q j;rw[Zx]
  have key:1/(2*sq q j^2)+q/sq q j^2<=1/(2*((1-q)*sq q j)^2):=by
   rw[div_add_div _ _ (by positivity) (by positivity),div_le_div_iff₀ (by positivity)
    (by positivity)]
   have h3:(1+2*q)*(1-q)^2<=1:=by linarith[mul_nonneg (sq_nonneg q) (by linarith:(0:ℝ)<=1-2*q),sq_nonneg q]
   have h4:0<sq q j^2:=by positivity
   have e1:(1*sq q j^2+2*sq q j^2*q)*(2*((1-q)*sq q j)^2)
     =((1+2*q)*(1-q)^2)*(2*sq q j^2*sq q j^2):=by ring
   have e2:1*(2*sq q j^2*sq q j^2)=1*(2*sq q j^2*sq q j^2):=rfl;rw[e1];have h5:0<2*sq q j^2*sq q j^2:=by positivity
   linarith[mul_le_mul_of_nonneg_right h3 h5.le]
  linarith
noncomputable def ZG (𝒯:Finset (Finset α)) (w:Finset α->ℝ) (D q c:ℝ) (T:ℕ) (e:α)
  (b:Bool) (x:St α T):ℝ:=
 Wf b*(Aw 𝒯 w x.1 e/sq q (ck x)^2-1)-c/(D*sq q (ck x)^2)
theorem Qdy (hS:Qt 𝒯 w N D) (hP:ZC D q a T) {ω ℓ ρ c V0 M0 b0 δ:ℝ}
  (hW:Zz 𝒯 w D ω) (hl:WC 𝒯 w D ℓ) (hC:Zy D q a T ω ℓ ρ c V0 M0 b0 δ)
  (x:St α T) (hG:GoodS 𝒯 w N D q a T x) (hT:ck x<T) (e:α) (b:Bool):
  ∑ev,pS 𝒯 w q a T x ev*(ZG 𝒯 w D q c T e b (nx T x ev)-ZG 𝒯 w D q c T e b x)<=0/\
  ∑ev,pS 𝒯 w q a T x ev*(ZG 𝒯 w D q c T e b (nx T x ev)-ZG 𝒯 w D q c T e b x)^2
    <=V0*q/(D*sq q (ck x)^2)/\
  ∀ev,pS 𝒯 w q a T x ev≠0->
   |ZG 𝒯 w D q c T e b (nx T x ev)-ZG 𝒯 w D q c T e b x| <=M0/(D*sq q (ck x)^2):=by
 have hm:=hS.hm
 have hD0:0<D:=by linarith
 obtain⟨hq0,hq16,-⟩:=Z6 hm hP
 obtain⟨hs0,hs1,has,-,hms,-,hsT⟩:=Zd hm hP hT.le
 set s:=sq q (ck x) with hs
 set den:=s^2+a*s with hden
 have Qy:=hP.Qy
 have hden0:0<den:=by positivity
 have hA: ∀e,Aw 𝒯 w x.1 e<=den:=λ e=>by
  have:=(abs_le.mp (hG.1 e)).2;rw[hden];linarith
 have hL:q*x.1.card<=1:=by
  have h1:(x.1.card:ℝ)<=Fintype.card α:=by exact_mod_cast Finset.card_le_univ x.1
  have h2:=hS.Qbd;rw[hP.hq] at hq0⊢;have:(1/(16*D^2))*(8*D^2)=1/2:=by field_simp;norm_num
  linarith[mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity:(0:ℝ)<=1/(16*D^2))]
 have hos:=QaL hS hW hC.QF hD0 q den hq0.le hden0 x.1 (λ e _=>hA e) hL
 have haρs:a<=ρ*s:=hC.Qba.trans (mul_le_mul_of_nonneg_left hsT hC.Zg)
 refine Qbb hS hos e s (Wf b) D ℓ c ρ V0 M0 hq0 (by linarith) hs0 hs1 hD0
  (by linarith) ?_ hC.Zg hC.ZR ?_ hC.hcq ?_ hC.Jy hC.hV hC.hM (Qb0 b) _
  (λ ev=>by simp only[ZG,Q2 hT,Zx];rfl)
 · have:=hA e
   have:a*s<=ρ*s*s:=mul_le_mul_of_nonneg_right haρs hs0.le
   rw[hden] at*
   linarith
 · have h1:q/den*(ω/D)*Aw 𝒯 w x.1 e<=q/den*(ω/D)*den:=
    mul_le_mul_of_nonneg_left (hA e) (by have:=hC.QF;positivity)
   have h2:q/den*(ω/D)*den=q*ω/D:=by field_simp
   have h3:q*ω/D<=c*q/D:=by
    rw[div_le_div_iff_of_pos_right hD0];linarith[mul_le_mul_of_nonneg_left hC.QeK hq0.le]
   linarith
 · intro ev hev
   exact hl x.1 e (ks ev) (hos.supp ev hev).2
theorem QdW (hS:Qt 𝒯 w N D) (hP:ZC D q a T) (x:St α T)
  (hG:GoodS 𝒯 w N D q a T x) (hT:ck x<T) (v:ι):
  ∑ev,pS 𝒯 w q a T x ev*(ZW N D q a T v (nx T x ev)-ZW N D q a T v x)<=0/\
  ∑ev,pS 𝒯 w q a T x ev*(ZW N D q a T v (nx T x ev)-ZW N D q a T v x)^2
    <=11*q*a/D/\
  ∀ev,pS 𝒯 w q a T x ev≠0->ZW N D q a T v (nx T x ev)-ZW N D q a T v x<=1/D:=by
 obtain⟨hos,-,-,hd⟩:=Zp hS hP x hG hT
 obtain⟨-,hs1,has,hmas,-,ha1,-⟩:=Zd hS.hm hP hT.le
 have hD7:7<=D:=by
  have h1:D*a*sq q (ck x)<=D:=by
   have hD0:0<=D:=by linarith[hS.hm]
   have:a*sq q (ck x)<=1:=by linarith[mul_le_mul_of_nonneg_left hs1 hP.Qy.le]
   linarith[mul_le_mul_of_nonneg_left this hD0]
  linarith
 exact Qc4 hS hos v x.2.1 (ck x:ℝ) a hP.hq hD7 hP.Qy ha1 (hd v) _
  (λ ev=>by simp only[ZW,Q2 hT];push_cast;rfl)
end Chain
section Qes
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α -> ℝ} {N : ι -> Finset α} {D q a : ℝ} {T : ℕ}
noncomputable def ZH (𝒯:Finset (Finset α)) (w:Finset α->ℝ) (N:ι->Finset α)
  (D q a c:ℝ) (T:ℕ):Kind α ι->St α T->ℝ
 | Sum.inl (e,b)=>ZG 𝒯 w D q c T e b
 | Sum.inr (Sum.inl v)=>ZY N D q T v
 | Sum.inr (Sum.inr v)=>ZW N D q a T v
noncomputable def θG (D q a Λ δ b0 V0:ℝ):Kind α ι->ℕ->ℝ
 | Sum.inl _,j=>(1-δ)*a*D*sq q j/(bk b0*V0)
 | Sum.inr (Sum.inl _),j=>D*sq q j/(240*Λ)
 | Sum.inr (Sum.inr _),_=>D/(44*Λ)
noncomputable def cG (D q a c:ℝ):Kind α ι->ℕ->ℝ
 | Sum.inl _,j=>a/sq q j-c/(D*sq q j^2)
 | Sum.inr (Sum.inl _),_=>5
 | Sum.inr (Sum.inr _),_=>a/2
noncomputable def bG (Λ b0:ℝ):Kind α ι->ℝ
 | Sum.inl _=>b0
 | Sum.inr (Sum.inl _)=>1/(40*Λ)
 | Sum.inr (Sum.inr _)=>1/(44*Λ)
noncomputable def vG (D q a V0:ℝ):Kind α ι->ℕ->ℕ->ℝ
 | Sum.inl _,_,k=>V0*q/(D*sq q k^2)
 | Sum.inr (Sum.inl _),j,_=>120*q/(D*sq q j)
 | Sum.inr (Sum.inr _),_,_=>11*q*a/D
noncomputable def XG (D q a Λ δ b0 V0:ℝ) (T:ℕ):Kind α ι->ℝ
 | Sum.inl _=>(1-δ)^2*a^2*D/(2*bk b0*V0)
 | Sum.inr (Sum.inl _)=>D*sq q T/(480*Λ)
 | Sum.inr (Sum.inr _)=>a*D/(176*Λ)
theorem QbC {ω ℓ ρ c V0 M0 b0 δ:ℝ} (hD:0<D) (hq:0<q) (hq1:q<1)
  (hC:Zy D q a T ω ℓ ρ c V0 M0 b0 δ):0<V0:=by
 have h1:0<2*q*D:=by positivity
 have hc:0<c:=lt_of_lt_of_le h1 hC.hcq
 have h2:0<2*ℓ*(1+ρ)+16*q*D+32*q*c+4*q*c^2:=by
  have:=hC.Jy;have:=hC.Zg;positivity
 have h3:=hC.hV
 have h4:0<(1-q)^4:=by have:0<1-q:=by linarith
                       positivity
 by_contra h
 push Not at h
 linarith[mul_le_mul_of_nonneg_left h h4.le]
theorem Wp (hS:Qt 𝒯 w N D) (hP:ZC D q a T) {ω ℓ ρ c V0 M0 b0 δ:ℝ}
  (hW:Zz 𝒯 w D ω) (hl:WC 𝒯 w D ℓ) (hC:Zy D q a T ω ℓ ρ c V0 M0 b0 δ)
  (Λ:ℝ) (hΛ1:1<=Λ)
  (x:St α T) (hG:GoodS 𝒯 w N D q a T x) (hT:ck x<T) (k:Kind α ι) (j:ℕ)
  (hij:ck x<j) (hjT:j<=T):
  ∑ev,pS 𝒯 w q a T x ev*(ZH 𝒯 w N D q a c T k (nx T x ev)-ZH 𝒯 w N D q a c T k x)
    <=0/\
  ∑ev,pS 𝒯 w q a T x ev*(ZH 𝒯 w N D q a c T k (nx T x ev)-ZH 𝒯 w N D q a c T k x)^2
    <=vG D q a V0 k j (ck x)/\
  ∀ev,pS 𝒯 w q a T x ev≠0->
   θG D q a Λ δ b0 V0 k j*(ZH 𝒯 w N D q a c T k (nx T x ev)-ZH 𝒯 w N D q a c T k x)
     <=bG Λ b0 k:=by
 have hm:=hS.hm
 have hD0:0<D:=by linarith
 obtain⟨hq0,hq16,-⟩:=Z6 hm hP
 obtain⟨hsi0,-,-,-,-,-,-⟩:=Zd hm hP hT.le
 obtain⟨hsj0,hsj1,hasj,-,-,-,hsTj⟩:=Zd hm hP hjT
 have hji:sq q j<=sq q (ck x):=
  pow_le_pow_of_le_one (by linarith) (by linarith) hij.le
 have hΛ0:0<Λ:=by linarith
 rcases k with⟨e,b⟩ | v | v
 · obtain⟨h1,h2,h3⟩:=Qdy hS hP hW hl hC x hG hT e b
   have hV0:=QbC hD0 hq0 (by linarith) hC
   have hbk:0<bk b0:=lt_of_lt_of_le (by norm_num) (Jz hC.QM)
   have hθ0:0<=(1-δ)*a*D*sq q j/(bk b0*V0):=by
    have:=hC.ZF;have:=hP.Qy;apply div_nonneg _ (by positivity)
    have:0<=1-δ:=by linarith
    positivity
   refine⟨h1,h2,λ ev hev=> ?_⟩
   show (1-δ)*a*D*sq q j/(bk b0*V0)*_<=b0
   have hM: |ZG 𝒯 w D q c T e b (nx T x ev)-ZG 𝒯 w D q c T e b x|
      <=M0/(D*sq q j^2):=by
    refine(h3 ev hev).trans ?_
    have hM0:0<=M0:=by
     have h:=hC.hM
     have:0<=ℓ+4*q*D+2*q*c:=by
      have:=hC.Jy;have:0<=c:=le_trans (by positivity) hC.hcq;positivity
     have h1q:0<(1-q)^2:=by have:0<1-q:=by linarith
                            positivity
     by_contra hh;push Not at hh;linarith[mul_lt_mul_of_pos_left hh h1q]
    apply div_le_div_of_nonneg_left hM0 (by positivity)
    have:sq q j^2<=sq q (ck x)^2:=pow_le_pow_left₀ hsj0.le hji 2
    linarith[mul_le_mul_of_nonneg_left this hD0.le]
   refine(le_abs_self _).trans ?_
   rw[abs_mul,abs_of_nonneg hθ0]
   refine(mul_le_mul_of_nonneg_left hM hθ0).trans ?_
   have e1:(1-δ)*a*D*sq q j/(bk b0*V0)*(M0/(D*sq q j^2))
     =(1-δ)*M0*(a/sq q j)/(bk b0*V0):=by
    field_simp
   rw[e1,div_le_iff₀ (by positivity)]
   have Qba:a/sq q j<=ρ:=by
    rw[div_le_iff₀ hsj0];exact hC.Qba.trans (mul_le_mul_of_nonneg_left hsTj hC.Zg)
   have h1δ:0<=1-δ:=by linarith[hC.ZF]
   have hM0':0<=M0:=by
    have h:=hC.hM
    have:0<=ℓ+4*q*D+2*q*c:=by
     have:=hC.Jy;have:0<=c:=le_trans (by positivity) hC.hcq;positivity
    have h1q:0<(1-q)^2:=by have:0<1-q:=by linarith
                           positivity
    by_contra hh;push Not at hh;linarith[mul_lt_mul_of_pos_left hh h1q]
   have hM0:0<=(1-δ)*M0:=mul_nonneg h1δ hM0'
   have:=mul_le_mul_of_nonneg_left Qba hM0
   linarith[hC.hbM]
 · obtain⟨h1,h2,h3⟩:=Qel hS hP x hG hT v
   refine⟨h1,h2.trans ?_,λ ev hev=> ?_⟩
   · show 120*q/(D*sq q (ck x))<=120*q/(D*sq q j)
     apply div_le_div_of_nonneg_left (by positivity) (by positivity)
     linarith[mul_le_mul_of_nonneg_left hji hD0.le]
   · show D*sq q j/(240*Λ)*_<=1/(40*Λ)
     have hθ0:0<=D*sq q j/(240*Λ):=by positivity
     refine(le_abs_self _).trans ?_
     rw[abs_mul,abs_of_nonneg hθ0]
     have h4:6/(D*sq q (ck x))<=6/(D*sq q j):=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith[mul_le_mul_of_nonneg_left hji hD0.le])
     refine(mul_le_mul_of_nonneg_left ((h3 ev hev).trans h4) hθ0).trans (le_of_eq ?_)
     field_simp;ring
 · obtain⟨h1,h2,h3⟩:=QdW hS hP x hG hT v
   refine⟨h1,h2,λ ev hev=> ?_⟩
   show D/(44*Λ)*_<=1/(44*Λ)
   have hθ0:0<=D/(44*Λ):=by positivity
   refine(mul_le_mul_of_nonneg_left (h3 ev hev) hθ0).trans (le_of_eq ?_)
   field_simp
theorem Zq (hS:Qt 𝒯 w N D) (hP:ZC D q a T) {ω ℓ ρ c V0 M0 b0 δ:ℝ}
  (hC:Zy D q a T ω ℓ ρ c V0 M0 b0 δ) (Λ:ℝ) (hΛ1:1<=Λ) (hΛ:T*q<=Λ)
  (k:Kind α ι) (j:ℕ) (hjT:j<=T):
  -θG D q a Λ δ b0 V0 k j*(cG D q a c k j-ZH 𝒯 w N D q a c T k (x0 α T))
   +bk (bG Λ b0 k)*θG D q a Λ δ b0 V0 k j^2
    * ∑i∈Finset.Ico (ck (x0 α T)) j,vG D q a V0 k j i
    <= -XG D q a Λ δ b0 V0 T k/\
  0<=θG D q a Λ δ b0 V0 k j/\(∀i,0<=vG D q a V0 k j i)/\
  0<=bG Λ b0 k/\bG Λ b0 k<=1:=by
 have hm:=hS.hm
 have hD0:0<D:=by linarith
 obtain⟨hq0,hq16,-⟩:=Z6 hm hP
 obtain⟨hsj0,hsj1,hasj,-,hms,ha1,hsTj⟩:=Zd hm hP hjT
 have hΛ0:0<Λ:=by linarith
 have hs00:sq q 0=1:=by simp[T9Eq.sq]
 have hck0:ck (x0 α T)=0:=rfl
 rw[hck0,<-Finset.range_eq_Ico]
 have hjq:(j:ℝ)*q<=Λ:=by
  have:(j:ℝ)<=T:=by exact_mod_cast hjT
  linarith[mul_le_mul_of_nonneg_right this hq0.le]
 have hbkΛ: ∀t:ℝ,0<=t->t<=1->bk t<=1:=λ t _ ht=>JM ht
 set s:=sq q j with hs
 rcases k with⟨e,b⟩ | v | v
 · have hV0:=QbC hD0 hq0 (by linarith) hC
   have hbk:0<bk b0:=lt_of_lt_of_le (by norm_num) (Jz hC.QM)
   have h1δ:0<=1-δ:=by linarith[hC.ZF]
   have hz:ZH 𝒯 w N D q a c T (Sum.inl (e,b)) (x0 α T)= -(c/D):=by
    show Wf b*(Aw 𝒯 w Finset.univ e/sq q 0^2-1)-c/(D*sq q 0^2)=_;rw[Qde hS,hs00];simp
   rw[hz]
   refine⟨?_, ?_,λ i=> ?_,hC.QM,hC.QO⟩
   · show-((1-δ)*a*D*s/(bk b0*V0))*((a/s-c/(D*s^2))- -(c/D))
       +bk b0*((1-δ)*a*D*s/(bk b0*V0))^2
        * ∑i∈Finset.range j,V0*q/(D*sq q i^2)
       <= -((1-δ)^2*a^2*D/(2*bk b0*V0))
     set θ:=(1-δ)*a*D*s/(bk b0*V0) with Qo
     have hθ0:0<=θ:=by have:=hP.Qy;rw[Qo];positivity
     have hsum: ∑i∈Finset.range j,V0*q/(D*sq q i^2)<=V0/(2*D*s^2):=by
      have e1: ∑i∈Finset.range j,V0*q/(D*sq q i^2)
        =(V0/D)* ∑i∈Finset.range j,q/sq q i^2:=by
       rw[Finset.mul_sum];exact Finset.sum_congr rfl λ i _=>by field_simp
      rw[e1];have:=geom_sum q hq0.le (by linarith) j
      calc V0/D* ∑i∈Finset.range j,q/sq q i^2<=V0/D*(1/(2*s^2)):=
            mul_le_mul_of_nonneg_left this (by positivity)
       _=V0/(2*D*s^2):=by field_simp
     have hgap:(1-δ)*(a/s)<=(a/s-c/(D*s^2))- -(c/D):=by
      have h1:c/(D*s^2)<=δ*(a/s):=by
       rw[div_le_iff₀ (by positivity)]
       have h2:=hC.QD
       have h3:δ*(a*sq q T*D)<=δ*(a*s*D):=by
        apply mul_le_mul_of_nonneg_left _ hC.Zh
        exact mul_le_mul_of_nonneg_right
         (mul_le_mul_of_nonneg_left hsTj hP.Qy.le) hD0.le
       have e:δ*(a/s)*(D*s^2)=δ*(a*s*D):=by field_simp
       linarith
      have h4:0<=c/D:=by
       have:0<=c:=le_trans (by positivity) hC.hcq
       positivity
      linarith
     have h1: -θ*((a/s-c/(D*s^2))- -(c/D))<= -θ*((1-δ)*(a/s)):=by
      linarith[mul_le_mul_of_nonneg_left hgap hθ0]
     have h2:bk b0*θ^2* ∑i∈Finset.range j,V0*q/(D*sq q i^2)
        <=bk b0*θ^2*(V0/(2*D*s^2)):=
      mul_le_mul_of_nonneg_left hsum (by positivity)
     have e3: -θ*((1-δ)*(a/s))+bk b0*θ^2*(V0/(2*D*s^2))
       = -((1-δ)^2*a^2*D/(2*bk b0*V0)):=by
      rw[Qo];field_simp;ring
     linarith
   · show 0<=(1-δ)*a*D*s/(bk b0*V0)
     have:=hP.Qy;positivity
   · show 0<=V0*q/(D*sq q i^2)
     have:0<sq q i:=pow_pos (by linarith) i
     positivity
 · have hz:ZH 𝒯 w N D q a c T (Sum.inr (Sum.inl v)) (x0 α T)<=4:=by
    show ((N v∩Finset.univ).card:ℝ)/(D*sq q 0)<=4;rw[hs00,mul_one,Finset.inter_univ,div_le_iff₀ hD0];exact hS.nvm v
   have hb:0<=1/(40*Λ)/\1/(40*Λ)<=1:=by
    refine⟨by positivity, ?_⟩
    rw[div_le_one (by positivity)];linarith
   refine⟨?_, ?_,λ i=> ?_,hb.1,hb.2⟩
   · show-(D*s/(240*Λ))*(5-ZH 𝒯 w N D q a c T (Sum.inr (Sum.inl v)) (x0 α T))
       +bk (1/(40*Λ))*(D*s/(240*Λ))^2
        * ∑i∈Finset.range j,120*q/(D*s)
       <= -(D*sq q T/(480*Λ))
     set θ:=D*s/(240*Λ) with Qo
     have hθ0:0<=θ:=by rw[Qo];positivity
     rw[Finset.sum_const,Finset.card_range,nsmul_eq_mul]
     have hbk:=hbkΛ _ hb.1 hb.2
     have hbk0:0<=bk (1/(40*Λ)):=QQ hb.1
     have h1:(j:ℝ)*(120*q/(D*s))<=120*Λ/(D*s):=by
      rw[show (j:ℝ)*(120*q/(D*s))=120*((j:ℝ)*q)/(D*s) by ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
     have h2:bk (1/(40*Λ))*θ^2*((j:ℝ)*(120*q/(D*s)))
        <=1*θ^2*(120*Λ/(D*s)):=by
      apply mul_le_mul (mul_le_mul_of_nonneg_right hbk (sq_nonneg _)) h1 (by positivity)
       (by positivity)
     have e3:1*θ^2*(120*Λ/(D*s))=θ/2:=by rw[Qo];field_simp;ring
     have e4:D*sq q T/(480*Λ)<=θ/2:=by
      rw[Qo,show D*s/(240*Λ)/2=D*s/(480*Λ) by field_simp;ring]
      exact div_le_div_of_nonneg_right (by linarith[mul_le_mul_of_nonneg_left hsTj hD0.le]) (by positivity)
     have h5: -θ*(5-ZH 𝒯 w N D q a c T (Sum.inr (Sum.inl v)) (x0 α T))<= -θ:=by
      linarith[mul_le_mul_of_nonneg_left hz hθ0]
     linarith
   ·show 0<=D*s/(240*Λ);positivity
   ·show 0<=120*q/(D*s);positivity
 · have hz:ZH 𝒯 w N D q a c T (Sum.inr (Sum.inr v)) (x0 α T)=0:=by
    show ((N v∩∅).card:ℝ)/D-10*q*a*((0:ℕ):ℝ)=0;simp
   have hb:0<=1/(44*Λ)/\1/(44*Λ)<=1:=by
    refine⟨by positivity, ?_⟩
    rw[div_le_one (by positivity)];linarith
   rw[hz];refine⟨?_, ?_,λ i=> ?_,hb.1,hb.2⟩
   · show-(D/(44*Λ))*(a/2-0)
       +bk (1/(44*Λ))*(D/(44*Λ))^2* ∑i∈Finset.range j,11*q*a/D
       <= -(a*D/(176*Λ))
     set θ:=D/(44*Λ) with Qo
     have hθ0:0<=θ:=by rw[Qo];positivity
     rw[Finset.sum_const,Finset.card_range,nsmul_eq_mul]
     have hbk:=hbkΛ _ hb.1 hb.2
     have hbk0:0<=bk (1/(44*Λ)):=QQ hb.1
     have Qy:=hP.Qy
     have h1:(j:ℝ)*(11*q*a/D)<=11*a*Λ/D:=by
      rw[show (j:ℝ)*(11*q*a/D)=11*a*((j:ℝ)*q)/D by ring]
      exact div_le_div_of_nonneg_right (by linarith[mul_le_mul_of_nonneg_left hjq Qy.le]) (by positivity)
     have h2:bk (1/(44*Λ))*θ^2*((j:ℝ)*(11*q*a/D))
        <=1*θ^2*(11*a*Λ/D):=by
      apply mul_le_mul (mul_le_mul_of_nonneg_right hbk (sq_nonneg _)) h1 (by positivity)
       (by positivity)
     have e3:1*θ^2*(11*a*Λ/D)=θ*a/4:=by rw[Qo];field_simp;ring
     have e4:θ*a/4=a*D/(176*Λ):=by rw[Qo];field_simp;ring
     have e5: -θ*(a/2-0)= -(θ*a/2):=by ring
     linarith
   ·show 0<=D/(44*Λ);positivity
   ·show 0<=11*q*a/D;have:=hP.Qy;positivity
end Qes
section W2
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α -> ℝ} {N : ι -> Finset α} {D q a : ℝ} {T : ℕ}
noncomputable def WJ (α ι:Type) [Fintype α] [Fintype ι] (D q a Λ δ b0 V0:ℝ) (T:ℕ):
  ℝ:=
 ((T:ℝ)+1)*(2*(Fintype.card α:ℝ)*Real.exp (-((1-δ)^2*a^2*D
   /(2*bk b0*V0)))
  +(Fintype.card ι:ℝ)*Real.exp (-(D*sq q T/(480*Λ)))
  +(Fintype.card ι:ℝ)*Real.exp (-(a*D/(176*Λ))))
set_option maxHeartbeats 1000000 in
theorem Qcm (hS:Qt 𝒯 w N D) (hP:ZC D q a T) {ω ℓ ρ c V0 M0 b0 δ:ℝ}
  (hW:Zz 𝒯 w D ω) (hl:WC 𝒯 w D ℓ) (hC:Zy D q a T ω ℓ ρ c V0 M0 b0 δ)
  (Λ:ℝ) (hΛ1:1<=Λ) (hΛ:T*q<=Λ):
  Pr (KK 𝒯 w N D q a T) T (x0 α T) (λ y=> ¬GoodS 𝒯 w N D q a T y)<=
   WJ α ι D q a Λ δ b0 V0 T:=by
 classical
 have hK:=ZT hS hP
 have hm:=hS.hm
 have hm0:0<D:=by linarith
 have hjT: ∀j:Fin (T+1),j.val<=T:=λ j=>Nat.lt_succ_iff.mp j.isLt
 refine le_trans (ZA hK (λ _=>True) (GoodS 𝒯 w N D q a T) ck T
  (Finset.univ:Finset (Kind α ι×Fin (T+1))) (λ k=>k.2.val)
  (λ k=>ZH 𝒯 w N D q a c T k.1) (λ k=>θG D q a Λ δ b0 V0 k.1 k.2.val)
  (λ k=>cG D q a c k.1 k.2.val) (λ k=>bG Λ b0 k.1)
  (λ k i=>vG D q a V0 k.1 k.2.val i)
  (λ _ _ _ _=>trivial) ?hsize ?Qo ?hv ?QM ?QO ?hmean ?hvar ?hb ?hbad
  (λ y=> ¬GoodS 𝒯 w N D q a T y) T le_rfl (λ y _ h=>Or.inl h) T (x0 α T) trivial
  (by show 0+T=T;simp)) ?_
 case hsize=>
  intro x y _ hG hT hpos;obtain⟨ev,-,rfl⟩:=Jf hG hT y hpos;exact Q2 hT ev
 case Qo=>
  rintro⟨k,j⟩ _;exact(Zq hS hP hC Λ hΛ1 hΛ k j.val (hjT j)).2.1
 case hv=>
  rintro⟨k,j⟩ _ i;exact(Zq hS hP hC Λ hΛ1 hΛ k j.val (hjT j)).2.2.1 i
 case QM=>
  rintro⟨k,j⟩ _;exact(Zq hS hP hC Λ hΛ1 hΛ k j.val (hjT j)).2.2.2.1
 case QO=>
  rintro⟨k,j⟩ _;exact(Zq hS hP hC Λ hΛ1 hΛ k j.val (hjT j)).2.2.2.2
 case hmean=>
  rintro⟨k,j⟩ _ x _ hG hT hj
  exact(Qag hG hT _).trans_le
   (Wp hS hP hW hl hC Λ hΛ1 x hG hT k j.val hj (hjT j)).1
 case hvar=>
  rintro⟨k,j⟩ _ x _ hG hT hj
  exact(Qag hG hT _).trans_le
   (Wp hS hP hW hl hC Λ hΛ1 x hG hT k j.val hj (hjT j)).2.1
 case hb=>
  rintro⟨k,j⟩ _ x y _ hG hT hj hpos;obtain⟨ev,hev,rfl⟩:=Jf hG hT y hpos;exact(Wp hS hP hW hl hC Λ hΛ1 x hG hT k j.val hj (hjT j)).2.2 ev hev
 case hbad=>
  intro y _ hy _;obtain⟨hs0,-,-,-,-,-,-⟩:=Zd hm hP (hjT y.2.2.2);have hs0':0<sq q (ck y):=hs0;unfold T9Eq.GoodS at hy;simp only[not_and_or,not_forall,not_le] at hy;rcases hy with⟨e,he⟩ | ⟨v,hv⟩ | ⟨v,hv⟩
  · rw[lt_abs] at he
    have e1:a/sq q (ck y)=(a*sq q (ck y))/sq q (ck y)^2:=by field_simp
    rcases he with h | h
    · refine⟨(Sum.inl (e,true),y.2.2.2),Finset.mem_univ _,rfl, ?_⟩
      show a/sq q (ck y)-c/(D*sq q (ck y)^2)
        <=Wf true*(Aw 𝒯 w y.1 e/sq q (ck y)^2-1)-c/(D*sq q (ck y)^2)
      have e2:Wf true*(Aw 𝒯 w y.1 e/sq q (ck y)^2-1)
        =(Aw 𝒯 w y.1 e-sq q (ck y)^2)/sq q (ck y)^2:=by
       simp only[Wf];field_simp;simp
      rw[e1,e2]
      have:=(div_le_div_iff_of_pos_right (pow_pos hs0' 2)).mpr h.le
      linarith
    · refine⟨(Sum.inl (e,false),y.2.2.2),Finset.mem_univ _,rfl, ?_⟩
      show a/sq q (ck y)-c/(D*sq q (ck y)^2)
        <=Wf false*(Aw 𝒯 w y.1 e/sq q (ck y)^2-1)-c/(D*sq q (ck y)^2)
      have e2:Wf false*(Aw 𝒯 w y.1 e/sq q (ck y)^2-1)
        =(-(Aw 𝒯 w y.1 e-sq q (ck y)^2))/sq q (ck y)^2:=by
       simp only[Wf];field_simp;simp
      rw[e1,e2]
      have:=(div_le_div_iff_of_pos_right (pow_pos hs0' 2)).mpr h.le
      linarith
  · refine⟨(Sum.inr (Sum.inl v),y.2.2.2),Finset.mem_univ _,rfl, ?_⟩
    show (5:ℝ)<=((N v∩y.1).card:ℝ)/(D*sq q (ck y))
    rw[le_div_iff₀ (by positivity)]
    linarith
  · refine⟨(Sum.inr (Sum.inr v),y.2.2.2),Finset.mem_univ _,rfl, ?_⟩
    show a/2<=((N v∩y.2.1).card:ℝ)/D-10*q*a*(ck y:ℝ)
    have:10*q*a*(ck y:ℝ)+a/2<((N v∩y.2.1).card:ℝ)/D:=by
     rw[lt_div_iff₀ hm0];linarith
    linarith
 calc ∑k:Kind α ι×Fin (T+1),Real.exp (-θG D q a Λ δ b0 V0 k.1 k.2.val
        *(cG D q a c k.1 k.2.val-ZH 𝒯 w N D q a c T k.1 (x0 α T))
        +bk (bG Λ b0 k.1)*θG D q a Λ δ b0 V0 k.1 k.2.val^2
         * ∑i∈Finset.Ico (ck (x0 α T)) k.2.val,vG D q a V0 k.1 k.2.val i)
    <= ∑k:Kind α ι×Fin (T+1),Real.exp (-XG D q a Λ δ b0 V0 T k.1):=
       Finset.sum_le_sum λ k _=>Real.exp_le_exp.mpr
        (Zq hS hP hC Λ hΛ1 hΛ k.1 k.2.val (hjT k.2)).1
  _=WJ α ι D q a Λ δ b0 V0 T:=by
       rw[Fintype.sum_prod_type];simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];rw[<-Finset.mul_sum,Fintype.sum_sum_type,Fintype.sum_sum_type]
       simp only[XG,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_prod,
        Fintype.card_bool]
       unfold WJ;push_cast;ring
end W2
end Qa.Qb.T9G
end
section
namespace Qa.Qb.T9G
open Finset Qa.Qb.T9 Qa.Qb.T9Eq
open Qa.Qb.Freedman
section QeD
lemma QbN (β lam:ℝ) (hβ:1<=β) (hlam:1<=lam) (Y k d:ℕ) (hk:k<=Y)
  (hkd:(d=0/\k<=2)\/(d=1/\k=1)):
  lam^d*β^(Y-k)<=
   β^Y*(1-k*(β^2-1)/(2*β^2)+d*(lam-1)/β):=by
 have hβ0:0<β:=by linarith
 have hY:β^Y=β^(Y-k)*β^k:=by rw[<-pow_add,Nat.sub_add_cancel hk]
 rw[hY]
 set P:=β^(Y-k) with hP
 have hP0:0<P:=by positivity
 rcases hkd with⟨rfl,hk2⟩ | ⟨rfl,rfl⟩
 · rcases (show k=0\/k=1\/k=2 by omega) with rfl | rfl | rfl
   ·simp
   · simp only[pow_zero,one_mul,pow_one,Nat.cast_one,Nat.cast_zero,zero_mul,zero_div,
      add_zero]
     have:1<=β*(1-1*(β^2-1)/(2*β^2)):=by
      rw[show β*(1-1*(β^2-1)/(2*β^2))=(β^2+1)/(2*β) by
       field_simp;ring]
      rw[le_div_iff₀ (by positivity)]
      nlinarith[sq_nonneg (β-1)]
     have h2:=mul_le_mul_of_nonneg_left this hP0.le
     linarith[show P*(β*(1-1*(β^2-1)/(2*β^2)))=
      P*β*(1-(β^2-1)/(2*β^2)) by ring]
   · simp only[pow_zero,one_mul,Nat.cast_ofNat,Nat.cast_zero,zero_mul,zero_div,add_zero]
     have:β^2*(1-2*(β^2-1)/(2*β^2))=1:=by field_simp;ring
     nlinarith
 · simp only[pow_one,Nat.cast_one,one_mul]
   have h1:lam<=β*(1-(β^2-1)/(2*β^2)+(lam-1)/β):=by
    rw[show β*(1-(β^2-1)/(2*β^2)+(lam-1)/β)=
      (β^2+1)/(2*β)+(lam-1) by field_simp;ring]
    have:1<=(β^2+1)/(2*β):=by
     rw[le_div_iff₀ (by positivity)];nlinarith[sq_nonneg (β-1)]
    linarith
   nlinarith
lemma Qcc (β lam κ q:ℝ) (hβ:1<=β) (hlam:1<=lam) (QJ:0<=κ) (QG:κ<=2)
  (hq0:0<=q) (hq1:q<=1):
  (1-q)*β+q*(1+(lam-1)*κ)<=
   Real.sqrt ((1-q)*β^2+q*(1+2*lam*(lam-1)*κ)):=by
 have hl0:0<=lam-1:=by linarith
 set Bv:=Real.sqrt (1+2*lam*(lam-1)*κ) with hBv
 have hin:0<=1+2*lam*(lam-1)*κ:=by
  have:0<=2*lam*(lam-1)*κ:=by
   have:0<=lam:=by linarith
   positivity
  linarith
 have hBv2:Bv^2=1+2*lam*(lam-1)*κ:=Real.sq_sqrt hin
 have hBv0:0<=Bv:=Real.sqrt_nonneg _
 have h1:1+(lam-1)*κ<=Bv:=by
  rw[hBv,Real.le_sqrt (by positivity) hin]
  have:(lam-1)^2*κ*(2-κ)>=0:=by
   have:0<=2-κ:=by linarith
   positivity
  nlinarith
 have h2:(1-q)*β+q*(1+(lam-1)*κ)<=(1-q)*β+q*Bv:=by
  nlinarith
 refine h2.trans ?_
 rw[Real.le_sqrt (by nlinarith) (by nlinarith)]
 rw[<-hBv2]
 nlinarith[mul_nonneg (mul_nonneg hq0 (sub_nonneg.mpr hq1)) (sq_nonneg (β-Bv))]
end QeD
section QcC
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α -> ℝ} {N : ι -> Finset α} {m q a : ℝ} {T : ℕ}
noncomputable def UG (q a lam:ℝ) (T i:ℕ):ℝ:=
 (sq q T*(lam^2-1)+4*lam*(lam-1)*q*a*((T:ℝ)-i))/sq q i
noncomputable def Q3 (q a lam:ℝ) (T i:ℕ):ℝ:=min (lam^2-1) (UG q a lam T i)
noncomputable def QW (M:Finset α) (q a lam:ℝ) (T:ℕ) (x:St α T):ℝ:=
 lam^(M∩x.2.1).card*Real.sqrt (1+Q3 q a lam T (ck x))^(M∩x.1).card
lemma QdI (hq0:0<=q) (hq1:q<1) (lam:ℝ) (i:ℕ):
  UG q a lam T i=(1-q)*UG q a lam T (i+1)+4*lam*(lam-1)*q*a/sq q i:=by
 have h0:=ZZ hq0 hq1 i
 have h1q:(1-q)≠0:=by linarith
 unfold UG
 rw[Zx]
 field_simp
 push_cast
 ring
lemma Qep (hq0:0<=q) (hq1:q<1) (lam:ℝ):Q3 q a lam T T=lam^2-1:=by
 have h0:=ZZ hq0 hq1 T;unfold Q3 UG;rw[sub_self,mul_zero,add_zero,mul_div_cancel_left₀ _ h0.ne',min_self]
lemma Z4 (hq0:0<=q) (hq1:q<1) (ha:0<=a) {lam:ℝ} (hlam:1<=lam) {i:ℕ}
  (hi:i<=T):0<=Q3 q a lam T i:=by
 have h0:=ZZ hq0 hq1 i
 have h1:=ZZ hq0 hq1 T
 have:(0:ℝ)<=(T:ℝ)-i:=by
  have:(i:ℝ)<=T:=by exact_mod_cast hi
  linarith
 have hl:0<=lam^2-1:=by nlinarith
 have hl1:0<=lam-1:=by linarith
 unfold Q3 UG
 apply le_min hl
 have:0<=4*lam*(lam-1)*q*a*((T:ℝ)-i):=by
  have:0<=lam:=by linarith
  positivity
 positivity
lemma Qdq (lam:ℝ) (i:ℕ):Q3 q a lam T i<=lam^2-1:=min_le_left _ _
lemma Qdj (hq0:0<=q) (hq1:q<1) {lam:ℝ} (hlam:1<=lam) {i:ℕ} (hi:i<T)
  (hcap:4*lam*(lam-1)*a<=(lam^2-1)*sq q T):
  (1-q)*Q3 q a lam T (i+1)+4*lam*(lam-1)*q*a/sq q i
    <=Q3 q a lam T i:=by
 have hs0:=ZZ hq0 hq1 i
 have hsT:sq q T<=sq q i:=
  pow_le_pow_of_le_one (by linarith:(0:ℝ)<=1-q) (by linarith) hi.le
 have hl:0<=lam^2-1:=by nlinarith
 have h1q:0<=1-q:=by linarith
 unfold Q3
 apply le_min
 · have h1:(1-q)*min (lam^2-1) (UG q a lam T (i+1))<=(1-q)*(lam^2-1):=
    mul_le_mul_of_nonneg_left (min_le_left _ _) h1q
   have h2:4*lam*(lam-1)*q*a/sq q i<=q*(lam^2-1):=by
    rw[div_le_iff₀ hs0];have:(lam^2-1)*sq q T<=(lam^2-1)*sq q i:=mul_le_mul_of_nonneg_left hsT hl;nlinarith
   linarith
 · rw[QdI hq0 hq1 lam i]
   have:(1-q)*min (lam^2-1) (UG q a lam T (i+1))<=(1-q)*UG q a lam T (i+1):=
    mul_le_mul_of_nonneg_left (min_le_right _ _) h1q
   linarith
set_option maxHeartbeats 2000000 in
theorem QbL (hS:Qt 𝒯 w N m) (hP:ZC m q a T) (M:Finset α)
  (hM2: ∀f∈𝒯,(f∩M).card<=2) {lam:ℝ} (hlam:1<=lam)
  (hcap:4*lam*(lam-1)*a<=(lam^2-1)*sq q T)
  (x:St α T) (hG:GoodS 𝒯 w N m q a T x) (hT:ck x<T):
  ∑ev,pS 𝒯 w q a T x ev*QW M q a lam T (nx T x ev)<=QW M q a lam T x:=by
 have hm:=hS.hm
 have hm0:0< m:=by linarith
 obtain⟨hq0,hq16,-⟩:=Z6 hm hP
 obtain⟨hs0,hs1,has,-,-,ha1,-⟩:=Zd hm hP hT.le
 have Qy:=hP.Qy
 have hq1:q<1:=by linarith
 obtain⟨hos,-,-,-⟩:=Zp hS hP x hG hT
 set i:=ck x with hi
 set s:=sq q i with hs
 set den:=s^2+a*s with hden
 set p:=pS 𝒯 w q a T x with hpdef
 set L:=x.1 with hL
 set Y:=(M∩L).card with hY
 set W:=(M∩x.2.1).card with hW
 set ρ:=Q3 q a lam T (i+1) with hρ
 set r:=Q3 q a lam T i with hr
 set κ:=2*a/s with hκdef
 have QJ:0<=κ:=by positivity
 have hκ2:κ<=2:=by rw[hκdef,div_le_iff₀ hs0];linarith
 have Zg:0<=ρ:=Z4 hq0.le hq1 Qy.le hlam (by omega)
 have ZR:ρ<=lam^2-1:=Qdq lam (i+1)
 have hrec:(1-q)*ρ+q*(2*lam*(lam-1)*κ)<=r:=by
  have:=Qdj hq0.le hq1 hlam hT hcap;rw[<-hρ,<-hr,<-hs] at this
  have e:q*(2*lam*(lam-1)*κ)=4*lam*(lam-1)*q*a/s:=by
   rw[hκdef];field_simp;ring
  linarith
 set β:=Real.sqrt (1+ρ) with hβ
 have hβ2:β^2=1+ρ:=Real.sq_sqrt (by linarith)
 have hβ1:1<=β:=by rw[hβ,Real.le_sqrt (by norm_num) (by linarith)];linarith
 have hβ0:0<β:=by linarith
 have hβl:β<=lam:=by
  rw[hβ,Real.sqrt_le_left (by linarith)];linarith
 have hl1:0<=lam-1:=by linarith
 have hpn: ∀ev,0<=p ev:=hos.nonneg
 have hp1: ∑ev,p ev=1:=hos.QE
 have hEK: ∑ev,p ev*((ks ev∩M).card:ℝ)=q*Y:=QdJ hos M
 have hED: ∑ev,p ev*((dk ev∩M).card:ℝ)<=q*κ*Y:=by
  have hA: ∀e,Aw 𝒯 w L e<=den:=λ e=>by
   have:=(abs_le.mp (hG.1 e)).2;rw[hden];linarith
  have hAl: ∀e,s^2-a*s<=Aw 𝒯 w L e:=λ e=>by
   have:=(abs_le.mp (hG.1 e)).1;linarith
  have hden0:0<den:=by positivity
  have hκ': ∀e∈L,0<=1-Aw 𝒯 w L e/den/\1-Aw 𝒯 w L e/den<=2*a/s:=by
   intro e _;have h1:=(div_le_one hden0).mpr (hA e);refine⟨by linarith, ?_⟩
   have h2:1-Aw 𝒯 w L e/den=(den-Aw 𝒯 w L e)/den:=by field_simp
   rw[h2,div_le_div_iff₀ hden0 hs0];have h3:=hAl e;have h4:den-Aw 𝒯 w L e<=2*a*s:=by rw[hden];linarith
   have h5:(den-Aw 𝒯 w L e)*s<=2*a*s*s:=
    mul_le_mul_of_nonneg_right h4 hs0.le
   have h6:2*a*s*s<=2*a*den:=by
    have:0<=2*a*(a*s):=by positivity
    rw[hden];linarith
   linarith
  exact Qa4 (𝒯:=𝒯) (w:=w) (N:=λ _:Unit=>M) q den (2*a/s) hq0.le L hκ' ()
 have hnx: ∀ev,p ev≠0->QW M q a lam T (nx T x ev)<=
   lam^W*(lam^(dk ev∩M).card*β^(Y-(ks ev∩M).card))/\
   (ks ev∩M).card<=Y:=by
  intro ev hev
  have hsub:ks ev⊆L:=(hos.supp ev hev).1
  have hkY:(ks ev∩M).card<=Y:=by
   apply Finset.card_le_card;intro g hg;rw[Finset.mem_inter] at hg⊢;exact⟨hg.2,hsub hg.1⟩
  refine⟨?_,hkY⟩
  have hck:ck (nx T x ev)=i+1:=Q2 hT ev
  have eY:(M∩(nx T x ev).1).card=Y-(ks ev∩M).card:=by
   show (M∩(L\ks ev)).card=_
   have:M∩(L\ks ev)=(M∩L)\(ks ev∩M):=by
    ext g;simp only[Finset.mem_inter,Finset.mem_sdiff];tauto
   rw[this,Finset.card_sdiff_of_subset];intro g hg;rw[Finset.mem_inter] at hg⊢;exact⟨hg.2,hsub hg.1⟩
  have eW:(M∩(nx T x ev).2.1).card<=W+(dk ev∩M).card:=by
   show (M∩(x.2.1∪dk ev)).card<=_
   have:M∩(x.2.1∪dk ev)⊆(M∩x.2.1)∪(dk ev∩M):=by
    intro g hg;simp only[Finset.mem_inter,Finset.mem_union] at hg⊢;tauto
   exact(Finset.card_le_card this).trans (Finset.card_union_le _ _)
  unfold QW
  rw[hck,eY,<-hρ,<-hβ]
  have h1:lam^(M∩(nx T x ev).2.1).card<=lam^(W+(dk ev∩M).card):=
   pow_le_pow_right₀ hlam eW
  rw[pow_add] at h1
  have h2:(0:ℝ)<=β^(Y-(ks ev∩M).card):=by positivity
  exact(mul_le_mul_of_nonneg_right h1 h2).trans_eq (by ring)
 have hPhix:QW M q a lam T x=lam^W*Real.sqrt (1+r)^Y:=rfl
 rw[hPhix]
 have hW0:(0:ℝ)<=lam^W:=by positivity
 have hstep1: ∑ev,p ev*QW M q a lam T (nx T x ev)<=
   ∑ev,p ev*(lam^W*(lam^(dk ev∩M).card*β^(Y-(ks ev∩M).card))):=
  Q1 p _ _ hpn λ ev hev=>(hnx ev hev).1
 refine hstep1.trans ?_
 simp_rw [show ∀ev,p ev*(lam^W*(lam^(dk ev∩M).card*
   β^(Y-(ks ev∩M).card)))=lam^W*(p ev*(lam^(dk ev∩M).card*
   β^(Y-(ks ev∩M).card))) from λ ev=>by ring]
 rw[<-Finset.mul_sum]
 refine mul_le_mul_of_nonneg_left ?_ hW0
 have hr0:0<=r:=Z4 hq0.le hq1 Qy.le hlam hT.le
 have hb2:Real.sqrt (1+r)^2=1+r:=Real.sq_sqrt (by linarith)
 have QM:0<=Real.sqrt (1+r):=Real.sqrt_nonneg _
 rcases (show Y=0\/Y=1\/2<=Y by omega) with hY0 | hY1 | hY2
 ·
  rw[show Real.sqrt (1+r)^Y=1 by rw[hY0,pow_zero]]
  have: ∀ev,p ev≠0->lam^(dk ev∩M).card*β^(Y-(ks ev∩M).card)<=1:=by
   intro ev hev;have hk:=(hnx ev hev).2;rw[hY0] at hk;have hk0:(ks ev∩M).card=0:=by omega
   rcases QaD hos M hM2 ev hev with⟨hd,-⟩ | ⟨-,hk1⟩
   ·rw[hd,hk0,hY0];simp only[pow_zero,Nat.sub_zero,mul_one,le_refl]
   ·omega
  calc∑ev,p ev*(lam^(dk ev∩M).card*β^(Y-(ks ev∩M).card))
     <= ∑ev,p ev*1:=Q1 p _ _ hpn this
   _=1:=by simp[hp1]
 ·
  have hval: ∀ev,p ev≠0->lam^(dk ev∩M).card*β^(Y-(ks ev∩M).card)<=
    β-(β-1)*(ks ev∩M).card+(lam-1)*(dk ev∩M).card:=by
   intro ev hev
   have hk:=(hnx ev hev).2
   rw[hY1] at hk⊢
   rcases QaD hos M hM2 ev hev with⟨hd,-⟩ | ⟨hd,hk1⟩
   · rcases (show (ks ev∩M).card=0\/(ks ev∩M).card=1 by omega) with hk0 | hk1
     ·rw[hd,hk0];simp
     ·rw[hd,hk1];simp
   ·rw[hd,hk1];simp
  have hsum:=Q1 p _ _ hpn hval
  have e1: ∑ev,p ev*(β-(β-1)*((ks ev∩M).card:ℝ)+(lam-1)*(dk ev∩M).card)
    =β* ∑ev,p ev-(β-1)* ∑ev,p ev*((ks ev∩M).card:ℝ)+
     (lam-1)* ∑ev,p ev*((dk ev∩M).card:ℝ):=by
   rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_sub_distrib,
     <-Finset.sum_add_distrib]
   refine Finset.sum_congr rfl λ ev _=>by ring
  rw[e1,hp1,hEK] at hsum;rw[hY1] at hED hsum⊢;push_cast at hED hsum;have hy1:=Qcc β lam κ q hβ1 hlam QJ hκ2 hq0.le hq1.le
  have e2:(1-q)*β^2+q*(1+2*lam*(lam-1)*κ)<=1+r:=by
   rw[hβ2];linarith
  have hy2:Real.sqrt ((1-q)*β^2+q*(1+2*lam*(lam-1)*κ))
     <=Real.sqrt (1+r):=Real.sqrt_le_sqrt e2
  rw[pow_one]
  have:(lam-1)* ∑ev,p ev*((dk ev∩M).card:ℝ)<=(lam-1)*(q*κ):=by
   apply mul_le_mul_of_nonneg_left (by linarith) hl1
  linarith
 ·
  have hval: ∀ev,p ev≠0->lam^(dk ev∩M).card*β^(Y-(ks ev∩M).card)<=
    β^Y*(1-(ks ev∩M).card*(β^2-1)/(2*β^2)+
     (dk ev∩M).card*(lam-1)/β):=by
   intro ev hev
   exact QbN β lam hβ1 hlam Y _ _ (hnx ev hev).2 (QaD hos M hM2 ev hev)
  have hsum:=Q1 p _ _ hpn hval
  have e1: ∑ev,p ev*(β^Y*(1-((ks ev∩M).card:ℝ)*(β^2-1)/(2*β^2)+
     ((dk ev∩M).card:ℝ)*(lam-1)/β))
    =β^Y*(∑ev,p ev-(β^2-1)/(2*β^2)* ∑ev,p ev*((ks ev∩M).card:ℝ)+
     (lam-1)/β* ∑ev,p ev*((dk ev∩M).card:ℝ)):=by
   rw[Finset.mul_sum,Finset.mul_sum,<-Finset.sum_sub_distrib,<-Finset.sum_add_distrib,
    Finset.mul_sum]
   refine Finset.sum_congr rfl λ ev _=>by ring
  rw[e1,hp1,hEK] at hsum;refine hsum.trans ?_;set z:=Real.sqrt (1+r)/β with hz;have hz0:0<=z:=by positivity
  have hzb:Real.sqrt (1+r)=β*z:=by rw[hz];field_simp
  have hz2:z^2=(1+r)/β^2:=by rw[hz,div_pow,hb2]
  have hbern:=Qd6 z hz0 Y hY2;rw[hzb,mul_pow];have hβY:0<β^Y:=by positivity
  apply mul_le_mul_of_nonneg_left _ hβY.le;refine le_trans ?_ hbern;rw[hz2];have hYR:(2:ℝ)<=Y:=by exact_mod_cast hY2
  have hβ2':(0:ℝ)<β^2:=by positivity
  have e3:(q*(2*lam*(lam-1)*κ)-q*ρ)/β^2<=(1+r)/β^2-1:=by
   have:(1+r)/β^2-1=(r-ρ)/β^2:=by rw[hβ2];field_simp;ring
   rw[this];apply div_le_div_of_nonneg_right _ hβ2'.le;linarith
  have e4:(β^2-1)/(2*β^2)=ρ/(2*β^2):=by rw[hβ2];ring
  rw[e4]
  have hc:(lam-1)/β<=lam*(lam-1)/β^2:=by
   rw[div_le_div_iff₀ hβ0 hβ2'];have:(lam-1)*β<=lam*(lam-1):=by linarith[mul_le_mul_of_nonneg_left hβl hl1]
   linarith[mul_le_mul_of_nonneg_left this hβ0.le]
  have hED':(lam-1)/β* ∑ev,p ev*((dk ev∩M).card:ℝ)
     <=lam*(lam-1)/β^2*(q*κ*Y):=by
   have h0:0<=(lam-1)/β:=div_nonneg hl1 hβ0.le
   calc(lam-1)/β* ∑ev,p ev*((dk ev∩M).card:ℝ)
      <=(lam-1)/β*(q*κ*Y):=mul_le_mul_of_nonneg_left hED h0
    _<=lam*(lam-1)/β^2*(q*κ*Y):=
     mul_le_mul_of_nonneg_right hc (mul_nonneg (mul_nonneg hq0.le QJ) (Nat.cast_nonneg _))
  have hY0':(0:ℝ)<=(Y:ℝ)/2:=div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have e5:1+(Y:ℝ)/2*((q*(2*lam*(lam-1)*κ)-q*ρ)/β^2)=
    1-ρ/(2*β^2)*(q*Y)+lam*(lam-1)/β^2*(q*κ*Y):=by
   field_simp;ring
  have e6:1+(Y:ℝ)/2*((q*(2*lam*(lam-1)*κ)-q*ρ)/β^2)
     <=1+(Y:ℝ)/2*((1+r)/β^2-1):=by
   have:=mul_le_mul_of_nonneg_left e3 hY0'
   linarith
  linarith
omit [Fintype α] in
theorem QaT (M:Finset α) {lam:ℝ} (hlam:0<=lam) (x:St α T):
  0<=QW M q a lam T x:=by
 unfold QW;positivity
theorem Qbk (hS:Qt 𝒯 w N m) (hP:ZC m q a T) (M:Finset α)
  (hM2: ∀f∈𝒯,(f∩M).card<=2) {lam:ℝ} (hlam:1<=lam)
  (hcap:4*lam*(lam-1)*a<=(lam^2-1)*sq q T) (x:St α T):
  ∑y,KK 𝒯 w N m q a T x y*QW M q a lam T y<=QW M q a lam T x:=by
 by_cases hx:GoodS 𝒯 w N m q a T x/\ck x<T
 · rw[Qag hx.1 hx.2]
   exact QbL hS hP M hM2 hlam hcap x hx.1 hx.2
 · have hK:=ZT hS hP
   have h0: ∀y,y≠x->KK 𝒯 w N m q a T x y=0:=by
    intro y hy;rcases (hK.nonneg x y).eq_or_lt with h | h
    ·exact h.symm
    ·exact absurd (Wv hx y h) hy
   have h1:KK 𝒯 w N m q a T x x=1:=by
    have:=hK.QE x;rwa[Finset.sum_eq_single x (λ y _ hy=>h0 y hy) (by simp)] at this
   rw[Finset.sum_eq_single x (λ y _ hy=>by rw[h0 y hy,zero_mul]) (by simp),h1,one_mul]
end QcC
section Qaq
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α -> ℝ} {N : ι -> Finset α} {D q a : ℝ} {T : ℕ}
set_option maxHeartbeats 1000000 in
theorem Qad (hS:Qt 𝒯 w N D) (hP:ZC D q a T) {ω ℓ ρ c V0 M0 b0 δ:ℝ}
  (hW:Zz 𝒯 w D ω) (hl:WC 𝒯 w D ℓ) (hC:Zy D q a T ω ℓ ρ c V0 M0 b0 δ)
  (Λ:ℝ) (hΛ1:1<=Λ) (hΛ:T*q<=Λ)
  {κw:Type} [Fintype κw] (M:κw->Finset α) (hM2: ∀j,∀f∈𝒯,(f∩M j).card<=2)
  {lam:ℝ} (hlam:1<lam) (hcap:4*lam*(lam-1)*a<=(lam^2-1)*sq q T)
  (K:ℕ)
  (hcount:WJ α ι D q a Λ δ b0 V0 T+
   ∑j,Real.sqrt (1+Q3 q a lam T 0)^(M j).card/lam^K<1):
  ∃P⊆𝒯,(∀f∈P,∀f'∈P,f≠f'->Disjoint f f')/\
   (∀v,(((N v).filter (λ e=> ∀f∈P,e∉f)).card:ℝ)
     <=5*D*sq q T+D*(10*q*a*T+a/2))/\
   ∀j,((M j).filter (λ e=> ∀f∈P,e∉f)).card<K:=by
 classical
 have hK:=ZT hS hP
 have hm:=hS.hm
 obtain⟨hq0,hq16,-⟩:=Z6 hm hP
 have hq1:q<1:=by linarith
 have hlam0:0<lam:=by linarith
 have hc:(0:ℝ)<lam^K:=by positivity
 set B':Option κw->St α T->Prop:=λ i y=>match i with
  | none=> ¬GoodS 𝒯 w N D q a T y
  | some j=>lam^K<=QW (M j) q a lam T y with hB'
 have hPr:Pr (KK 𝒯 w N D q a T) T (x0 α T)
   (λ y=> ∃i∈(Finset.univ:Finset (Option κw)),B' i y)<1:=by
  refine lt_of_le_of_lt (J5 hK _ B' T (x0 α T)) ?_
  rw[Fintype.sum_option]
  refine lt_of_le_of_lt (add_le_add (Qcm hS hP hW hl hC Λ hΛ1 hΛ)
   (Finset.sum_le_sum λ j _=>QaB hK (QW (M j) q a lam T)
    (QaT (M j) hlam0.le) (Qbk hS hP (M j) (hM2 j) hlam.le hcap) _ hc T
    (x0 α T))) ?_
  have e: ∀j,QW (M j) q a lam T (x0 α T)
    =Real.sqrt (1+Q3 q a lam T 0)^(M j).card:=by
   intro j
   show lam^(M j∩∅).card*Real.sqrt (1+Q3 q a lam T 0)^(M j∩Finset.univ).card=_
   simp
  simp only[e]
  exact hcount
 obtain⟨y,hr,hy⟩:=Wm hK _ T (x0 α T) hPr
 push Not at hy
 have hG:GoodS 𝒯 w N D q a T y:=by
  by_contra h;exact hy none (Finset.mem_univ _) h
 have h0:Qaj 𝒯 (x0 α T):=by
  refine⟨?_, ?_, ?_, ?_⟩
  · show (∅:Finset (Finset α))⊆𝒯
    exact Finset.empty_subset _
  ·intro f hf;exact absurd hf (Finset.notMem_empty f)
  ·intro f hf;exact absurd hf (Finset.notMem_empty f)
  ·intro e;exact Or.inl (Finset.mem_univ e)
 have hinv:=QbS hS hP T _ y h0 hr
 have hck:ck y=T:=by
  have:=QcO T _ y hr hG (by show 0+T<=T;omega)
  rw[this];show 0+T=T;omega
 refine⟨y.2.2.1,hinv.1,hinv.2.1,λ v=> ?_,λ j=> ?_⟩
 · have hsub:(N v).filter (λ e=> ∀f∈y.2.2.1,e∉f)⊆(N v∩y.1)∪(N v∩y.2.1):=by
    intro e he;rw[Finset.mem_filter] at he;rcases hinv.2.2.2 e with h | h | ⟨f,hf,hef⟩
    ·simp[he.1,h]
    ·simp[he.1,h]
    ·exact absurd hef (he.2 f hf)
   have h1:(((N v).filter (λ e=> ∀f∈y.2.2.1,e∉f)).card:ℝ)
      <=((N v∩y.1).card:ℝ)+((N v∩y.2.1).card:ℝ):=by
    exact_mod_cast(Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
   have h2:=hG.2.1 v;have h3:=hG.2.2 v;rw[hck] at h2 h3;linarith
 · have hsub:(M j).filter (λ e=> ∀f∈y.2.2.1,e∉f)⊆(M j∩y.1)∪(M j∩y.2.1):=by
    intro e he;rw[Finset.mem_filter] at he;rcases hinv.2.2.2 e with h | h | ⟨f,hf,hef⟩
    ·simp[he.1,h]
    ·simp[he.1,h]
    ·exact absurd hef (he.2 f hf)
   have h1:=(Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
   have h2:QW (M j) q a lam T y<lam^K:=by
    have:=hy (some j) (Finset.mem_univ _);simp only[hB',not_le] at this;exact this
   have e:QW (M j) q a lam T y=lam^((M j∩y.2.1).card+(M j∩y.1).card):=by
    unfold QW;rw[hck,Qep hq0.le hq1,pow_add]
    have:Real.sqrt (1+(lam^2-1))=lam:=by
     rw[show 1+(lam^2-1)=lam^2 by ring]
     exact Real.sqrt_sq hlam0.le
    rw[this]
   rw[e] at h2;have h3:=(pow_lt_pow_iff_right₀ hlam).mp h2;omega
end Qaq
section QeI
noncomputable def aG (D:ℝ):ℝ:=7*Real.sqrt (Real.log D/D)
noncomputable def ΛG (D:ℝ):ℝ:=Real.log (1/(5*aG D))
noncomputable def δG (D:ℝ):ℝ:=D*aG D*(26+10*ΛG D)
noncomputable def WbG (D Dw n:ℝ):ℝ:=
 50*Dw*aG D*(501/100*(Real.exp (1/50)-1)
  +4*Real.exp (1/100)*(Real.exp (1/100)-1)*ΛG D)
 +100*Real.log (4*(n+1))+1
lemma WF (D:ℝ) (hD:(2:ℝ)^80<=D):55<=Real.log D:=by
 have h0:(0:ℝ)<2^80:=by positivity
 have h1:=Real.log_le_log h0 hD;rw[Real.log_pow] at h1;have:=Real.log_two_gt_d9;push_cast at h1;linarith
lemma QbY (D:ℝ) (hD:(2:ℝ)^80<=D):10115*Real.log D^3<=D:=by
 have hL:=WF D hD;have hD0:0<D:=lt_of_lt_of_le (by positivity) hD
 set L:=Real.log D with hLd;have hDL:D=Real.exp L:=(Real.exp_log hD0).symm;have h1:=Real.pow_div_factorial_le_exp L (show 0<=L by linarith) 8
 simp[Nat.factorial] at h1;have h5:(55:ℝ)^5<=L^5:=pow_le_pow_left₀ (by norm_num) hL 5
 have hL3:0<=L^3:=by positivity
 have e:L^8=L^5*L^3:=by ring
 rw[hDL];nlinarith
lemma Qcn (L:ℝ) (hL:55<=L):2176*L<=Real.exp (3*L/4):=by
 have h1:=Real.pow_div_factorial_le_exp (3*L/4) (show 0<=3*L/4 by linarith) 5
 simp[Nat.factorial] at h1;have h4:(55:ℝ)^4<=L^4:=pow_le_pow_left₀ (by norm_num) hL 4
 have e:(3*L/4)^5=(3/4)^5*L^4*L:=by ring
 nlinarith
lemma QcM (L:ℝ) (hL:55<=L):544*L<=Real.exp L:=by
 have h1:=Real.pow_div_factorial_le_exp L (show 0<=L by linarith) 4
 simp[Nat.factorial] at h1;have h3:(55:ℝ)^3<=L^3:=pow_le_pow_left₀ (by norm_num) hL 3
 have e:L^4=L^3*L:=by ring
 nlinarith
lemma QcS (D:ℝ) (hD:(2:ℝ)^80<=D):
  0<aG D/\aG D^2*D=49*Real.log D/\1920*Real.log D^2<=5*aG D*D/\
   704*Real.log D^2<=aG D*D/\5*aG D*Real.exp 1<=1:=by
 have hL:=WF D hD
 have hD0:0<D:=lt_of_lt_of_le (by positivity) hD
 have hP:=QbY D hD
 set L:=Real.log D with hLd
 have hLD:0<L/D:=by positivity
 have Qy:0<aG D:=by unfold aG;positivity
 have ha2:aG D^2*D=49*L:=by
  unfold aG;rw[mul_pow,Real.sq_sqrt hLD.le];field_simp;ring
 have hsq: ∀u v:ℝ,0<=u->0<=v->u^2<=v^2->u<=v:=λ u v hu hv h=>
  (pow_le_pow_iff_left₀ hu hv (by norm_num:(2:ℕ)≠0)).mp h
 have hL2:0<=L^2:=sq_nonneg L
 refine⟨Qy,ha2, ?_, ?_, ?_⟩
 · apply hsq _ _ (by positivity) (by positivity)
   have:(5*aG D*D)^2=25*(aG D^2*D)*D:=by ring
   rw[this,ha2]
   have e:(1920*L^2)^2=3686400*L^3*L:=by ring
   rw[e]
   nlinarith
 · apply hsq _ _ (by positivity) (by positivity)
   have:(aG D*D)^2=(aG D^2*D)*D:=by ring
   rw[this,ha2]
   have e:(704*L^2)^2=495616*L^3*L:=by ring
   rw[e]
   nlinarith
 · have he:=Real.exp_one_lt_d9
   have he0:=Real.exp_pos 1
   apply hsq _ _ (by positivity) (by norm_num)
   have e:(5*aG D*Real.exp 1)^2*D=25*(aG D^2*D)*Real.exp 1^2:=by ring
   have h1:25*(49*L)*Real.exp 1^2<=D:=by
    have:Real.exp 1^2<=7.39:=by nlinarith
    have:25*(49*L)*Real.exp 1^2<=25*49*L*7.39:=by nlinarith
    have:(55:ℝ)^2<=L^2:=pow_le_pow_left₀ (by norm_num) hL 2
    nlinarith
   rw[ha2] at e
   rw[one_pow]
   have:(5*aG D*Real.exp 1)^2*D<=1*D:=by linarith
   exact le_of_mul_le_mul_right this hD0
end QeI
section Qea
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α -> ℝ} {N : ι -> Finset α}
lemma QcI {D q a:ℝ} {T:ℕ} (hD:(2:ℝ)^80<=D) (hq:q=1/(16*D^2))
  (Qy:0<a) (hsT:5*a<sq q T) (QD:2000<=a*sq q T*D):
  Zy D q a T 2 4 (1/5) 2 (961/100) (401/100) (4/25) (1/1000):=by
 have hD0:(0:ℝ)<D:=lt_of_lt_of_le (by positivity) hD
 have hD6:(10:ℝ)^6<=D:=le_trans (by norm_num) hD
 have hq0:0<q:=by rw[hq];positivity
 have hqD:q*D<=1/10^6:=by
  rw[hq,show 1/(16*D^2)*D=1/(16*D) by field_simp]
  rw[div_le_div_iff₀ (by positivity) (by positivity)];nlinarith
 have hq6:q<=1/10^6:=by
  have:q<=q*D:=le_mul_of_one_le_right hq0.le (by linarith)
  linarith
 have h1q2:1-2*q<=(1-q)^2:=by nlinarith
 have h1q4:1-4*q<=(1-q)^4:=by
  have:(1-q)^4=((1-q)^2)^2:=by ring
  rw[this];have h0:0<=1-2*q:=by linarith
  have:(1-2*q)^2<=((1-q)^2)^2:=pow_le_pow_left₀ h0 h1q2 2;nlinarith
 refine⟨by norm_num,by norm_num,by norm_num,by norm_num,by linarith,le_rfl, ?_, ?_, ?_,
  by norm_num,by norm_num, ?_,by norm_num,by norm_num, ?_⟩
 ·nlinarith
 ·nlinarith
 ·nlinarith
 ·unfold bk;norm_num
 ·linarith
set_option maxHeartbeats 8000000 in
theorem QeB (D:ℝ) (hD:(2:ℝ)^80<=D) (hS:Qt 𝒯 w N D) (hW:Zz 𝒯 w D 2)
  (hgeo:Geo 𝒯 2) {κw:Type} [Fintype κw] (M:κw->Finset α)
  (hM2: ∀j,∀f∈𝒯,(f∩M j).card<=2) (Dw:ℝ) (hDw:0<=Dw)
  (hMw: ∀j,((M j).card:ℝ)<=Dw):
  ∃P⊆𝒯,(∀f∈P,∀f'∈P,f≠f'->Disjoint f f')/\
   (∀v,(((N v).filter (λ e=> ∀f∈P,e∉f)).card:ℝ)<=δG D)/\
   ∀j,(((M j).filter (λ e=> ∀f∈P,e∉f)).card:ℝ)<=WbG D Dw (Fintype.card κw):=by
 classical
 obtain⟨Qy,ha2,hY4,hW4,hae⟩:=QcS D hD
 have hL:=WF D hD
 have hD0:(0:ℝ)<D:=lt_of_lt_of_le (by positivity) hD
 have hD1:(1:ℝ)<=D:=le_trans (by norm_num) hD
 have hDL:D=Real.exp (Real.log D):=(Real.exp_log hD0).symm
 set L:=Real.log D with hLd
 set a:=aG D with hadef
 set q:=1/(16*D^2) with hqdef
 have hq0:0<q:=by rw[hqdef];positivity
 have hq16:q<=1/16:=by
  rw[hqdef,div_le_div_iff₀ (by positivity) (by norm_num)];nlinarith
 have hq3:q<=1/1000:=by
  rw[hqdef,div_le_div_iff₀ (by positivity) (by norm_num)]
  have:(10:ℝ)^6<=D:=le_trans (by norm_num) hD
  nlinarith
 have he1:1<Real.exp 1:=by
  have:=Real.add_one_le_exp (1:ℝ);linarith
 have h5a0:0<5*a:=by positivity
 have h5a1:5*a<1:=by
  have:5*a*1<5*a*Real.exp 1:=mul_lt_mul_of_pos_left he1 h5a0;linarith
 obtain⟨T,hT1,hT2,hT3⟩:=Qcs q (5*a) hq0 hq16 h5a0 h5a1
 have h1q:0<1-q:=by linarith
 have hsT0:0<sq q T:=lt_trans h5a0 hT3
 have hsT501:sq q T<=501/100*a:=by
  rw[Zx] at hT1;have:sq q T<=5*a/(1-q):=by rw[le_div_iff₀ h1q];linarith
  refine this.trans ?_;rw[div_le_iff₀ h1q];linarith[mul_le_mul_of_nonneg_left hq3 Qy.le]
 set Λ:=ΛG D with hΛdef
 have hΛe:Λ=Real.log (1/(5*a)):=rfl
 have hΛ1:1<=Λ:=by
  rw[hΛe,Real.le_log_iff_exp_le (by positivity),le_div_iff₀ h5a0]
  linarith
 have hΛL:Λ<=L:=by
  rw[hΛe,hLd];apply Real.log_le_log (by positivity)
  rw[div_le_iff₀ h5a0];have:(1:ℝ)<=1920*L^2:=by linarith[mul_le_mul hL hL (by norm_num) (by linarith)]
  linarith
 have hTq:(T:ℝ)*q<=Λ:=by
  have h1:sq q T<=Real.exp (-(q*T)):=by
   have:Real.exp (-(q*T))=Real.exp (-q)^T:=by
    rw[<-Real.exp_nat_mul];congr 1;ring
   rw[this];exact pow_le_pow_left₀ h1q.le (by linarith[Real.add_one_le_exp (-q)]) T
  have h2:5*a<Real.exp (-(q*T)):=lt_of_lt_of_le hT3 h1;have h3:Real.log (5*a)< -(q*T):=(Real.log_lt_iff_lt_exp h5a0).mpr h2;have h4:Λ= -Real.log (5*a):=by rw[hΛe,one_div,Real.log_inv]
  rw[h4];linarith
 have hLa:245*L<=D*a*sq q T:=by
  have:D*a*(5*a)<=D*a*sq q T:=
   mul_le_mul_of_nonneg_left hT3.le (by positivity)
  linarith
 have hP:ZC D q a T:=⟨rfl,Qy,by linarith,by linarith⟩
 have hl:WC 𝒯 w D 4:=by
  have:=QaM hS hW (by norm_num) hD0 hgeo (by norm_num)
  norm_num at this;exact this
 have hC:=QcI (T:=T) hD rfl Qy hT3 (by linarith)
 set lam:=Real.exp (1/100) with hlamdef
 have hlam:1<lam:=Real.one_lt_exp_iff.mpr (by norm_num)
 have hlam2:lam^2=Real.exp (1/50):=by
  rw[hlamdef,<-Real.exp_nat_mul];norm_num
 have hcap:4*lam*(lam-1)*a<=(lam^2-1)*sq q T:=by
  have h1:0<=lam-1:=by linarith
  have:(lam^2-1)*sq q T=(lam-1)*((lam+1)*sq q T):=by ring
  rw[this,show 4*lam*(lam-1)*a=(lam-1)*(4*lam*a) by ring]
  apply mul_le_mul_of_nonneg_left _ h1;linarith[mul_le_mul_of_nonneg_left hT3.le (by linarith:(0:ℝ)<=lam+1),mul_pos Qy (by linarith:(0:ℝ)<lam)]
 set r0':=a*(501/100*(Real.exp (1/50)-1)
  +4*Real.exp (1/100)*(Real.exp (1/100)-1)*Λ) with hr0'
 have hr0:Q3 q a lam T 0<=r0':=by
  refine(min_le_right _ _).trans ?_;unfold UG;have hs00:sq q 0=1:=by simp[T9Eq.sq]
  rw[hs00,div_one,Nat.cast_zero,sub_zero,hlam2]
  have he2:0<=Real.exp (1/50)-1:=by
   have:=Real.one_lt_exp_iff.mpr (show (0:ℝ)<1/50 by norm_num);linarith
  have h1:sq q T*(Real.exp (1/50)-1)<=501/100*a*(Real.exp (1/50)-1):=
   mul_le_mul_of_nonneg_right hsT501 he2
  have h2:4*lam*(lam-1)*q*a*T<=4*lam*(lam-1)*a*Λ:=by
   have:0<=4*lam*(lam-1)*a:=by
    have:0<=lam-1:=by linarith
    positivity
   have:=mul_le_mul_of_nonneg_left hTq this;linarith
  rw[hr0'];linarith
 have hr00:0<=Q3 q a lam T 0:=Z4 hq0.le (by linarith) Qy.le hlam.le (Nat.zero_le _)
 set n:=Fintype.card κw with hn
 have hn4:(0:ℝ)<4*((n:ℝ)+1):=by positivity
 have hlog4:0<=Real.log (4*((n:ℝ)+1)):=
  Real.log_nonneg (by have:(0:ℝ)<=n:=Nat.cast_nonneg _;linarith)
 set X:=50*Dw*r0'+100*Real.log (4*((n:ℝ)+1)) with hX
 have hX0:0<=X:=by
  have:0<=r0':=le_trans hr00 hr0;positivity
 set K:= ⌈X⌉₊ with hK
 have hfail:WJ α ι D q a Λ (1/1000) (4/25) (961/100) T<1/2:=by
  unfold WJ;have hα:=hS.Qbd;have hι:=hS.Qeh
  have hT:(T:ℝ)+1<=17*D^2*L:=by
   have e:(T:ℝ)=((T:ℝ)*q)*(16*D^2):=by rw[hqdef];field_simp
   have h1:((T:ℝ)*q)*(16*D^2)<=L*(16*D^2):=
    mul_le_mul_of_nonneg_right (hTq.trans hΛL) (by positivity)
   linarith[mul_le_mul (one_le_pow₀ hD1:(1:ℝ)<=D^2) hL (by norm_num) (by positivity)]
  have hXE:19/4*L<=(1-1/1000)^2*a^2*D/(2*bk (4/25)*(961/100)):=by
   rw[mul_assoc ((1-1/1000)^2),ha2];unfold bk;rw[le_div_iff₀ (by norm_num)]
   linarith
  have hXY:4*L<=D*sq q T/(480*Λ):=by
   rw[le_div_iff₀ (by positivity)]
   have h1:4*L*(480*Λ)<=4*L*(480*L):=by linarith[mul_le_mul_of_nonneg_left hΛL (by linarith:(0:ℝ)<=L)]
   have h2:5*a*D<=D*sq q T:=by linarith[mul_le_mul_of_nonneg_left hT3.le hD0.le]
   linarith
  have hXW:4*L<=a*D/(176*Λ):=by
   rw[le_div_iff₀ (by positivity)]
   linarith[mul_le_mul_of_nonneg_left hΛL (by linarith:(0:ℝ)<=L)]
  have hD3:D^3=Real.exp (3*L):=by
   rw[hDL,<-Real.exp_nat_mul];norm_num
  have hD4:D^4=Real.exp (4*L):=by
   rw[hDL,<-Real.exp_nat_mul];norm_num
  have QO:=Qcn L hL;have hb2:=QcM L hL;have hT0:(0:ℝ)<=(T:ℝ)+1:=by positivity
  have hcα:(0:ℝ)<=Fintype.card α:=Nat.cast_nonneg _;have hcι:(0:ℝ)<=Fintype.card ι:=Nat.cast_nonneg _
  have t1:((T:ℝ)+1)*(2*(Fintype.card α:ℝ)*Real.exp (-((1-1/1000)^2*a^2
    *D/(2*bk (4/25)*(961/100)))))<=1/8:=by
   have h1:Real.exp (-((1-1/1000)^2*a^2*D/(2*bk (4/25)*(961/100))))
      <=Real.exp (-(19/4*L)):=Real.exp_le_exp.mpr (by linarith)
   have h2:((T:ℝ)+1)*(2*(Fintype.card α:ℝ))<=(17*D^2*L)*(16*D^2):=
    mul_le_mul hT (by linarith) (by positivity) (by positivity)
   have h3:(17*D^2*L)*(16*D^2)*Real.exp (-(19/4*L))
     =272*L*Real.exp (-(3/4*L)):=by
    have:D^2*D^2=D^4:=by ring
    rw[show (17*D^2*L)*(16*D^2)=272*L*(D^2*D^2) by ring,this,hD4,
     mul_assoc,<-Real.exp_add]
    ring_nf
   have h4:272*L*Real.exp (-(3/4*L))<=1/8:=by
    have e:Real.exp (-(3/4*L))*Real.exp (3*L/4)=1:=by
     rw[<-Real.exp_add];ring_nf;simp
    have:=Real.exp_pos (-(3/4*L));linarith[mul_le_mul_of_nonneg_right QO this.le]
   calc ((T:ℝ)+1)*(2*(Fintype.card α:ℝ)*Real.exp (-((1-1/1000)^2*a^2
         *D/(2*bk (4/25)*(961/100)))))
     =((T:ℝ)+1)*(2*(Fintype.card α:ℝ))*Real.exp (-((1-1/1000)^2*a^2
         *D/(2*bk (4/25)*(961/100)))):=by ring
    _<=(17*D^2*L)*(16*D^2)*Real.exp (-(19/4*L)):=
         mul_le_mul h2 h1 (Real.exp_pos _).le (by positivity)
    _<=1/8:=by rw[h3];exact h4
  have tY: ∀Z:ℝ,4*L<=Z->
    ((T:ℝ)+1)*((Fintype.card ι:ℝ)*Real.exp (-Z))<=1/8:=by
   intro Z hZ
   have h1:Real.exp (-Z)<=Real.exp (-(4*L)):=Real.exp_le_exp.mpr (by linarith)
   have h2:((T:ℝ)+1)*(Fintype.card ι:ℝ)<=(17*D^2*L)*(4*D):=
    mul_le_mul hT hι (by positivity) (by positivity)
   have h3:(17*D^2*L)*(4*D)*Real.exp (-(4*L))=68*L*Real.exp (-L):=by
    rw[show (17*D^2*L)*(4*D)=68*L*D^3 by ring,hD3,mul_assoc,
      <-Real.exp_add]
    ring_nf
   have h4:68*L*Real.exp (-L)<=1/8:=by
    have e:Real.exp (-L)*Real.exp L=1:=by rw[<-Real.exp_add];simp
    have:=Real.exp_pos (-L);linarith[mul_le_mul_of_nonneg_right hb2 this.le]
   calc ((T:ℝ)+1)*((Fintype.card ι:ℝ)*Real.exp (-Z))
     =((T:ℝ)+1)*(Fintype.card ι:ℝ)*Real.exp (-Z):=by ring
    _<=(17*D^2*L)*(4*D)*Real.exp (-(4*L)):=
         mul_le_mul h2 h1 (Real.exp_pos _).le (by positivity)
    _<=1/8:=by rw[h3];exact h4
  have t2:=tY _ hXY;have t3:=tY _ hXW;rw[mul_add,mul_add];linarith
 have hwin: ∑j,Real.sqrt (1+Q3 q a lam T 0)^(M j).card/lam^K<=1/4:=by
  have hterm: ∀j,Real.sqrt (1+Q3 q a lam T 0)^(M j).card/lam^K
     <=1/(4*((n:ℝ)+1)):=by
   intro j
   set r:=Q3 q a lam T 0 with hr
   have hsq:Real.sqrt (1+r)<=Real.exp (r/2):=by
    have e:Real.exp (r/2)^2=Real.exp r:=by
     rw[<-Real.exp_nat_mul];ring_nf
    rw[Real.sqrt_le_left (Real.exp_pos _).le,e];linarith[Real.add_one_le_exp r]
   have h1:Real.sqrt (1+r)^(M j).card<=Real.exp (Dw*r0'/2):=by
    refine(pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq _).trans ?_;rw[<-Real.exp_nat_mul];apply Real.exp_le_exp.mpr;have hm:=hMw j
    have:((M j).card:ℝ)*(r/2)<=Dw*(r0'/2):=
     mul_le_mul hm (by linarith) (by linarith) hDw
    linarith
   have h2:lam^K=Real.exp ((K:ℝ)/100):=by
    rw[hlamdef,<-Real.exp_nat_mul];congr 1;ring
   have h3:X<=(K:ℝ):=Nat.le_ceil X
   rw[h2,div_le_div_iff₀ (Real.exp_pos _) hn4]
   have h4:Real.exp (Dw*r0'/2)*(4*((n:ℝ)+1))<=Real.exp (X/100):=by
    have e:X/100=Dw*r0'/2+Real.log (4*((n:ℝ)+1)):=by rw[hX];ring
    rw[e,Real.exp_add,Real.exp_log hn4]
   have h5:Real.exp (X/100)<=Real.exp ((K:ℝ)/100):=
    Real.exp_le_exp.mpr (by linarith)
   have h6:=mul_le_mul_of_nonneg_right h1 hn4.le
   linarith
  calc ∑j,Real.sqrt (1+Q3 q a lam T 0)^(M j).card/lam^K
     <= ∑_j:κw,1/(4*((n:ℝ)+1)):=Finset.sum_le_sum λ j _=>hterm j
   _=(n:ℝ)/(4*((n:ℝ)+1)):=by
        rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hn];ring
   _<=1/4:=by
        rw[div_le_div_iff₀ hn4 (by norm_num)];linarith
 obtain⟨P,hP1,hP2,hdeg,hwb⟩:=Qad hS hP hW hl hC Λ hΛ1 hTq M hM2 hlam hcap K
  (by linarith)
 refine⟨P,hP1,hP2,λ v=>(hdeg v).trans ?_,λ j=> ?_⟩
 · unfold δG
   rw[<-hadef,<-hΛdef]
   have h1:5*D*sq q T<=5*D*(501/100*a):=
    mul_le_mul_of_nonneg_left hsT501 (by positivity)
   have h2:D*(10*q*a*T)<=D*(10*a*Λ):=by
    apply mul_le_mul_of_nonneg_left _ hD0.le;have:=mul_le_mul_of_nonneg_left hTq (by positivity:(0:ℝ)<=10*a)
    linarith
   have h3:0<=D*a:=by positivity
   linarith[sq_nonneg L]
 · have h1:=hwb j
   have h2:(K:ℝ)<X+1:=Nat.ceil_lt_add_one hX0
   have h3:(((M j).filter (λ e=> ∀f∈P,e∉f)).card:ℝ)<K:=by exact_mod_cast h1
   have e:WbG D Dw (n:ℝ)=X+1:=by
    unfold WbG;rw[<-hadef,<-hΛdef,hX,hr0'];ring
   rw[e];linarith
end Qea
end Qa.Qb.T9G
end
section
namespace Qa.Qb.T9G
open Finset Qa.Qb.T9 Qa.Qb.T9Eq
section QdN
variable {X : Type} [Fintype X] [DecidableEq X] {D : SimpleGraph X} [DecidableRel D.Adj]
omit [Fintype X] in
lemma no_four {t:Finset X} (h3:t.card=3) {a b c d:X} (hab:a≠b) (hac:a≠c)
  (had:a≠d) (hbc:b≠c) (hbd:b≠d) (hcd:c≠d) (ha:a∈t) (hb:b∈t)
  (hc:c∈t) (hd:d∈t):False:=by
 have h4:({a,b,c,d}:Finset X).card=4:=by
  rw[Finset.card_insert_of_notMem (by simp[hab,hac,had]),
   Finset.card_insert_of_notMem (by simp[hbc,hbd]),
   Finset.card_insert_of_notMem (by simp[hcd])]
  simp
 have hs:({a,b,c,d}:Finset X)⊆t:=by
  intro z hz;simp only[Finset.mem_insert,Finset.mem_singleton] at hz;rcases hz with rfl | rfl | rfl | rfl<;>assumption
 have:=Finset.card_le_card hs
 omega
theorem Qda {𝒯:Finset (Finset X)}
  (hT: ∀t∈𝒯,t.card=3/\ ∀x∈t,∀y∈t,x≠y->D.Adj x y):
  Geo (𝒯.image (Qm D)) 2:=by
 classical
 intro e F hF
 obtain⟨t,ht,rfl⟩:=Finset.mem_image.mp hF
 obtain⟨h3,hcl⟩:=hT t ht
 have hcard:=WW (D:=D) h3 hcl
 suffices hg0: ∃g0∈Qm D t,g0∉(Qm D t).filter
   (λ g=>g≠e/\ ∃f'∈𝒯.image (Qm D),e∈f'/\g∈f') by
  obtain⟨g0,hg0,hn⟩:=hg0
  have hsub:(Qm D t).filter (λ g=>g≠e/\ ∃f'∈𝒯.image (Qm D),e∈f'/\g∈f')
    ⊆(Qm D t).erase g0:=by
   intro g hg
   exact Finset.mem_erase.mpr ⟨λ h=>hn (h▸hg),(Finset.mem_filter.mp hg).1⟩
  have:=Finset.card_le_card hsub
  rw[Finset.card_erase_of_mem hg0,hcard] at this
  exact this
 by_cases heF:e∈Qm D t
 ·exact⟨e,heF,λ h=>(Finset.mem_filter.mp h).2.1 rfl⟩
 obtain⟨e,he⟩:=e
 induction e using Sym2.ind with
 | _ u v=>
 have huv:u≠v:=D.ne_of_adj he
 have hnb: ¬(u∈t/\v∈t):=λ h=>heF ((Qp he).mpr h)
 have hab: ∃a∈t,∃b∈t,a≠b/\a≠u/\a≠v/\b≠u/\b≠v:=by
  by_cases hu:u∈t
  · have hv:v∉t:=λ hv=>hnb ⟨hu,hv⟩
    have hc:1<(t.erase u).card:=by
     have:=Finset.pred_card_le_card_erase (s:=t) (a:=u);omega
    obtain⟨a,ha,b,hb,hab⟩:=Finset.one_lt_card.mp hc
    refine⟨a,Finset.mem_of_mem_erase ha,b,Finset.mem_of_mem_erase hb,hab,
     Finset.ne_of_mem_erase ha,λ h=>hv (h▸Finset.mem_of_mem_erase ha),
     Finset.ne_of_mem_erase hb,λ h=>hv (h▸Finset.mem_of_mem_erase hb)⟩
  · by_cases hv:v∈t
    · have hc:1<(t.erase v).card:=by
       have:=Finset.pred_card_le_card_erase (s:=t) (a:=v);omega
      obtain⟨a,ha,b,hb,hab⟩:=Finset.one_lt_card.mp hc
      refine⟨a,Finset.mem_of_mem_erase ha,b,Finset.mem_of_mem_erase hb,hab,
       λ h=>hu (h▸Finset.mem_of_mem_erase ha),Finset.ne_of_mem_erase ha,
       λ h=>hu (h▸Finset.mem_of_mem_erase hb),Finset.ne_of_mem_erase hb⟩
    · have hc:1<t.card:=by omega
      obtain⟨a,ha,b,hb,hab⟩:=Finset.one_lt_card.mp hc
      exact⟨a,ha,b,hb,hab,λ h=>hu (h▸ha),λ h=>hv (h▸ha),
       λ h=>hu (h▸hb),λ h=>hv (h▸hb)⟩
 obtain⟨a,ha,b,hb,hne,hau,hav,hbu,hbv⟩:=hab
 have hadj:s(a,b)∈D.edgeSet:=hcl a ha b hb hne
 refine⟨⟨s(a,b),hadj⟩,(Qp hadj).mpr ⟨ha,hb⟩,λ hmem=> ?_⟩
 obtain⟨F',hF',he',hg'⟩:=(Finset.mem_filter.mp hmem).2.2
 obtain⟨t',ht',rfl⟩:=Finset.mem_image.mp hF'
 have h1:=(Qp he).mp he'
 have h2:=(Qp hadj).mp hg'
 exact no_four (hT t' ht').1 huv (Ne.symm hau) (Ne.symm hbu) (Ne.symm hav) (Ne.symm hbv) hne
  h1.1 h1.2 h2.1 h2.2
theorem sys_hat (m:ℕ) {𝒯:Finset (Finset X)} {ω:Finset X->ℝ}
  (hm:1<=m) (hX:Fintype.card X<=4*m)
  (hT: ∀t∈𝒯,t.card=3/\ ∀x∈t,∀y∈t,x≠y->D.Adj x y)
  (QF: ∀t∈𝒯,0<=ω t/\ω t<=8/m)
  (hsum: ∀x y,D.Adj x y-> ∑t∈𝒯.filter (λ t=>x∈t/\y∈t),ω t=1):
  Qt (𝒯.image (Qm D)) (W1 D 𝒯 ω) (Nx D) (m:ℝ):=by
 have hinj: ∀t∈𝒯,∀t'∈𝒯,Qm D t=Qm D t'->t=t':=by
  intro t ht t' ht' h;refine Finset.eq_of_subset_of_card_le (hat_sub (hT t ht).1 (hT t ht).2 h.le) ?_;rw[(hT t ht).1,(hT t' ht').1]
 have hwh: ∀t∈𝒯,W1 D 𝒯 ω (Qm D t)=ω t:=by
  intro t ht;unfold W1
  have:𝒯.filter (λ t'=>Qm D t'=Qm D t)={t}:=by
   ext t';simp only[Finset.mem_filter,Finset.mem_singleton];constructor
   ·rintro⟨h1,h2⟩;exact hinj t' h1 t ht h2
   ·rintro rfl;exact⟨ht,rfl⟩
  rw[this,Finset.sum_singleton]
 have hm1:(1:ℝ)<=m:=by exact_mod_cast hm
 have hXr:(Fintype.card X:ℝ)<=4*m:=by exact_mod_cast hX
 refine⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,hXr,hm1⟩
 · intro F hF
   obtain⟨t,ht,rfl⟩:=Finset.mem_image.mp hF
   exact WW (hT t ht).1 (hT t ht).2
 · intro F hF F' hF' g h hgh hg hh hg' hh'
   obtain⟨t,ht,rfl⟩:=Finset.mem_image.mp hF
   obtain⟨t',ht',rfl⟩:=Finset.mem_image.mp hF'
   obtain⟨g,hge⟩:=g
   obtain⟨h,hhe⟩:=h
   induction g using Sym2.ind with
   | _ p r=>
    induction h using Sym2.ind with
    | _ p' r'=>
     rw[Qp] at hg hh hg' hh';have hne:s(p,r)≠s(p',r'):=λ hc=>hgh (Subtype.ext hc)
     rw[QbJ (hT t ht).1 (hT t' ht').1 (D.ne_of_adj hge) (D.ne_of_adj hhe) hne
      hg.1 hg.2 hh.1 hh.2 hg'.1 hg'.2 hh'.1 hh'.2]
 · intro F hF
   obtain⟨t,ht,rfl⟩:=Finset.mem_image.mp hF
   rw[hwh t ht];exact(QF t ht).1
 · intro F hF
   obtain⟨t,ht,rfl⟩:=Finset.mem_image.mp hF
   rw[hwh t ht];exact(QF t ht).2
 · rintro⟨e,he⟩
   induction e using Sym2.ind with
   | _ p r=>
    rw[Finset.filter_image,Finset.sum_image (λ t ht t' ht' h=>
     hinj t (Finset.mem_filter.mp ht).1 t' (Finset.mem_filter.mp ht').1 h)]
    rw[<-hsum p r he]
    have:𝒯.filter (λ t=>(⟨s(p,r),he⟩:D.edgeSet)∈Qm D t)
      =𝒯.filter (λ t=>p∈t/\r∈t):=by
     ext t;simp only[Finset.mem_filter,Qp]
    rw[this];exact Finset.sum_congr rfl λ t ht=>hwh t (Finset.mem_filter.mp ht).1
 · intro v F hF
   obtain⟨t,ht,rfl⟩:=Finset.mem_image.mp hF
   obtain⟨h3,hcl⟩:=hT t ht
   have hc:1<(t.erase v).card:=by
    have:=Finset.pred_card_le_card_erase (s:=t) (a:=v);omega
   obtain⟨a,ha,b,hb,hab⟩:=Finset.one_lt_card.mp hc
   have hadj:s(a,b)∈D.edgeSet:=
    hcl a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
   have he0:(⟨s(a,b),hadj⟩:D.edgeSet)∈Qm D t:=
    (Qp hadj).mpr ⟨Finset.mem_of_mem_erase ha,Finset.mem_of_mem_erase hb⟩
   have hsub:Qm D t∩Nx D v⊆(Qm D t).erase ⟨s(a,b),hadj⟩:=by
    intro e he;rw[Finset.mem_inter] at he;refine Finset.mem_erase.mpr ⟨?_,he.1⟩;rintro rfl;rcases (Wk hadj).mp he.2 with h | h
    ·exact Finset.ne_of_mem_erase ha h.symm
    ·exact Finset.ne_of_mem_erase hb h.symm
   have:=Finset.card_le_card hsub
   rw[Finset.card_erase_of_mem he0,WW h3 hcl] at this
   exact this
 · intro v
   have:((Nx D v).card:ℝ)<=Fintype.card X:=by exact_mod_cast Qbj v
   linarith
 · have h1:Fintype.card D.edgeSet=D.edgeFinset.card:=by
    rw[SimpleGraph.edgeFinset,Set.toFinset_card]
   have h2:=D.card_edgeFinset_le_card_choose_two
   have h3:(D.edgeFinset.card:ℝ)<=((Fintype.card X).choose 2:ℕ):=by
    exact_mod_cast h2
   rw[Nat.cast_choose_two] at h3;rw[h1];have h0:(0:ℝ)<=Fintype.card X:=Nat.cast_nonneg _;nlinarith
noncomputable def Qd2 (D:SimpleGraph X) [DecidableRel D.Adj] (c:X) (Wn:Finset X):
  Finset D.edgeSet:=(Nx D c).filter (λ e=>ZE D c e∈Wn)
theorem QbP (c:X) (Wn:Finset X):(Qd2 D c Wn).card<=Wn.card:=by
 refine Finset.card_le_card_of_injOn (ZE D c) (λ e he=>(Finset.mem_filter.mp he).2) ?_;intro e1 h1 e2 h2 h;have m1:c∈e1.1:=(Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2;have m2:c∈e2.1:=(Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2;apply Subtype.ext;rw[<-Qx m1,<-Qx m2,h]
theorem t9_windowG (m:ℕ) (κw:Type) [Fintype κw] (ctr:κw->X) (Wn:κw->Finset X)
  (Dw:ℝ) (𝒯:Finset (Finset X)) (ω:Finset X->ℝ)
  (hm:2^80<=m) (hX:Fintype.card X<=4*m) (hDw:0<=Dw)
  (hWn: ∀j,((Wn j).card:ℝ)<=Dw)
  (hT: ∀t∈𝒯,t.card=3/\ ∀x∈t,∀y∈t,x≠y->D.Adj x y)
  (QF: ∀t∈𝒯,0<=ω t/\ω t<=2/m)
  (hsum: ∀x y,D.Adj x y-> ∑t∈𝒯.filter (λ t=>x∈t/\y∈t),ω t=1):
  ∃𝒮⊆𝒯,(∀s∈𝒮,∀s'∈𝒮,s≠s'->(s∩s').card<=1)/\
  (∀x,({y | D.Adj x y/\ ∀s∈𝒮,¬(x∈s/\y∈s)}.ncard:ℝ)<=δG (m:ℝ))/\
  ∀j,({y | y∈Wn j/\D.Adj (ctr j) y/\ ∀s∈𝒮,¬(ctr j∈s/\y∈s)}.ncard:ℝ)<=
   WbG (m:ℝ) Dw (Fintype.card κw):=by
 classical
 have hm1:1<=m:=le_trans Nat.one_le_two_pow hm
 have hm0:(0:ℝ)< m:=by exact_mod_cast hm1
 have hm':(2:ℝ)^80<=(m:ℝ):=by exact_mod_cast hm
 have hω8: ∀t∈𝒯,0<=ω t/\ω t<=8/m:=λ t ht=>
  ⟨(QF t ht).1,(QF t ht).2.trans (by gcongr;norm_num)⟩
 have hS:=sys_hat m hm1 hX hT hω8 hsum
 have hinj: ∀t∈𝒯,∀t'∈𝒯,Qm D t=Qm D t'->t=t':=by
  intro t ht t' ht' h;refine Finset.eq_of_subset_of_card_le (hat_sub (hT t ht).1 (hT t ht).2 h.le) ?_;rw[(hT t ht).1,(hT t' ht').1]
 have hwh: ∀t∈𝒯,W1 D 𝒯 ω (Qm D t)=ω t:=by
  intro t ht;unfold W1
  have:𝒯.filter (λ t'=>Qm D t'=Qm D t)={t}:=by
   ext t';simp only[Finset.mem_filter,Finset.mem_singleton];constructor
   ·rintro⟨h1,h2⟩;exact hinj t' h1 t ht h2
   ·rintro rfl;exact⟨ht,rfl⟩
  rw[this,Finset.sum_singleton]
 have hW:Zz (𝒯.image (Qm D)) (W1 D 𝒯 ω) (m:ℝ) 2:=by
  intro F hF;obtain⟨t,ht,rfl⟩:=Finset.mem_image.mp hF;rw[hwh t ht];exact(QF t ht).2
 set Mw:κw->Finset D.edgeSet:=λ j=>Qd2 D (ctr j) (Wn j) with hMwdef
 have hMw: ∀j,((Mw j).card:ℝ)<=Dw:=λ j=>
  le_trans (by exact_mod_cast QbP (D:=D) (ctr j) (Wn j)) (hWn j)
 have hM2: ∀j,∀f∈𝒯.image (Qm D),(f∩Mw j).card<=2:=by
  intro j f hf;refine le_trans (Finset.card_le_card ?_) (hS.J7 (ctr j) f hf);intro e he;rw[Finset.mem_inter] at he⊢;exact⟨he.1,(Finset.mem_filter.mp he.2).1⟩
 obtain⟨P,hP1,hP2,hP3,hP4⟩:=QeB (m:ℝ) hm' hS hW (Qda hT) Mw hM2 Dw hDw hMw
 refine⟨𝒯.filter (λ t=>Qm D t∈P),Finset.filter_subset _ _, ?_, ?_, ?_⟩
 · intro s hs s' hs' hne
   obtain⟨hs1,hs2⟩:=Finset.mem_filter.mp hs
   obtain⟨hs1',hs2'⟩:=Finset.mem_filter.mp hs'
   by_contra hcon
   push Not at hcon
   obtain⟨p,hp,r,hr,hpr⟩:=Finset.one_lt_card.mp hcon
   rw[Finset.mem_inter] at hp hr
   have hadj:s(p,r)∈D.edgeSet:=(hT s hs1).2 p hp.1 r hr.1 hpr
   have h1:=(Qp (t:=s) hadj).mpr ⟨hp.1,hr.1⟩
   have h2:=(Qp (t:=s') hadj).mpr ⟨hp.2,hr.2⟩
   have hd: ¬Disjoint (Qm D s) (Qm D s'):=
    Finset.not_disjoint_iff.mpr ⟨_,h1,h2⟩
   have heq:Qm D s=Qm D s':=by
    by_contra hc;exact hd (hP2 _ hs2 _ hs2' hc)
   exact hne (hinj s hs1 s' hs1' heq)
 · intro x
   have key: ∀S':Finset D.edgeSet,
     (∀y,D.Adj x y->(∀s∈𝒯.filter (λ t=>Qm D t∈P),¬(x∈s/\y∈s))->
      ∃e∈S',ZE D x e=y)->
     ({y | D.Adj x y/\ ∀s∈𝒯.filter (λ t=>Qm D t∈P),¬(x∈s/\y∈s)}.ncard:ℝ)
       <=S'.card:=by
    intro S' hS'
    have hfin:{y | D.Adj x y/\ ∀s∈𝒯.filter (λ t=>Qm D t∈P),¬(x∈s/\y∈s)}
      ⊆ ↑(S'.image (ZE D x)):=by
     intro y hy
     obtain⟨e,he,rfl⟩:=hS' y hy.1 hy.2
     exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ he)
    have h1:=Set.ncard_le_ncard hfin (Finset.finite_toSet _)
    rw[Set.ncard_coe_finset] at h1
    exact_mod_cast h1.trans Finset.card_image_le
   refine(key _ ?_).trans (hP3 x)
   intro y hy hs
   refine⟨⟨s(x,y),hy⟩,Finset.mem_filter.mpr ⟨(Wk _).mpr (Or.inl rfl), ?_⟩, ?_⟩
   · intro F hF hmem
     obtain⟨t,ht,rfl⟩:=Finset.mem_image.mp (hP1 hF)
     exact hs t (Finset.mem_filter.mpr ⟨ht,hF⟩) ((Qp _).mp hmem)
   · have h1:x∈(⟨s(x,y),hy⟩:D.edgeSet).1:=Sym2.mem_mk_left x y
     have h2:=Qx (D:=D) h1
     exact Sym2.congr_right.mp h2
 · intro j
   set c:=ctr j with hc
   have hfin:{y | y∈Wn j/\D.Adj c y/\ ∀s∈𝒯.filter (λ t=>Qm D t∈P),¬(c∈s/\y∈s)}
     ⊆ ↑(((Mw j).filter (λ e=> ∀F∈P,e∉F)).image (ZE D c)):=by
    intro y hy
    obtain⟨hyW,hy,hs⟩:=hy
    have h1:c∈(⟨s(c,y),hy⟩:D.edgeSet).1:=Sym2.mem_mk_left c y
    have hoth:ZE D c ⟨s(c,y),hy⟩=y:=Sym2.congr_right.mp (Qx (D:=D) h1)
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨s(c,y),hy⟩, ?_,hoth⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Wk _).mpr (Or.inl rfl), ?_⟩, ?_⟩
    ·rw[hoth];exact hyW
    · intro F hF hmem
      obtain⟨t,ht,rfl⟩:=Finset.mem_image.mp (hP1 hF)
      exact hs t (Finset.mem_filter.mpr ⟨ht,hF⟩) ((Qp _).mp hmem)
   have h1:=Set.ncard_le_ncard hfin (Finset.finite_toSet _)
   rw[Set.ncard_coe_finset] at h1
   have h2:=h1.trans Finset.card_image_le
   have h3:({y | y∈Wn j/\D.Adj c y/\ ∀s∈𝒯.filter (λ t=>Qm D t∈P),¬(c∈s/\y∈s)}.ncard:ℝ)
      <=(((Mw j).filter (λ e=> ∀F∈P,e∉F)).card:ℝ):=by exact_mod_cast h2
   exact h3.trans (hP4 j)
end QdN
end Qa.Qb.T9G
end
section
section T11Suppfile
open Finset
namespace Qa.Qb.Cut
def Qai:Prop:=
 ∀(δ κ r:ℝ),0<=δ->δ<=4/25->0<κ->3*r<κ->
 2*r<=(1-2*δ)*(κ-3*r)->κ-r<=2*(1-2*δ)*(κ-3*r)->
 ∀(V:Type) [Fintype V] [DecidableEq V] (H:SimpleGraph V) [DecidableRel H.Adj] (Δ:ℕ)
 (P:V->Finset (Fin Δ)) (Qc:Bool) (side:V->Bool),
 let bal:(V->V->Prop)->(V->Fin Δ->Prop)->Prop:=λ E C=>
 (∀v,{w | E v w}.ncard={c | C v c}.ncard)/\ ∀c,if Qc then
 {v | side v/\C v c}.ncard={v | side v=false/\C v c}.ncard else Even {v | C v c}.ncard
 (Qc-> ∀u v,H.Adj u v->side u≠side v)->
 Zs H Qc side κ->
 bal H.Adj (λ v c=>c∈P v)->
 (∀v,(Δ:ℝ)<=(P v).card+δ*Δ)->
 (∀c,({v | (Qc->side v)/\c∉P v}.ncard:ℝ)<=r/\
  ({v | (Qc->side v=false)/\c∉P v}.ncard:ℝ)<=r)->
 ∃w:V->V->Fin Δ->ℝ,
 (∀u v c,0<=w u v c/\w u v c<=2/Δ/\w u v c=w v u c/\
 (w u v c≠0->H.Adj u v/\c∈P u/\c∈P v))/\
 (∀u v,H.Adj u v-> ∑c,w u v c=1)/\ ∀v c,c∈P v-> ∑u,w u v c=1
end Qa.Qb.Cut
namespace Jx
open Jq Qa5
section Main
variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
 {Δ:ℕ} (P:V->Finset (Fin Δ)) (side:V->Bool)
structure Qi (δ κ r:ℝ):Prop where
 Zh:0<=δ
 QD:δ<=4/25
 QG:0<κ
 We:(0:ℝ)<Δ
 Qc: ∀u v,H.Adj u v->side u≠side v
 cut: ∀S:Finset V,κ*min (S.card:ℝ) (Sᶜ.card:ℝ)<=Qr H S
 deg: ∀v,(univ.filter (H.Adj v)).card=(P v).card
 col: ∀c,(univ.filter (λ v=>side v=true/\c∈P v)).card
   =(univ.filter (λ v=>side v=false/\c∈P v)).card
 PΔ: ∀v,(Δ:ℝ)<=(P v).card+δ*Δ
 J1: ∀c,((univ.filter (λ v=>side v=true/\c∉P v)).card:ℝ)<=r
 Qbm: ∀c,((univ.filter (λ v=>side v=false/\c∉P v)).card:ℝ)<=r
 WT:3*r<κ
variable {H P side}
variable {δ κ r : ℝ}
lemma Qi.r0 (h:Qi H P side δ κ r):0<=r:=by
 have hΔ:0<Δ:=by exact_mod_cast h.We
 exact le_trans (Nat.cast_nonneg _) (h.J1 ⟨0,hΔ⟩)
lemma Qi.QcY (h:Qi H P side δ κ r):0<1-2*δ:=by
 have:=h.QD;linarith
lemma Qi.ZV (h:Qi H P side δ κ r):0<(1-2*δ)*Δ:=
 mul_pos h.QcY h.We
lemma Qi.Qau (h:Qi H P side δ κ r):0<κ-r:=by
 have:=h.r0;have:=h.WT;have:=h.QG;linarith
lemma Qi.QdP (h:Qi H P side δ κ r) (v:V):(1-2*δ)*Δ<=(P v).card:=by
 have:=h.PΔ v;have:=h.Zh;have:=h.We;nlinarith
lemma Qi.d_pos (h:Qi H P side δ κ r) (v:V):(0:ℝ)<(P v).card:=
 lt_of_lt_of_le h.ZV (h.QdP v)
lemma Qi.Qbl (h:Qi H P side δ κ r) (a b:V):
  (1-2*δ)*(Δ:ℝ)<=Qd.nn P a b:=by
 have h1:=Finset.card_union_add_card_inter (P a) (P b)
 have h2:(P a∪P b).card<=Δ:=by
  simpa using Finset.card_le_univ (P a∪P b)
 have h1':((P a).card:ℝ)+(P b).card=(P a∪P b).card+(P a∩P b).card:=by
  exact_mod_cast h1.symm
 have h2':((P a∪P b).card:ℝ)<=Δ:=by exact_mod_cast h2
 have:=h.PΔ a;have:=h.PΔ b
 unfold Qd.nn;linarith
lemma Qi.Zt (h:Qi H P side δ κ r) (a b:V):0<Qd.nn P a b:=
 lt_of_lt_of_le h.ZV (h.Qbl a b)
lemma Qbf (a b:V):Qd.nn P a b<=(P b).card:=by
 unfold Qd.nn;exact_mod_cast Finset.card_le_card Finset.inter_subset_right
lemma Qi.Zb (h:Qi H P side δ κ r) (v:V) (c:Fin Δ):
  (((univ:Finset V).filter (λ u=>H.Adj u v/\c∉P u)).card:ℝ)<=r:=by
 cases hv:side v
 · refine le_trans ?_ (h.J1 c)
   refine Nat.cast_le.mpr (Finset.card_le_card λ u hu=> ?_)
   simp only[mem_filter,mem_univ,true_and] at hu⊢
   have:=h.Qc u v hu.1
   refine⟨?_,hu.2⟩
   rw[hv] at this;simpa using this
 · refine le_trans ?_ (h.Qbm c)
   refine Nat.cast_le.mpr (Finset.card_le_card λ u hu=> ?_)
   simp only[mem_filter,mem_univ,true_and] at hu⊢
   have:=h.Qc u v hu.1
   refine⟨?_,hu.2⟩
   rw[hv] at this;simpa using this
lemma Qi.Qap (h:Qi H P side δ κ r) (v:V):
  ∑u,(if H.Adj u v then(QL P u v:ℝ) else 0)<=(P v).card*r:=by
 have e: ∀u,(if H.Adj u v then(QL P u v:ℝ) else 0)
   = ∑c∈P v,(if H.Adj u v/\c∉P u then(1:ℝ) else 0):=by
  intro u
  unfold QL
  rw[Finset.card_filter]
  push_cast
  by_cases hu:H.Adj u v
  ·simp[hu]
  ·simp[hu]
 simp_rw [e]
 rw[Finset.sum_comm]
 calc ∑c∈P v,∑u,(if H.Adj u v/\c∉P u then(1:ℝ) else 0)
    <= ∑c∈P v,r:=sum_le_sum λ c _=>by
       rw[Finset.sum_boole];exact h.Zb v c
  _=_:=by rw[sum_const,nsmul_eq_mul]
lemma Qi.WX (h:Qi H P side δ κ r) (u v:V):
  1/Qd.nn P u v-1/(P v).card=QL P u v/(Qd.nn P u v*(P v).card):=by
 have hn:=h.Zt u v
 have hd:=h.d_pos v
 have:=QaR (P:=P) u v
 field_simp
 linarith
lemma Qi.ZK (h:Qi H P side δ κ r) (u v:V):
  0<=1/Qd.nn P u v-1/(P v).card:=by
 rw[h.WX]
 have hn:=h.Zt u v
 have hd:=h.d_pos v
 positivity
lemma Qi.QaU (h:Qi H P side δ κ r) (u v:V):
  1/Qd.nn P u v-1/(P v).card<=QL P u v/((1-2*δ)*Δ*(P v).card):=by
 rw[h.WX]
 have hn:=h.Zt u v
 have hd:=h.d_pos v
 have hng:=h.Qbl u v
 have hD:(0:ℝ)<=QL P u v:=Nat.cast_nonneg _
 have:=h.ZV
 apply div_le_div_of_nonneg_left hD (by positivity)
 exact mul_le_mul_of_nonneg_right hng hd.le
lemma Qi.Qbq {w:V->V->Fin Δ->ℝ} (h:Qi H P side δ κ r) (hw:Qd.Inv H P w)
  (v:V): ∑c,Qd.res P w v c=0:=by
 unfold Qd.res
 rw[<-Finset.sum_filter,Finset.sum_sub_distrib]
 have e1: ∑x∈univ.filter (λ c=>c∈P v),(1:ℝ)=(P v).card:=by
  have:univ.filter (λ c=>c∈P v)=P v:=by ext;simp
  simp[this]
 have e2: ∑c∈univ.filter (λ c=>c∈P v),∑u,w u v c=(P v).card:=by
  have:univ.filter (λ c=>c∈P v)=P v:=by ext;simp
  rw[this,Finset.sum_comm]
  have: ∀u,∑c∈P v,w u v c=if H.Adj u v then 1 else 0:=by
   intro u;by_cases hu:H.Adj u v
   · rw[if_pos hu,<-hw.2.2 u v hu]
     exact Finset.sum_subset (subset_univ _) λ c _ hc=>hw.supp_right hc
   · rw[if_neg hu]
     exact sum_eq_zero λ c _=>hw.supp_adj hu
  simp only[this,Finset.sum_boole]
  have h2:univ.filter (λ u=>H.Adj u v)=univ.filter (H.Adj v):=by
   ext u;simp[H.adj_comm]
  rw[h2,h.deg v]
 rw[e1,e2,sub_self]
lemma Qi.QbG {w:V->V->Fin Δ->ℝ} (h:Qi H P side δ κ r) (hw:Qd.Inv H P w)
  (c:Fin Δ):Qd.sA side (Qd.res P w) c=Qd.sB side (Qd.res P w) c:=by
 unfold Qd.sA Qd.sB
 simp only[hw.res_eq,sum_sub_distrib]
 have e1: ∑v∈Qd.SA side,(if c∈P v then(1:ℝ) else 0)
   =((univ.filter (λ v=>side v=true/\c∈P v)).card:ℝ):=by
  rw[Finset.sum_boole,Finset.filter_filter]
 have e2: ∑v∈Qd.SB side,(if c∈P v then(1:ℝ) else 0)
   =((univ.filter (λ v=>side v=false/\c∈P v)).card:ℝ):=by
  rw[Finset.sum_boole,Finset.filter_filter]
 have cA: ∀v∈Qd.SA side,∑u,w u v c= ∑u∈Qd.SB side,w u v c:=by
  intro v hv;refine(Finset.sum_subset (subset_univ _) λ u _ hu=> ?_).symm;have hv':side v=true:=by simpa using hv
  have hu':side u=true:=by simpa using hu
  exact hw.supp_adj (λ hadj=>h.Qc u v hadj (by rw[hv',hu']))
 have cB: ∀v∈Qd.SB side,∑u,w u v c= ∑u∈Qd.SA side,w u v c:=by
  intro v hv;refine(Finset.sum_subset (subset_univ _) λ u _ hu=> ?_).symm;have hv':side v=false:=by simpa using hv
  have hu':side u=false:=by simpa using hu
  exact hw.supp_adj (λ hadj=>h.Qc u v hadj (by rw[hv',hu']))
 rw[e1,e2,sum_congr rfl cA,sum_congr rfl cB,h.col c]
 congr 1
 rw[Finset.sum_comm]
 refine sum_congr rfl λ u _=>sum_congr rfl λ v _=>hw.1 _ _ _
section QeA
def ZL (H:SimpleGraph V) (P:V->Finset (Fin Δ)) (c:Fin Δ):
  SimpleGraph {v:V//c∈P v}:=H.comap Subtype.val
instance Qew (c:Fin Δ):DecidableRel (ZL H P c).Adj:=
 λ a b=>inferInstanceAs (Decidable (H.Adj a.1 b.1))
lemma Wz (h:Qi H P side δ κ r) (c:Fin Δ) (S:Finset {v:V//c∈P v})
  (hS:S.card<=Sᶜ.card):
  (κ-r)*(S.card:ℝ)<=Qr (ZL H P c) S:=by
 classical
 let emb:{v:V//c∈P v} ↪V:=⟨Subtype.val,Subtype.val_injective⟩
 set S':Finset V:=S.map emb with hS'
 have hcard:S'.card=S.card:=Finset.card_map _
 have hsub:Sᶜ.map emb⊆S'ᶜ:=by
  intro y hy;simp only[mem_map,mem_compl,hS',emb] at hy⊢;obtain⟨a,ha,rfl⟩:=hy;rintro⟨b,hb,hba⟩;exact ha (by simpa[Subtype.ext hba] using hb)
 have hc2:Sᶜ.card<=S'ᶜ.card:=by
  calc Sᶜ.card=(Sᶜ.map emb).card:=(Finset.card_map _).symm
   _<=S'ᶜ.card:=Finset.card_le_card hsub
 have hmin:min (S'.card:ℝ) (S'ᶜ.card:ℝ)=S.card:=by
  rw[hcard];exact min_eq_left (by exact_mod_cast hS.trans hc2)
 have hcut:=h.cut S'
 rw[hmin] at hcut
 have hfin:S'ᶜ.filter (λ y=>c∈P y)=Sᶜ.map emb:=by
  ext y;simp only[mem_filter,mem_compl,mem_map,hS',emb];constructor
  · rintro⟨hy,hcy⟩
    refine⟨⟨y,hcy⟩, ?_,rfl⟩
    intro hyS
    exact hy ⟨⟨y,hcy⟩,hyS,rfl⟩
  · rintro⟨a,ha,rfl⟩
    refine⟨?_,a.2⟩
    rintro⟨b,hb,hba⟩
    exact ha (by simpa[Subtype.ext hba] using hb)
 have key:Qr H S'<=Qr (ZL H P c) S+r*S.card:=by
  unfold Qr;rw[hS',Finset.sum_map]
  have: ∀x∈S,(∑y∈(S.map emb)ᶜ,if H.Adj (emb x) y then(1:ℝ) else 0)
     <=(∑y∈Sᶜ,if(ZL H P c).Adj x y then(1:ℝ) else 0)+r:=by
   intro x _
   rw[<-hS',<-Finset.sum_filter_add_sum_filter_not _ (λ y=>c∈P y),hfin,Finset.sum_map]
   refine add_le_add (le_of_eq ?_) ?_
   · refine Finset.sum_congr rfl λ y _=> ?_
     rfl
   · rw[Finset.sum_boole]
     calc _<=(((univ:Finset V).filter (λ u=>H.Adj u x.1/\c∉P u)).card:ℝ):=by
           refine Nat.cast_le.mpr (Finset.card_le_card λ y hy=> ?_);simp only[mem_filter,mem_univ,true_and] at hy⊢;exact⟨(H.adj_comm _ _).mp hy.2,hy.1.2⟩
      _<=r:=h.Zb x.1 c
  calc _<= ∑x∈S,((∑y∈Sᶜ,if(ZL H P c).Adj x y then(1:ℝ) else 0)+r):=
        Finset.sum_le_sum this
   _=_:=by rw[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul];ring
 have hκS:0<=(S.card:ℝ):=Nat.cast_nonneg _
 nlinarith
lemma QcK (h:Qi H P side δ κ r) (c:Fin Δ) (S:Finset {v:V//c∈P v}):
  (κ-r)*min (S.card:ℝ) (Sᶜ.card:ℝ)<=Qr (ZL H P c) S:=by
 have hK:=h.Qau
 by_cases hS:S.card<=Sᶜ.card
 · rw[min_eq_left (by exact_mod_cast hS)]
   exact Wz h c S hS
 · push Not at hS
   rw[min_eq_right (by exact_mod_cast hS.le)]
   have:=Wz h c Sᶜ (by rw[compl_compl];exact hS.le)
   rwa[J8] at this
lemma Qbx (h:Qi H P side δ κ r) (c:Fin Δ) (R:ℝ) (hR:0<=R) (ρ:V->ℝ)
  (Zg: ∀v,c∉P v->ρ v=0) (hρ: ∀v, |ρ v| <=R)
  (hs: ∑v,sg side v*ρ v=0):
  ∃g:V->V->ℝ,(∀a b,g a b=g b a)/\
   (∀a b,¬(H.Adj a b/\c∈P a/\c∈P b)->g a b=0)/\
   (∀a b, |g a b| <=R/(κ-r))/\ ∀v,∑u,g u v=ρ v:=by
 classical
 have hK:=h.Qau
 have hbip: ∀u v:{v:V//c∈P v},(ZL H P c).Adj u v->(side u.1)≠side v.1:=
  λ u v huv=>h.Qc u.1 v.1 huv
 have hs': ∑x:{v:V//c∈P v},sg (λ x:{v:V//c∈P v}=>side x.1) x*ρ x.1=0:=by
  rw[<-hs,<-Finset.sum_filter_add_sum_filter_not univ (λ v=>c∈P v)
   (λ v=>sg side v*ρ v)]
  have h0: ∑v∈univ.filter (λ v=> ¬c∈P v),sg side v*ρ v=0:=
   sum_eq_zero λ v hv=>by
    have:=(mem_filter.mp hv).2;rw[Zg v this,mul_zero]
  rw[h0,add_zero]
  rw[Finset.sum_subtype (univ.filter (λ v=>c∈P v)) (p:=λ v=>c∈P v)
   (by simp) (λ v=>sg side v*ρ v)]
  rfl
 obtain⟨g',hg1,hg2,hg3,hg4⟩:=QaF (G:=ZL H P c)
  (side:=λ x:{v:V//c∈P v}=>side x.1) hbip (κ-r) R hK hR
  (QcK h c) (λ x=>ρ x.1) (λ x=>hρ x.1) hs'
 refine⟨λ a b=>if hab:c∈P a/\c∈P b then g' ⟨a,hab.1⟩ ⟨b,hab.2⟩ else 0,
  ?_, ?_, ?_, ?_⟩
 · intro a b
   by_cases hab:c∈P a/\c∈P b
   · have hba:c∈P b/\c∈P a:=⟨hab.2,hab.1⟩
     simp only[dif_pos hab,dif_pos hba]
     exact hg1 _ _
   · have hba: ¬(c∈P b/\c∈P a):=λ hh=>hab ⟨hh.2,hh.1⟩
     simp only[dif_neg hab,dif_neg hba]
 · intro a b hn
   by_cases hab:c∈P a/\c∈P b
   · simp only[dif_pos hab]
     refine hg2 _ _ ?_
     intro hadj
     exact hn ⟨hadj,hab⟩
   ·simp only[dif_neg hab]
 · intro a b
   by_cases hab:c∈P a/\c∈P b
   ·simp only[dif_pos hab];exact hg3 _ _
   ·simp only[dif_neg hab,abs_zero];positivity
 · intro v
   by_cases hv:c∈P v
   · have e: ∀u:V,(if hab:c∈P u/\c∈P v then g' ⟨u,hab.1⟩ ⟨v,hab.2⟩ else 0)
       =if hu:c∈P u then g' ⟨u,hu⟩ ⟨v,hv⟩ else 0:=by
      intro u
      by_cases hu:c∈P u
      ·simp[hu,hv]
      ·simp[hu]
     simp only[e]
     rw[<-Finset.sum_filter_add_sum_filter_not univ (λ u=>c∈P u)]
     have h0: ∑u∈univ.filter (λ u=> ¬c∈P u),
       (if hu:c∈P u then g' ⟨u,hu⟩ ⟨v,hv⟩ else 0)=0:=
      sum_eq_zero λ u hu=>by
       have:=(mem_filter.mp hu).2;simp[this]
     rw[h0,add_zero]
     have: ∑u,g' u ⟨v,hv⟩=ρ v:=hg4 ⟨v,hv⟩
     rw[<-this]
     rw[Finset.sum_subtype (univ.filter (λ u=>c∈P u)) (p:=λ u=>c∈P u)
      (by simp) (λ u=>if hu:c∈P u then g' ⟨u,hu⟩ ⟨v,hv⟩ else 0)]
     refine sum_congr rfl λ u _=> ?_
     rw[dif_pos u.2]
   · rw[Zg v hv]
     exact sum_eq_zero λ u _=>by simp[hv]
end QeA
section Step
variable (H P)
def FS (C:ℝ) (ρc:V->ℝ) (c:Fin Δ) (g:V->V->ℝ):Prop:=
 (∀a b,g a b=g b a)/\(∀a b,¬(H.Adj a b/\c∈P a/\c∈P b)->g a b=0)/\
 (∀a b, |g a b| <=C)/\ ∀v,∑u,g u v=ρc v
open Classical in
noncomputable def Zu (K:ℝ) (ρ:V->Fin Δ->ℝ) (c:Fin Δ):V->V->ℝ:=
 if hh: ∃g,FS H P (‖ρ‖ /K) (λ v=>ρ v c) c g then hh.choose else 0
noncomputable def mS (K:ℝ) (ρ:V->Fin Δ->ℝ) (a b:V):ℝ:=
 (∑c∈P a∩P b,Zu H P K ρ c a b)/Qd.nn P a b
noncomputable def QU (K:ℝ) (w:V->V->Fin Δ->ℝ):V->V->Fin Δ->ℝ:=λ a b c=>
 w a b c+if(H.Adj a b/\c∈P a/\c∈P b) then
  Zu H P K (Qd.res P w) c a b-mS H P K (Qd.res P w) a b else 0
variable {H P}
lemma Qi.Qa0 {w:V->V->Fin Δ->ℝ} (h:Qi H P side δ κ r) (hw:Qd.Inv H P w)
  (c:Fin Δ): ∃g,FS H P (‖Qd.res P w‖ /(κ-r)) (λ v=>Qd.res P w v c) c g:=by
 have hρ:=(Qd.Q6 (Qd.res P w) _ (norm_nonneg _)).mp le_rfl
 refine Qbx h c _ (norm_nonneg _) (λ v=>Qd.res P w v c) ?_ (λ v=>hρ v c) ?_
 ·intro v hv;simp[Qd.res,hv]
 · rw[Qds]
   have:=h.QbG hw c
   unfold Qd.sA Qd.sB at this
   linarith
lemma Qi.spec {w:V->V->Fin Δ->ℝ} (h:Qi H P side δ κ r) (hw:Qd.Inv H P w)
  (c:Fin Δ):FS H P (‖Qd.res P w‖ /(κ-r)) (λ v=>Qd.res P w v c) c
   (Zu H P (κ-r) (Qd.res P w) c):=by
 unfold Zu
 rw[dif_pos (h.Qa0 hw c)]
 exact(h.Qa0 hw c).choose_spec
lemma Qi.Qdk {w:V->V->Fin Δ->ℝ} (h:Qi H P side δ κ r) (hw:Qd.Inv H P w)
  (a b:V):mS H P (κ-r) (Qd.res P w) a b=mS H P (κ-r) (Qd.res P w) b a:=by
 unfold mS
 rw[Finset.inter_comm (P a) (P b),Qd.QaV (P:=P) a b]
 congr 1
 exact sum_congr rfl λ c _=>(h.spec hw c).1 a b
lemma Qi.QcT {w:V->V->Fin Δ->ℝ} (h:Qi H P side δ κ r) (hw:Qd.Inv H P w)
  (a b:V):
  |∑c∈P a∩P b,Zu H P (κ-r) (Qd.res P w) c a b|
    <=Qd.nn P a b*(‖Qd.res P w‖ /(κ-r)):=by
 refine(abs_sum_le_sum_abs _ _).trans ?_
 calc _<= ∑c∈P a∩P b, ‖Qd.res P w‖ /(κ-r):=
       sum_le_sum λ c _=>(h.spec hw c).2.2.1 a b
  _=_:=by rw[sum_const,nsmul_eq_mul];rfl
lemma Qi.Qco (h:Qi H P side δ κ r) {w:V->V->Fin Δ->ℝ} (hw:Qd.Inv H P w):
  Qd.Inv H P (QU H P (κ-r) w):=by
 refine⟨?_, ?_, ?_⟩
 · intro a b c
   simp only[QU]
   rw[hw.1 a b c,(h.spec hw c).1 a b,h.Qdk hw a b]
   have:(H.Adj a b/\c∈P a/\c∈P b)↔(H.Adj b a/\c∈P b/\c∈P a):=by
    rw[H.adj_comm];tauto
   simp only[this]
 · intro a b c hc
   simp only[QU,if_neg hc,hw.2.1 a b c hc,add_zero]
 · intro a b hab
   simp only[QU,sum_add_distrib]
   rw[hw.2.2 a b hab]
   have hn:=h.Zt a b
   set X:Fin Δ->ℝ:=λ c=>Zu H P (κ-r) (Qd.res P w) c a b
    -mS H P (κ-r) (Qd.res P w) a b with hX
   have e1: ∀c,(if(H.Adj a b/\c∈P a/\c∈P b) then X c else 0)
     =if c∈P a∩P b then X c else 0:=by
    intro c;simp[hab,Finset.mem_inter]
   simp only[hX] at e1⊢
   simp_rw [e1]
   rw[Finset.sum_ite_mem,univ_inter,sum_sub_distrib,sum_const,nsmul_eq_mul]
   have:((P a∩P b).card:ℝ)*mS H P (κ-r) (Qd.res P w) a b
     = ∑c∈P a∩P b,Zu H P (κ-r) (Qd.res P w) c a b:=by
    unfold mS Qd.nn at*
    field_simp
   rw[this];ring
lemma Qi.Qcg (h:Qi H P side δ κ r) {w:V->V->Fin Δ->ℝ} (hw:Qd.Inv H P w)
  (a b:V) (c:Fin Δ):
  |QU H P (κ-r) w a b c-w a b c| <=2*(‖Qd.res P w‖ /(κ-r)):=by
 have hK:=h.Qau
 have hB0:0<= ‖Qd.res P w‖ /(κ-r):=by positivity
 simp only[QU,add_sub_cancel_left]
 split_ifs
 · have h1:=(h.spec hw c).2.2.1 a b
   have h2: |mS H P (κ-r) (Qd.res P w) a b| <= ‖Qd.res P w‖ /(κ-r):=by
    unfold mS;have hn:=h.Zt a b;rw[abs_div,abs_of_pos hn,div_le_iff₀ hn];have:=h.QcT hw a b;linarith
   have:=abs_sub (Zu H P (κ-r) (Qd.res P w) c a b) (mS H P (κ-r) (Qd.res P w) a b)
   linarith
 ·simp;positivity
end Step
lemma Qi.QcQ (h:Qi H P side δ κ r) {w:V->V->Fin Δ->ℝ} (hw:Qd.Inv H P w)
  (v:V) (c:Fin Δ):
  |Qd.res P (QU H P (κ-r) w) v c| <=2*r*(‖Qd.res P w‖ /(κ-r)):=by
 have hK:=h.Qau
 have hr0:=h.r0
 set ρ:=Qd.res P w with hρdef
 set B:= ‖ρ‖ /(κ-r) with hB
 have hB0:0<=B:=by positivity
 have hrB:0<=r*B:=mul_nonneg hr0 hB0
 by_cases hc:c∈P v
 swap
 ·simp only[Qd.res,hc,if_false,abs_zero];positivity
 have hsp:=λ c'=>h.spec hw c'
 set g:Fin Δ->V->V->ℝ:=λ c'=>Zu H P (κ-r) ρ c' with hg
 set S:V->ℝ:=λ u=> ∑c'∈P u∩P v,g c' u v with hS
 set d:ℝ:=((P v).card:ℝ) with hd
 have hd0:0<d:=h.d_pos v
 have hS2: ∀u,S u= ∑c'∈P v,g c' u v:=by
  intro u;refine Finset.sum_subset Finset.inter_subset_right (λ c' hc' hn=> ?_);refine(hsp c').2.1 u v ?_;rintro⟨_,h1,h2⟩;exact hn (Finset.mem_inter.mpr ⟨h1,h2⟩)
 have hSna: ∀u,¬H.Adj u v->S u=0:=λ u hu=>
  sum_eq_zero λ c' _=>(hsp c').2.1 u v (λ hh=>hu hh.1)
 have hSsum: ∑u,S u=0:=by
  simp_rw [hS2];rw[Finset.sum_comm];have: ∀c'∈P v,∑u,g c' u v=ρ v c':=λ c' _=>(hsp c').2.2.2 v;rw[sum_congr rfl this];rw[<-h.Qbq hw v];exact Finset.sum_subset (subset_univ _) (λ c' _ hn=>by simp[hρdef,Qd.res,hn])
 have hSb: ∀u, |S u| <=Qd.nn P u v*B:=λ u=>h.QcT hw u v
 have hnd: ∀u,Qd.nn P u v<=d:=λ u=>Qbf u v
 have hmS: ∀u,mS H P (κ-r) ρ u v=S u/Qd.nn P u v:=λ u=>rfl
 have e1:Qd.res P (QU H P (κ-r) w) v c
   = ∑u,(if(H.Adj u v/\c∈P u) then S u/Qd.nn P u v else 0):=by
  have r1:Qd.res P (QU H P (κ-r) w) v c=1- ∑u,QU H P (κ-r) w u v c:=by
   simp[Qd.res,hc]
  have r2:ρ v c=1- ∑u,w u v c:=by simp[hρdef,Qd.res,hc]
  have r3: ∑u,QU H P (κ-r) w u v c= ∑u,w u v c+
    (∑u,g c u v- ∑u,(if(H.Adj u v/\c∈P u) then S u/Qd.nn P u v else 0)):=by
   simp only[QU,sum_add_distrib]
   congr 1
   rw[<-sum_sub_distrib]
   refine sum_congr rfl λ u _=> ?_
   by_cases hcu:H.Adj u v/\c∈P u
   · simp only[hcu,hc,and_self,if_true]
     rfl
   · have: ¬(H.Adj u v/\c∈P u/\c∈P v):=λ hh=>hcu ⟨hh.1,hh.2.1⟩
     simp only[hcu,this,if_false,sub_zero]
     exact((hsp c).2.1 u v this).symm
  have r4: ∑u,g c u v=ρ v c:=(hsp c).2.2.2 v
  rw[r1,r3,r4,r2];ring
 have hA: ∑u,(if(H.Adj u v/\c∈P u) then S u else 0)
   = - ∑u,(if(H.Adj u v/\c∉P u) then S u else 0):=by
  have: ∀u,S u=(if(H.Adj u v/\c∈P u) then S u else 0)
    +(if(H.Adj u v/\c∉P u) then S u else 0):=by
   intro u
   by_cases ha:H.Adj u v
   ·by_cases hcu:c∈P u<;>simp[ha,hcu]
   ·simp[ha,hSna u ha]
  have h2:=hSsum
  rw[sum_congr rfl λ u _=>this u,sum_add_distrib] at h2
  linarith
 have hsplit: ∑u,(if(H.Adj u v/\c∈P u) then S u/Qd.nn P u v else 0)
   = ∑u,(if(H.Adj u v/\c∈P u) then S u*(1/Qd.nn P u v-1/d) else 0)
    -(1/d)* ∑u,(if(H.Adj u v/\c∉P u) then S u else 0):=by
  have: ∀u,(if(H.Adj u v/\c∈P u) then S u/Qd.nn P u v else 0)
    =(if(H.Adj u v/\c∈P u) then S u*(1/Qd.nn P u v-1/d) else 0)
     +(1/d)*(if(H.Adj u v/\c∈P u) then S u else 0):=by
   intro u
   split_ifs
   ·ring
   ·ring
  rw[sum_congr rfl λ u _=>this u,sum_add_distrib,<-Finset.mul_sum,hA]
  ring
 have t1: |∑u,(if(H.Adj u v/\c∈P u) then S u*(1/Qd.nn P u v-1/d) else 0)|
    <=r*B:=by
  refine(abs_sum_le_sum_abs _ _).trans ?_
  have pt: ∀u, |(if(H.Adj u v/\c∈P u) then S u*(1/Qd.nn P u v-1/d) else 0)|
     <=B/d*(if H.Adj u v then(QL P u v:ℝ) else 0):=by
   intro u
   by_cases hcu:H.Adj u v/\c∈P u
   · rw[if_pos hcu,if_pos hcu.1,abs_mul,abs_of_nonneg (h.ZK u v),hd,
      h.WX u v]
     have hn:=h.Zt u v
     have hD:(0:ℝ)<=QL P u v:=Nat.cast_nonneg _
     calc |S u| *(QL P u v/(Qd.nn P u v*(P v).card))
        <=(Qd.nn P u v*B)*(QL P u v/(Qd.nn P u v*(P v).card)):=
           mul_le_mul_of_nonneg_right (hSb u) (by positivity)
      _=B/d*QL P u v:=by rw[hd];field_simp
   · rw[if_neg hcu,abs_zero]
     have:(0:ℝ)<=if H.Adj u v then(QL P u v:ℝ) else 0:=by
      split_ifs<;>simp
     positivity
  refine(sum_le_sum λ u _=>pt u).trans ?_
  rw[<-Finset.mul_sum]
  calc B/d* ∑u,(if H.Adj u v then(QL P u v:ℝ) else 0)
     <=B/d*(d*r):=mul_le_mul_of_nonneg_left (h.Qap v) (by positivity)
   _=r*B:=by field_simp
 have t2: |(1/d)* ∑u,(if(H.Adj u v/\c∉P u) then S u else 0)| <=r*B:=by
  rw[abs_mul,abs_of_pos (by positivity)]
  have s: |∑u,(if(H.Adj u v/\c∉P u) then S u else 0)| <=r*(d*B):=by
   refine(abs_sum_le_sum_abs _ _).trans ?_
   calc _<= ∑u,(if u∈(univ:Finset V).filter (λ u=>H.Adj u v/\c∉P u)
          then d*B else 0):=by
         refine sum_le_sum λ u _=> ?_
         by_cases hcu:H.Adj u v/\c∉P u
         · rw[if_pos hcu,if_pos (by simpa using hcu)]
           exact(hSb u).trans (mul_le_mul_of_nonneg_right (hnd u) hB0)
         ·rw[if_neg hcu,if_neg (by simpa using hcu),abs_zero]
    _=(((univ:Finset V).filter (λ u=>H.Adj u v/\c∉P u)).card:ℝ)*(d*B):=by
         rw[Finset.sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
    _<=r*(d*B):=
         mul_le_mul_of_nonneg_right (h.Zb v c) (by positivity)
  calc 1/d* |∑u,(if(H.Adj u v/\c∉P u) then S u else 0)|
     <=1/d*(r*(d*B)):=mul_le_mul_of_nonneg_left s (by positivity)
   _=r*B:=by field_simp
 rw[e1,hsplit]
 have:=abs_sub (∑u,(if(H.Adj u v/\c∈P u) then S u*(1/Qd.nn P u v-1/d) else 0))
  ((1/d)* ∑u,(if(H.Adj u v/\c∉P u) then S u else 0))
 linarith
lemma Qi.Qd0 (h:Qi H P side δ κ r):Qd.Inv H P (Qd.w0 H P):=by
 refine⟨?_, ?_, ?_⟩
 · intro a b c
   simp only[Qd.w0,Qd.QaV (P:=P) a b]
   have:(H.Adj a b/\c∈P a/\c∈P b)↔(H.Adj b a/\c∈P b/\c∈P a):=by
    rw[H.adj_comm];tauto
   simp only[this]
 ·intro a b c hc;simp[Qd.w0,hc]
 · intro a b hab
   have hn:=h.Zt a b
   have e1: ∑c,Qd.w0 H P a b c
     = ∑c∈(univ:Finset (Fin Δ)).filter (λ c=>c∈P a∩P b),1/Qd.nn P a b:=by
    rw[Finset.sum_filter]
    refine sum_congr rfl λ c _=> ?_
    simp[Qd.w0,hab,Finset.mem_inter]
   rw[e1,sum_const,nsmul_eq_mul]
   have e2:((univ:Finset (Fin Δ)).filter (λ c=>c∈P a∩P b)).card
     =(P a∩P b).card:=by
    congr 1;ext c;simp
   rw[e2];unfold Qd.nn at hn⊢;field_simp
lemma Qi.Qdu (h:Qi H P side δ κ r) (v:V) (c:Fin Δ):
  |Qd.res P (Qd.w0 H P) v c| <=r/((1-2*δ)*Δ):=by
 have hΔ:=h.We
 have hr0:=h.r0
 have htΔ:=h.ZV
 by_cases hc:c∈P v
 swap
 ·simp only[Qd.res,hc,if_false,abs_zero];positivity
 set d:ℝ:=((P v).card:ℝ) with hd
 have hd0:0<d:=h.d_pos v
 have hdg:(1-2*δ)*(Δ:ℝ)<=d:=h.QdP v
 have hone: ∑u,(if H.Adj u v then 1/d else 0)=1:=by
  rw[<-Finset.sum_filter,sum_const,nsmul_eq_mul]
  have h2:univ.filter (λ u=>H.Adj u v)=univ.filter (H.Adj v):=by
   ext u;simp[H.adj_comm]
  rw[h2,h.deg v,<-hd];field_simp
 have e1:Qd.res P (Qd.w0 H P) v c
   = ∑u,(if(H.Adj u v/\c∉P u) then 1/d else 0)
    - ∑u,(if(H.Adj u v/\c∈P u) then 1/Qd.nn P u v-1/d else 0):=by
  have r1:Qd.res P (Qd.w0 H P) v c=1- ∑u,Qd.w0 H P u v c:=by
   simp[Qd.res,hc]
  have r2:(1:ℝ)- ∑u,Qd.w0 H P u v c
    = ∑u,(if H.Adj u v then 1/d else 0)- ∑u,Qd.w0 H P u v c:=by rw[hone]
  rw[r1,r2,<-sum_sub_distrib,<-sum_sub_distrib]
  refine sum_congr rfl λ u _=> ?_
  by_cases ha:H.Adj u v
  · by_cases hcu:c∈P u
    ·simp[Qd.w0,ha,hcu,hc]
    ·simp[Qd.w0,ha,hcu]
  ·simp[Qd.w0,ha]
 set P1:= ∑u,(if(H.Adj u v/\c∉P u) then 1/d else 0) with hP1
 set P2:= ∑u,(if(H.Adj u v/\c∈P u) then 1/Qd.nn P u v-1/d else 0)
 have p1a:0<=P1:=sum_nonneg λ u _=>by split_ifs<;>positivity
 have p1b:P1<=r/((1-2*δ)*Δ):=by
  have:P1=(((univ:Finset V).filter (λ u=>H.Adj u v/\c∉P u)).card:ℝ)*(1/d):=by
   rw[hP1,<-sum_filter,sum_const,nsmul_eq_mul]
  rw[this]
  calc _<=r*(1/d):=mul_le_mul_of_nonneg_right (h.Zb v c) (by positivity)
   _<=r/((1-2*δ)*Δ):=by
        rw[mul_one_div];exact div_le_div_of_nonneg_left hr0 htΔ hdg
 have p2a:0<=P2:=sum_nonneg λ u _=>by
  split_ifs
  ·exact h.ZK u v
  ·exact le_rfl
 have p2b:P2<=r/((1-2*δ)*Δ):=by
  have pt: ∀u,(if(H.Adj u v/\c∈P u) then 1/Qd.nn P u v-1/d else 0)
     <=1/((1-2*δ)*Δ*d)*(if H.Adj u v then(QL P u v:ℝ) else 0):=by
   intro u
   by_cases hcu:H.Adj u v/\c∈P u
   · rw[if_pos hcu,if_pos hcu.1]
     refine(h.QaU u v).trans (le_of_eq ?_)
     rw[hd];ring
   · rw[if_neg hcu]
     have:(0:ℝ)<=if H.Adj u v then(QL P u v:ℝ) else 0:=by
      split_ifs<;>simp
     positivity
  refine(sum_le_sum λ u _=>pt u).trans ?_;rw[<-Finset.mul_sum]
  calc 1/((1-2*δ)*Δ*d)* ∑u,(if H.Adj u v then(QL P u v:ℝ) else 0)
     <=1/((1-2*δ)*Δ*d)*(d*r):=
        mul_le_mul_of_nonneg_left (h.Qap v) (by positivity)
   _=r/((1-2*δ)*Δ):=by field_simp
 rw[e1,abs_le]
 constructor<;>linarith
end Main
section Iter
theorem Wt {E F:Type} [NormedAddCommGroup E] [CompleteSpace E]
  [NormedAddCommGroup F] (S:Set E) (hS:IsClosed S) (res:E->F)
  (hres:Continuous res) (step:E->E) (K ρ:ℝ) (hK:0<=K) (Zg:0<=ρ) (ZR:ρ<1)
  (hstepS: ∀w∈S,step w∈S)
  (hmove: ∀w∈S, ‖step w-w‖ <=K* ‖res w‖)
  (hres': ∀w∈S, ‖res (step w)‖ <=ρ* ‖res w‖)
  (w0:E) (h0:w0∈S):
  ∃w∈S,res w=0/\ ‖w-w0‖ <=K* ‖res w0‖ /(1-ρ):=by
 set u:ℕ->E:=λ n=>step^[n] w0 with hu
 have huS: ∀n,u n∈S:=by
  intro n;induction n with
  | zero=>exact h0
  | succ n ih=>simp only[hu,Function.iterate_succ_apply'];exact hstepS _ ih
 have hr: ∀n, ‖res (u n)‖ <= ‖res w0‖ *ρ^n:=by
  intro n;induction n with
  | zero=>simp[hu]
  | succ n ih=>
   have:=hres' _ (huS n);have e:u (n+1)=step (u n):=by simp only[hu,Function.iterate_succ_apply']
   rw[e,pow_succ]
   calc _<=ρ* ‖res (u n)‖ :=this
    _<=ρ*(‖res w0‖ *ρ^n):=by gcongr
    _=_:=by ring
 have hd: ∀n,dist (u n) (u (n+1))<=(K* ‖res w0‖)*ρ^n:=by
  intro n;have e:u (n+1)=step (u n):=by simp only[hu,Function.iterate_succ_apply']
  rw[dist_comm,dist_eq_norm,e]
  calc _<=K* ‖res (u n)‖ :=hmove _ (huS n)
   _<=K*(‖res w0‖ *ρ^n):=by gcongr;exact hr n
   _=_:=by ring
 have hc:CauchySeq u:=cauchySeq_of_le_geometric ρ (K* ‖res w0‖) ZR hd
 obtain⟨w,hw⟩:=cauchySeq_tendsto_of_complete hc
 have hwS:w∈S:=hS.mem_of_tendsto hw (Filter.Eventually.of_forall huS)
 refine⟨w,hwS, ?_, ?_⟩
 · have h1:Filter.Tendsto (λ n=>res (u n)) Filter.atTop (nhds (res w)):=
    (hres.tendsto w).comp hw
   have h2:Filter.Tendsto (λ n=> ‖res (u n)‖) Filter.atTop (nhds 0):=by
    refine squeeze_zero (λ n=>norm_nonneg _) hr ?_
    have:Filter.Tendsto (λ n:ℕ=> ‖res w0‖ *ρ^n) Filter.atTop (nhds (‖res w0‖ *0)):=
     (tendsto_pow_atTop_nhds_zero_of_lt_one Zg ZR).const_mul _
    simpa using this
   have h3:Filter.Tendsto (λ n=> ‖res (u n)‖) Filter.atTop (nhds ‖res w‖):=h1.norm
   exact norm_eq_zero.mp (tendsto_nhds_unique h3 h2)
 · have:=dist_le_of_le_geometric_of_tendsto₀ ρ (K* ‖res w0‖) ZR hd hw
   rw[dist_comm,dist_eq_norm] at this
   simpa[hu] using this
end Iter
section Core
variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
 {Δ:ℕ} {P:V->Finset (Fin Δ)} {side:V->Bool} {δ κ r:ℝ}
theorem Wh (h:Qi H P side δ κ r)
  (Q7:2*r<=(1-2*δ)*(κ-3*r))
  (Zo:κ-r<=2*(1-2*δ)*(κ-3*r)):
  ∃w:V->V->Fin Δ->ℝ,
   (∀a b c,0<=w a b c/\w a b c<=2/Δ/\w a b c=w b a c/\
    (w a b c≠0->H.Adj a b/\c∈P a/\c∈P b))/\
   (∀a b,H.Adj a b-> ∑c,w a b c=1)/\
   ∀v c,c∈P v-> ∑u,w u v c=1:=by
 have hΔ:=h.We
 have hK:=h.Qau
 have hr0:=h.r0
 have ht:=h.QcY
 have WT:=h.WT
 have hκ3:0<κ-3*r:=by linarith
 have hκ3':κ-3*r≠0:=hκ3.ne'
 have ht':1-2*δ≠0:=ht.ne'
 have hK':κ-r≠0:=hK.ne'
 have hΔ':(Δ:ℝ)≠0:=hΔ.ne'
 have Zg:0<=2*r/(κ-r):=by positivity
 have ZR:2*r/(κ-r)<1:=by
  rw[div_lt_one hK];linarith
 obtain⟨w,hwS,hres0,hdist⟩:=Wt (E:=V->V->Fin Δ->ℝ)
  (F:=V->Fin Δ->ℝ) {w | Qd.Inv H P w} Qd.Qbr (Qd.res P) Qd.Jw
  (QU H P (κ-r)) (2/(κ-r)) (2*r/(κ-r)) (by positivity) Zg ZR
  (λ w hw=>h.Qco hw)
  (λ w hw=>by
   have hR:=norm_nonneg (Qd.res P w);rw[Qd.Wq _ _ (by positivity)]
   intro a b c;have:=h.Qcg hw a b c;simp only[Pi.sub_apply];refine this.trans (le_of_eq ?_);ring)
  (λ w hw=>by
   have hR:=norm_nonneg (Qd.res P w);rw[Qd.Q6 _ _ (by positivity)]
   intro v c;refine(h.QcQ hw v c).trans (le_of_eq ?_);ring)
  (Qd.w0 H P) h.Qd0
 have hn0: ‖Qd.res P (Qd.w0 H P)‖ <=r/((1-2*δ)*Δ):=
  (Qd.Q6 _ _ (by positivity)).mpr h.Qdu
 set M:ℝ:=2*r/((1-2*δ)*(κ-3*r)) with hM
 have hM0:0<=M:=by positivity
 have hd2: ‖w-Qd.w0 H P‖ <=M/Δ:=by
  refine hdist.trans ?_
  have e1:1-2*r/(κ-r)=(κ-3*r)/(κ-r):=by
   field_simp;ring
  have hden:0<1-2*r/(κ-r):=by rw[e1];positivity
  calc 2/(κ-r)* ‖Qd.res P (Qd.w0 H P)‖ /(1-2*r/(κ-r))
     <=2/(κ-r)*(r/((1-2*δ)*Δ))/(1-2*r/(κ-r)):=by gcongr
   _=M/Δ:=by
        rw[e1,hM];field_simp
 have hpt:=(Qd.Wq _ _ (by positivity)).mp hd2
 have hM1:M<=1:=by
  rw[hM,div_le_one (by positivity)];exact Q7
 have hM2:1/(1-2*δ)+M<=2:=by
  have key: ∀a:ℝ,a≠0->1/(1-2*δ)+2*r/((1-2*δ)*a)
    =(a+2*r)/((1-2*δ)*a):=by
   intro a ha;field_simp
  have:1/(1-2*δ)+M=(κ-r)/((1-2*δ)*(κ-3*r)):=by
   rw[hM,key _ hκ3'];congr 1;ring
  rw[this,div_le_iff₀ (by positivity)]
  nlinarith
 have hw:Qd.Inv H P w:=hwS
 refine⟨w, ?_,hw.2.2, ?_⟩
 · intro a b c
   refine⟨?_, ?_,hw.1 a b c, ?_⟩
   · by_cases hal:H.Adj a b/\c∈P a/\c∈P b
     · have h1:=hpt a b c
       have h2:Qd.w0 H P a b c=1/Qd.nn P a b:=by simp[Qd.w0,hal]
       have h3:1/(Δ:ℝ)<=1/Qd.nn P a b:=
        one_div_le_one_div_of_le (h.Zt a b) (Jq.Qdt a b)
       have h4:M/(Δ:ℝ)<=1/Δ:=div_le_div_of_nonneg_right hM1 hΔ.le
       simp only[Pi.sub_apply] at h1;rw[abs_le] at h1;rw[h2] at h1;linarith[h1.1]
     ·rw[hw.2.1 a b c hal]
   · by_cases hal:H.Adj a b/\c∈P a/\c∈P b
     · have h1:=hpt a b c
       have h2:Qd.w0 H P a b c=1/Qd.nn P a b:=by simp[Qd.w0,hal]
       have h3:1/Qd.nn P a b<=1/((1-2*δ)*Δ):=
        one_div_le_one_div_of_le h.ZV (h.Qbl a b)
       have h5:1/((1-2*δ)*(Δ:ℝ))+M/Δ<=2/Δ:=by
        have:1/((1-2*δ)*(Δ:ℝ))+M/Δ=(1/(1-2*δ)+M)/Δ:=by
         field_simp
        rw[this];exact div_le_div_of_nonneg_right hM2 hΔ.le
       simp only[Pi.sub_apply] at h1;rw[abs_le] at h1;rw[h2] at h1;linarith[h1.2]
     ·rw[hw.2.1 a b c hal];positivity
   · intro hne
     by_contra hal
     exact hne (hw.2.1 a b c hal)
 · intro v c hc
   have:=congrFun (congrFun hres0 v) c
   simp only[Qd.res,hc,if_true,Pi.zero_apply] at this
   linarith
end Core
section Ordinary
variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
 {Δ:ℕ} {P:V->Finset (Fin Δ)} {δ κ r:ℝ}
theorem WP (Zh:0<=δ) (QD:δ<=4/25) (QG:0<κ) (hΔ:(0:ℝ)<Δ)
  (WT:3*r<κ)
  (cut: ∀S:Finset (V×Bool),κ*min (S.card:ℝ) (Sᶜ.card:ℝ)<=Qr (Qd.cover H) S)
  (deg: ∀v,(univ.filter (H.Adj v)).card=(P v).card)
  (PΔ: ∀v,(Δ:ℝ)<=(P v).card+δ*Δ)
  (miss: ∀c,((univ.filter (λ v=>c∉P v)).card:ℝ)<=r)
  (Q7:2*r<=(1-2*δ)*(κ-3*r))
  (Zo:κ-r<=2*(1-2*δ)*(κ-3*r)):
  ∃w:V->V->Fin Δ->ℝ,
   (∀a b c,0<=w a b c/\w a b c<=2/Δ/\w a b c=w b a c/\
    (w a b c≠0->H.Adj a b/\c∈P a/\c∈P b))/\
   (∀a b,H.Adj a b-> ∑c,w a b c=1)/\
   ∀v c,c∈P v-> ∑u,w u v c=1:=by
 have hH:Qi (Qd.cover H) (λ p:V×Bool=>P p.1) (λ p=>p.2) δ κ r:=
  { Zh:=Zh,QD:=QD,QG:=QG,We:=hΔ
    Qc:=λ u v h=>h.2
    cut:=cut
    deg:=λ p=>by rw[Qd.Qdf,deg]
    col:=λ c=>by
     rw[Qd.Z8 (λ v=>c∈P v) true,Qd.Z8 (λ v=>c∈P v) false]
    PΔ:=λ p=>PΔ p.1
    J1:=λ c=>by
     have:=Qd.Z8 (λ v=>c∉P v) true;exact le_trans (le_of_eq (by exact_mod_cast this)) (miss c)
    Qbm:=λ c=>by
     have:=Qd.Z8 (λ v=>c∉P v) false;exact le_trans (le_of_eq (by exact_mod_cast this)) (miss c)
    WT:=WT}
 obtain⟨w',hw1,hw2,hw3⟩:=Wh hH Q7 Zo
 refine⟨λ a b c=>(w' (a,true) (b,false) c+w' (a,false) (b,true) c)/2, ?_, ?_, ?_⟩
 · intro a b c
   obtain⟨p1,p2,p3,p4⟩:=hw1 (a,true) (b,false) c
   obtain⟨q1,q2,q3,q4⟩:=hw1 (a,false) (b,true) c
   have hs1:=(hw1 (b,false) (a,true) c).2.2.1
   have hs2:=(hw1 (b,true) (a,false) c).2.2.1
   refine⟨by linarith,by linarith, ?_, ?_⟩
   · simp only
     rw[<-hs1,<-hs2];ring
   · intro hne
     simp only at hne
     by_cases h1:w' (a,true) (b,false) c=0
     · have h2:w' (a,false) (b,true) c≠0:=by
        intro h2;apply hne;rw[h1,h2];norm_num
       obtain⟨x,y,z⟩:=q4 h2;exact⟨x.1,y,z⟩
     · obtain⟨x,y,z⟩:=p4 h1
       exact⟨x.1,y,z⟩
 · intro a b hab
   have h1:=hw2 (a,true) (b,false) ⟨hab,by simp⟩
   have h2:=hw2 (a,false) (b,true) ⟨hab,by simp⟩
   simp only[<-Finset.sum_div,sum_add_distrib,h1,h2];norm_num
 · intro v c hc
   have h1:=hw3 (v,false) c hc
   have h2:=hw3 (v,true) c hc
   have k1: ∑u,w' (u,false) (v,false) c=0:=
    sum_eq_zero λ u _=>by
     by_contra hne;exact(hw1 _ _ c).2.2.2 hne |>.1.2 rfl
   have k2: ∑u,w' (u,true) (v,true) c=0:=
    sum_eq_zero λ u _=>by
     by_contra hne;exact(hw1 _ _ c).2.2.2 hne |>.1.2 rfl
   rw[Fintype.sum_prod_type] at h1 h2
   simp only[Fintype.sum_bool] at h1 h2
   simp only[<-Finset.sum_div,sum_add_distrib]
   simp only[sum_add_distrib] at h1 h2
   rw[k1] at h1;rw[k2] at h2
   linarith
end Ordinary
section QbM
open Qa.Qb.Cut Qa.Qb
theorem QaC:Qai:=by
 intro δ κ r Zh QD QG WT Q7 Zo V _ _ H _ Δ P Qc side bal hbip hcut hbal hPΔ hmiss;obtain⟨hdeg,hcol⟩:=hbal
 have hdeg': ∀v,(univ.filter (H.Adj v)).card=(P v).card:=λ v=>by
  rw[<-T2.Qf,hdeg v,T2.WD]
 rcases Nat.eq_zero_or_pos Δ with hΔz | hΔp
 ·
  subst hΔz
  have hnoadj: ∀u v,¬H.Adj u v:=by
   intro u v huv
   have h1:(P u).card=0:=by
    rw[Finset.card_eq_zero];exact Finset.eq_empty_of_isEmpty _
   have h2:v∈univ.filter (H.Adj u):=by simp[huv]
   have h3:=Finset.card_pos.mpr ⟨v,h2⟩;rw[hdeg' u,h1] at h3;exact absurd h3 (lt_irrefl 0)
  refine⟨λ _ _ _=>0, ?_,λ u v h=>absurd h (hnoadj u v),λ v c=>c.elim0⟩;intro u v c;exact c.elim0
 have hΔ0:(0:ℝ)<Δ:=by exact_mod_cast hΔp
 by_cases hb:Qc=true
 · subst hb
   have hH:Qi H P side δ κ r:=
    { Zh:=Zh,QD:=QD,QG:=QG,We:=hΔ0
      Qc:=λ u v h=>hbip rfl u v h
      cut:=Qdi H side (hbip rfl) _ hcut
      deg:=hdeg'
      col:=λ c=>by simpa[T2.Qf] using hcol c
      PΔ:=λ v=>hPΔ v
      J1:=λ c=>by have:=(hmiss c).1;simpa[T2.Qf] using this
      Qbm:=λ c=>by have:=(hmiss c).2;simpa[T2.Qf] using this
      WT:=WT}
   exact Wh hH Q7 Zo
 · have hb':Qc=false:=by simpa using hb
   subst hb'
   exact WP H Zh QD QG hΔ0 WT (QbI H side _ hcut) hdeg' (λ v=>hPΔ v)
    (λ c=>by have:=(hmiss c).1;simpa[T2.Qf] using this) Q7 Zo
end QbM
end Jx
end T11Suppfile
end
section
namespace Qa.Qb
open MeasureTheory ProbabilityTheory Real Finset
namespace JE
open T10
section Qdv
open Classical
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ} (H : SimpleGraph V) (P : V -> Finset (Fin Δ))
lemma Qb2 (δ:ℝ) (hΔ: ∀v,(Δ:ℝ)<=(P v).card+δ*Δ) (u v:V) (huv:H.Adj u v):
  (1-2*δ)*Δ<=((Finset.univ.filter λ z=>Qz H P (.inl u) (.inl v) z).card:ℝ):=by
 have hsub:(P u∩P v).image Sum.inr⊆Finset.univ.filter λ z=>Qz H P (.inl u) (.inl v) z:=by
  intro z hz;simp only[Finset.mem_image,Finset.mem_inter] at hz;obtain⟨c,⟨h1,h2⟩,rfl⟩:=hz;refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩;exact⟨huv,h1,h2,Or.inr (Or.inr rfl)⟩
 have hc:=Finset.card_le_card hsub
 rw[Finset.card_image_of_injective _ Sum.inr_injective] at hc
 have hu:=Finset.card_union_add_card_inter (P u) (P v)
 have hle:(P u∪P v).card<=Δ:=by
  simpa using Finset.card_le_univ (P u∪P v)
 have h4:((P u∪P v).card:ℝ)<=Δ:=by exact_mod_cast hle
 have h5:(((P u∪P v).card+(P u∩P v).card:ℕ):ℝ)=(P u).card+(P v).card:=by exact_mod_cast hu
 have h6:((P u∩P v).card:ℝ)<=((Finset.univ.filter λ z=>Qz H P (.inl u) (.inl v) z).card:ℝ):=by
  exact_mod_cast hc
 push_cast at h5
 have:=hΔ u
 have:=hΔ v
 linarith
lemma JQ (δ γ:ℝ) (hPd: ∀v,(P v).card=H.degree v)
  (hΔ: ∀v,(Δ:ℝ)<=(P v).card+δ*Δ)
  (hcol: ∀(c:Fin Δ) (v:V),((Finset.univ.filter λ u=>H.Adj v u/\c∉P u).card:ℝ)<=γ*Δ)
  (v:V) (c:Fin Δ) (hc:c∈P v):
  (1-δ-γ)*Δ<=((Finset.univ.filter λ z=>Qz H P (.inl v) (.inr c) z).card:ℝ)/\
  (1-δ-γ)*Δ<=((Finset.univ.filter λ z=>Qz H P (.inr c) (.inl v) z).card:ℝ):=by
 have hcnt:(1-δ-γ)*Δ<=((Finset.univ.filter λ u=>H.Adj v u/\c∈P u).card:ℝ):=by
  have:=Finset.card_filter_add_card_filter_not (s:=Finset.univ.filter λ u=>H.Adj v u)
   (λ u=>c∈P u)
  rw[Finset.filter_filter,Finset.filter_filter] at this
  have e:(Finset.univ.filter λ u=>H.Adj v u).card=H.degree v:=by
   rw[<-SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.neighborFinset_eq_filter]
  rw[e] at this;have h2:((Finset.univ.filter λ u=>H.Adj v u/\c∉P u).card:ℝ)<=γ*Δ:=hcol c v
  have h3:(((Finset.univ.filter λ u=>H.Adj v u/\c∈P u).card+(Finset.univ.filter λ u=>H.Adj v u/\c∉P u).card:ℕ):ℝ)=H.degree v:=by
   exact_mod_cast this
  push_cast at h3;have h4:((P v).card:ℝ)=H.degree v:=by exact_mod_cast hPd v
  have:=hΔ v;linarith
 constructor
 · refine hcnt.trans ?_
   have hsub:(Finset.univ.filter λ u=>H.Adj v u/\c∈P u).image Sum.inl⊆
     Finset.univ.filter λ z=>Qz H P (.inl v) (.inr c) z:=by
    intro z hz
    simp only[Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and] at hz
    obtain⟨u,⟨h1,h2⟩,rfl⟩:=hz
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    exact⟨hc,h1,h2,Or.inr (Or.inl rfl)⟩
   have:=Finset.card_le_card hsub
   rw[Finset.card_image_of_injective _ Sum.inl_injective] at this
   exact_mod_cast this
 · refine hcnt.trans ?_
   have hsub:(Finset.univ.filter λ u=>H.Adj v u/\c∈P u).image Sum.inl⊆
     Finset.univ.filter λ z=>Qz H P (.inr c) (.inl v) z:=by
    intro z hz
    simp only[Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and] at hz
    obtain⟨u,⟨h1,h2⟩,rfl⟩:=hz
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    exact⟨hc,h2,h1,Or.inl rfl⟩
   have:=Finset.card_le_card hsub
   rw[Finset.card_image_of_injective _ Sum.inl_injective] at this
   exact_mod_cast this
lemma QbX (δ γ:ℝ) (hγ:0<=γ) (QD:0<=δ) (hPd: ∀v,(P v).card=H.degree v)
  (hΔ: ∀v,(Δ:ℝ)<=(P v).card+δ*Δ)
  (hcol: ∀(c:Fin Δ) (v:V),((Finset.univ.filter λ u=>H.Adj v u/\c∉P u).card:ℝ)<=γ*Δ)
  (a b:V⊕Fin Δ) (hab:(Gp H P).Adj a b):
  (1-2*δ-γ)*Δ<=((Finset.univ.filter λ z=>Qz H P a b z).card:ℝ):=by
 have hΔ0:(0:ℝ)<=Δ:=Nat.cast_nonneg _
 have k1:(1-2*δ-γ)*Δ<=(1-2*δ)*Δ:=by nlinarith
 have k2:(1-2*δ-γ)*Δ<=(1-δ-γ)*Δ:=by nlinarith
 rcases a with u | c<;>rcases b with v | d
 ·exact k1.trans (Qb2 H P δ hΔ u v hab)
 ·exact k2.trans (JQ H P δ γ hPd hΔ hcol u d hab).1
 ·exact k2.trans (JQ H P δ γ hPd hΔ hcol v c hab).2
 ·exact absurd hab (by simp[Gp,Wi])
lemma JV (hPd: ∀v,(P v).card=H.degree v) (x:V⊕Fin Δ):
  (Finset.univ.filter λ y=>(Gp H P).Adj x y).card<=max (2*Δ) (Fintype.card V):=by
 rcases x with v | c
 · have hsub:(Finset.univ.filter λ y=>(Gp H P).Adj (.inl v) y)⊆
     (H.neighborFinset v).image Sum.inl∪(P v).image Sum.inr:=by
    rintro(u | d) hy
    · have:H.Adj v u:=(Finset.mem_filter.1 hy).2
      simp[this]
    · have:d∈P v:=(Finset.mem_filter.1 hy).2
      simp[this]
   refine(Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
   rw[Finset.card_image_of_injective _ Sum.inl_injective,Finset.card_image_of_injective _ Sum.inr_injective,
    SimpleGraph.card_neighborFinset_eq_degree,<-hPd]
   have:(P v).card<=Δ:=by simpa using Finset.card_le_univ (P v)
   omega
 · have hsub:(Finset.univ.filter λ y=>(Gp H P).Adj (.inr c) y)⊆
     (Finset.univ:Finset V).image Sum.inl:=by
    rintro(u | d) hy
    ·simp
    ·exact absurd (Finset.mem_filter.1 hy).2 (by simp[Gp,Wi])
   refine(Finset.card_le_card hsub).trans ?_
   rw[Finset.card_image_of_injective _ Sum.inl_injective,Finset.card_univ];exact le_max_right _ _
lemma W6 (hPd: ∀v,(P v).card=H.degree v):
  (2*(Gp H P).edgeFinset.card:ℝ)<=3*Fintype.card V*Δ:=by
 have hs:=(Gp H P).sum_degrees_eq_twice_card_edges
 rw[Fintype.sum_sum_type] at hs
 have hv: ∀v,(Gp H P).degree (.inl v)<=2*(P v).card:=by
  intro v;rw[<-SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.neighborFinset_eq_filter]
  have hsub:(Finset.univ.filter λ y=>(Gp H P).Adj (.inl v) y)⊆
    (H.neighborFinset v).image Sum.inl∪(P v).image Sum.inr:=by
   rintro(u | d) hy
   · have:H.Adj v u:=(Finset.mem_filter.1 hy).2
     simp[this]
   · have:d∈P v:=(Finset.mem_filter.1 hy).2
     simp[this]
  refine(Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw[Finset.card_image_of_injective _ Sum.inl_injective,Finset.card_image_of_injective _ Sum.inr_injective,
   SimpleGraph.card_neighborFinset_eq_degree,<-hPd]
  omega
 have hc: ∀c,(Gp H P).degree (.inr c)<=(Finset.univ.filter λ v=>c∈P v).card:=by
  intro c;rw[<-SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.neighborFinset_eq_filter]
  have hsub:(Finset.univ.filter λ y=>(Gp H P).Adj (.inr c) y)⊆
    (Finset.univ.filter λ v=>c∈P v).image Sum.inl:=by
   rintro(u | d) hy
   · have:c∈P u:=(Finset.mem_filter.1 hy).2
     simp[this]
   ·exact absurd (Finset.mem_filter.1 hy).2 (by simp[Gp,Wi])
  refine(Finset.card_le_card hsub).trans ?_;rw[Finset.card_image_of_injective _ Sum.inl_injective]
 have hcs: ∑c:Fin Δ,(Finset.univ.filter λ v=>c∈P v).card= ∑v:V,(P v).card:=by
  simp only[Finset.card_filter];rw[Finset.sum_comm];refine Finset.sum_congr rfl (λ v _=> ?_);rw[<-Finset.card_filter];simp
 have hP: ∀v,(P v).card<=Δ:=λ v=>by simpa using Finset.card_le_univ (P v)
 have h1: ∑v:V,(Gp H P).degree (.inl v)+ ∑c:Fin Δ,(Gp H P).degree (.inr c)<=
   3* ∑v:V,(P v).card:=by
  have a1:=Finset.sum_le_sum (λ v (_:v∈Finset.univ)=>hv v)
  have a2:=Finset.sum_le_sum (λ c (_:c∈Finset.univ)=>hc c)
  rw[<-Finset.mul_sum] at a1
  rw[hcs] at a2
  omega
 have h2: ∑v:V,(P v).card<=Fintype.card V*Δ:=by
  calc∑v:V,(P v).card<= ∑_v:V,Δ:=Finset.sum_le_sum (λ v _=>hP v)
   _=Fintype.card V*Δ:=by simp
 have:2*(Gp H P).edgeFinset.card<=3*(Fintype.card V*Δ):=by omega
 have:((2*(Gp H P).edgeFinset.card:ℕ):ℝ)<=((3*(Fintype.card V*Δ):ℕ):ℝ):=by
  exact_mod_cast this
 push_cast at this
 linarith
end Qdv
section Qcv
open Classical
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ} (H : SimpleGraph V) (P : V -> Finset (Fin Δ))
lemma JX (Qc:Bool) (side:V->Bool) (r:ℝ)
  (hbip:Qc=true-> ∀u v,H.Adj u v->side u≠side v)
  (hcolT: ∀c:Fin Δ,((Finset.univ.filter λ v=>(Qc=true->side v=true)/\c∉P v).card:ℝ)<=r)
  (hcolF: ∀c:Fin Δ,((Finset.univ.filter λ v=>(Qc=true->side v=false)/\c∉P v).card:ℝ)<=r)
  (c:Fin Δ) (v:V):((Finset.univ.filter λ u=>H.Adj v u/\c∉P u).card:ℝ)<=r:=by
 by_cases hbt:Qc=true
 · cases hv:side v
   · refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) (hcolT c)
     intro u hu
     simp only[Finset.mem_filter,Finset.mem_univ,true_and] at hu⊢
     have:=hbip hbt v u hu.1
     refine⟨λ _=> ?_,hu.2⟩
     simpa[hv] using this.symm
   · refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) (hcolF c)
     intro u hu
     simp only[Finset.mem_filter,Finset.mem_univ,true_and] at hu⊢
     have:=hbip hbt v u hu.1
     refine⟨λ _=> ?_,hu.2⟩
     simpa[hv] using this.symm
 · refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) (hcolT c)
   intro u hu
   simp only[Finset.mem_filter,Finset.mem_univ,true_and] at hu⊢
   exact⟨λ h=>absurd h hbt,hu.2⟩
end Qcv
end JE
end Qa.Qb
end
section
namespace Qa.Qb.Cut
open Finset
variable {V : Type} [Fintype V]
open Classical in
def Q5 (H:SimpleGraph V) (Qc:Bool) (side:V->Bool) (Δ τ:ℝ):Prop:=
 ∀X⊆Ql Qc side,Δ/4<=X.card->Δ/4<=(Ql Qc side\X).card->
  τ*Δ^2<=eC H X (Ql Qc side\X)
def Qe7 (N:ℕ) (δ τ γ s:ℝ) (V:Type) [Fintype V] [DecidableEq V] (H:SimpleGraph V)
  [DecidableRel H.Adj] (Δ:ℕ) (P:V->Finset (Fin Δ)) (Qc:Bool) (side:V->Bool):Prop:=
  2^N<=Δ->(Fintype.card V:ℝ)<3*Δ->
  (Qc-> ∀u v,H.Adj u v->side u≠side v)->
  Q5 H Qc side Δ τ->
  ((Ql Qc side).card:ℝ)<=s*Δ->
  (∀v,(P v).card=H.degree v/\(Δ:ℝ)<=(P v).card+δ*Δ)->
  (∀c,if Qc then{v | side v/\c∈P v}.ncard={v | side v=false/\c∈P v}.ncard/\
    ({v | side v/\c∉P v}.ncard:ℝ)<=γ*Δ/\
    ({v | side v=false/\c∉P v}.ncard:ℝ)<=γ*Δ
   else Even {v | c∈P v}.ncard/\({v | c∉P v}.ncard:ℝ)<=γ*Δ)->
  ∃f:V->V->Fin Δ,(∀u v,H.Adj u v->f u v=f v u)/\
   (∀u v w,H.Adj u v->H.Adj u w->f u v=f u w->v=w)/\
   ∀v c,c∈P v↔ ∃w,H.Adj v w/\f v w=c
open Qe.Qj (Q4 Wo Dg)
open Classical in
noncomputable def arcs {V:Type} [Fintype V] {Δ:ℕ} (De:V->V->Prop) (Dc:V->Fin Δ->Prop):ℝ:=
 ((Finset.univ.filter λ p:V×V=>De p.1 p.2).card+
  (Finset.univ.filter λ q:V×Fin Δ=>Dc q.1 q.2).card:ℝ)
def AbsC (N:ℕ) (δ τ γ s:ℝ) (gD nA rV rC rT:ℕ->ℝ) (V:Type) [Fintype V] [DecidableEq V]
  (H:SimpleGraph V) [DecidableRel H.Adj] (Δ:ℕ) (P:V->Finset (Fin Δ)) (Qc:Bool)
  (side:V->Bool):Prop:=
  2^N<=Δ->(Fintype.card V:ℝ)<3*Δ->
  (Qc-> ∀u v,H.Adj u v->side u≠side v)->
  Q5 H Qc side Δ τ->((Ql Qc side).card:ℝ)<=s*Δ->
  Q4 Qc side H.Adj (λ v c=>c∈P v)->
  (∀v,(P v).card=H.degree v/\(Δ:ℝ)<=(P v).card+δ*Δ)->
  (∀c,(({v | (Qc->side v)/\c∉P v}.ncard:ℕ):ℝ)<=γ*Δ/\
   (({v | (Qc->side v=false)/\c∉P v}.ncard:ℕ):ℝ)<=γ*Δ)->
  ∀(De:V->V->Prop) (Dc:V->Fin Δ->Prop),
  (∀u v,De u v->De v u/\H.Adj u v)->(∀v c,Dc v c->c∈P v)->Dg De Dc (gD Δ)->
  Q4 Qc side De Dc->arcs De Dc<=nA Δ->
  ∃(Re:V->V->Prop) (Rc:V->Fin Δ->Prop),
  (∀u v,Re u v->Re v u/\H.Adj u v/\ ¬De u v)/\(∀v c,Rc v c->c∈P v/\ ¬Dc v c)/\
  Q4 Qc side Re Rc/\
  (∀v,({w | Re v w}.ncard+{c | Rc v c}.ncard:ℝ)<=rV Δ)/\
  (∀c,({v | Rc v c}.ncard:ℝ)<=rC Δ)/\
  ({p:V×V | Re p.1 p.2}.ncard:ℝ)<=rT Δ/\
  ∀(Je:V->V->Prop) (Jc:V->Fin Δ->Prop),(∀u v,Je u v->Je v u/\De u v)->
   (∀v c,Jc v c->Dc v c)->Q4 Qc side Je Jc->
   Wo (λ u v=>Re u v\/Je u v) (λ v c=>Rc v c\/Jc v c)
end Qa.Qb.Cut
namespace Qa.Qb.Qe
open Finset
namespace Qj
section Qct
open Cut
open scoped Classical
variable {V : Type} [Fintype V]
lemma Qae (H H0:SimpleGraph V) [DecidableRel H.Adj] [DecidableRel H0.Adj] (Qc:Bool)
  (side:V->Bool) (hbip:Qc=true-> ∀u v,H.Adj u v->side u≠side v)
  (hsub: ∀u v,H0.Adj u v->H.Adj u v) (Δ τ s κ d0 T:ℝ) (QJ:0<=κ)
  (hW:((Ql Qc side).card:ℝ)<=s*Δ) (hcut:Q5 H Qc side Δ τ)
  (hmin0: ∀v,d0<=H0.degree v)
  (htot:(((univ.filter λ p:V×V=>H.Adj p.1 p.2/\ ¬H0.Adj p.1 p.2).card:ℕ):ℝ)<=T)
  (hbig:κ*(s*Δ/2)+T<=τ*Δ^2) (hsmall:κ+Δ/4<=d0):
  Zs H0 Qc side κ:=by
 classical
 have hbip0:Qc=true-> ∀u v,H0.Adj u v->side u≠side v:=
  λ hb u v h=>hbip hb u v (hsub u v h)
 have hsumdel: ∑p:V×Bool,((univ.filter λ y=>H.Adj p.1 y/\ ¬H0.Adj p.1 y).card:ℝ)<=2*T:=by
  have e:(univ.filter λ p:V×V=>H.Adj p.1 p.2/\ ¬H0.Adj p.1 p.2).card=
    ∑v,(univ.filter λ y=>H.Adj v y/\ ¬H0.Adj v y).card:=by
   rw[Finset.card_filter,Fintype.sum_prod_type]
   refine sum_congr rfl λ v _=> ?_
   rw[Finset.card_filter]
  have e':(((univ.filter λ p:V×V=>H.Adj p.1 p.2/\ ¬H0.Adj p.1 p.2).card:ℕ):ℝ)=
    ∑v,((univ.filter λ y=>H.Adj v y/\ ¬H0.Adj v y).card:ℝ):=by rw[e];push_cast;rfl
  rw[Fintype.sum_prod_type];simp only[Fintype.sum_bool];rw[sum_add_distrib,<-e'];linarith
 intro X hX
 set Y:=Ql Qc side\X with hY
 have hXY:(X.card:ℝ)+Y.card=(Ql Qc side).card:=by
  have:=card_sdiff_add_card_eq_card hX;rw[hY];push_cast[<-this];ring
 have hX0:(0:ℝ)<=X.card:=by positivity
 have hY0:(0:ℝ)<=Y.card:=by positivity
 by_cases hXs:Δ/4<=X.card
 · by_cases hYs:Δ/4<=Y.card
   · have h1:τ*Δ^2<=(eC H X Y:ℝ):=hcut X hX hXs hYs
     have h2:min (X.card:ℝ) (Y.card:ℝ)<=s*Δ/2:=by
      rcases le_total (X.card:ℝ) Y.card with h | h
      ·rw[min_eq_left h];linarith
      ·rw[min_eq_right h];linarith
     have h3:κ*min (X.card:ℝ) (Y.card:ℝ)<=κ*(s*Δ/2):=
      mul_le_mul_of_nonneg_left h2 QJ
     have h4:=QaY H H0 X Y
     have h4':=QaY H H0 Y X
     rw[WN H Y X,WN H0 Y X] at h4'
     have hXYd:Disjoint X Y:=by rw[hY];exact Finset.disjoint_sdiff
     have h5: ∑p∈X,((univ.filter λ y=>H.Adj p.1 y/\ ¬H0.Adj p.1 y).card:ℝ)+
       ∑p∈Y,((univ.filter λ y=>H.Adj p.1 y/\ ¬H0.Adj p.1 y).card:ℝ)<=2*T:=by
      rw[<-Finset.sum_union hXYd]
      refine le_trans ?_ hsumdel
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (λ _ _ _=>Nat.cast_nonneg _)
     linarith
   · push Not at hYs
     have hYW:Y⊆Ql Qc side:=sdiff_subset
     have h1:=WR H0 Qc side hbip0 d0 hmin0 Y hYW
     have hYY:Ql Qc side\Y=X:=by rw[hY,Finset.sdiff_sdiff_eq_self hX]
     rw[hYY,WN] at h1
     have h2:κ*min (X.card:ℝ) (Y.card:ℝ)<=κ*Y.card:=
      mul_le_mul_of_nonneg_left (min_le_right _ _) QJ
     have h3:κ*(Y.card:ℝ)<=(Y.card:ℝ)*(d0-Y.card):=by
      have:κ<=d0-Y.card:=by linarith
      nlinarith
     linarith
 · push Not at hXs
   have h1:=WR H0 Qc side hbip0 d0 hmin0 X hX
   have h2:κ*min (X.card:ℝ) (Y.card:ℝ)<=κ*X.card:=
    mul_le_mul_of_nonneg_left (min_le_left _ _) QJ
   have h3:κ*(X.card:ℝ)<=(X.card:ℝ)*(d0-X.card):=by
    have:κ<=d0-X.card:=by linarith
    nlinarith
   linarith
lemma Wj (H:SimpleGraph V) [DecidableRel H.Adj] (Qc:Bool) (side:V->Bool)
  (hbip:Qc=true-> ∀u v,H.Adj u v->side u≠side v) (d:ℝ)
  (hd: ∀v,d<=H.degree v) (X:Finset (V×Bool)) (hX:X⊆Ql Qc side):
  (X.card:ℝ)*(d-X.card/2)<=eC H X (Ql Qc side\X):=by
 classical
 rw[QP]
 push_cast
 set a:ℕ:=(X.filter λ q=>q.2=true).card with ha
 set b:ℕ:=(X.filter λ q=>q.2=false).card with hb
 have hab:a+b=X.card:=by
  rw[ha,hb,<-Finset.card_union_of_disjoint]
  ·congr 1;ext ⟨x,bb⟩;cases bb<;>simp
  ·rw[Finset.disjoint_filter];intro q _ h1 h2;rw[h1] at h2;exact absurd h2 (by simp)
 set f:V×Bool->ℕ:=λ p=>(X.filter λ q=>q.2≠p.2).card with hf
 have key: ∀p∈X,d-f p<=(((Ql Qc side\X).filter λ q=>Qn H p q).card:ℝ):=by
  intro p hp;have h1:=QbD H Qc side hbip p (hX hp)
  have h2:((Ql Qc side).filter λ q=>Qn H p q)⊆
    ((Ql Qc side\X).filter λ q=>Qn H p q)∪(X.filter λ q=>q.2≠p.2):=by
   intro q hq
   simp only[mem_filter,mem_union,mem_sdiff] at hq⊢
   by_cases h:q∈X
   ·exact Or.inr ⟨h,λ e=>hq.2.2 e.symm⟩
   ·exact Or.inl ⟨⟨hq.1,h⟩,hq.2⟩
  have h3:=(card_le_card h2).trans (card_union_le _ _)
  have h4:(H.degree p.1:ℝ)<=(((Ql Qc side\X).filter λ q=>Qn H p q).card:ℝ)+
    (f p:ℝ):=by
   exact_mod_cast h1.trans h3
  have:=hd p.1;linarith
 have hfs: ∑p∈X,(f p:ℝ)=2*(a:ℝ)*b:=by
  have e1: ∀p∈X,(f p:ℝ)=if p.2=true then(b:ℝ) else(a:ℝ):=by
   intro p _;rcases hp2:p.2 with _ | _
   · simp only[hf,hp2,Bool.false_eq_true,if_false,ha]
     congr 2;ext ⟨x,bb⟩;cases bb<;>simp
   · simp only[hf,hp2,if_true,hb]
     congr 2;ext ⟨x,bb⟩;cases bb<;>simp
  rw[Finset.sum_congr rfl e1,Finset.sum_ite];simp only[Finset.sum_const,nsmul_eq_mul]
  have e2:(X.filter λ p=> ¬p.2=true)=X.filter λ q=>q.2=false:=by
   ext q;simp
  rw[e2,<-ha,<-hb];ring
 have hX2:2*(a:ℝ)*b<=(X.card:ℝ)^2/2:=by
  have:((a+b:ℕ):ℝ)=X.card:=by exact_mod_cast hab
  push_cast at this;rw[<-this];nlinarith[sq_nonneg ((a:ℝ)-b)]
 calc (X.card:ℝ)*(d-X.card/2)<= ∑p∈X,(d-(f p:ℝ)):=by
       rw[Finset.sum_sub_distrib,hfs,sum_const,nsmul_eq_mul];nlinarith
  _<=_:=sum_le_sum key
lemma JL (H0:SimpleGraph V) [DecidableRel H0.Adj] (Qc:Bool)
  (side:V->Bool) (hbip0:Qc=true-> ∀u v,H0.Adj u v->side u≠side v) (Δ s κ d0:ℝ)
  (QJ:0<=κ) (hW:((Ql Qc side).card:ℝ)<=s*Δ)
  (hmin0: ∀v,d0<=H0.degree v) (hauto:κ+s*Δ/4<=d0):
  Zs H0 Qc side κ:=by
 classical
 intro X hX
 set Y:=Ql Qc side\X with hY
 have hXY:(X.card:ℝ)+Y.card=(Ql Qc side).card:=by
  have:=card_sdiff_add_card_eq_card hX;rw[hY];push_cast[<-this];ring
 have hX0:(0:ℝ)<=X.card:=by positivity
 have hY0:(0:ℝ)<=Y.card:=by positivity
 rcases le_total (X.card:ℝ) Y.card with h | h
 · rw[min_eq_left h]
   have h1:=Wj H0 Qc side hbip0 d0 hmin0 X hX
   have hXs:(X.card:ℝ)<=s*Δ/2:=by linarith
   have:κ<=d0-X.card/2:=by linarith
   nlinarith
 · rw[min_eq_right h]
   have hYW:Y⊆Ql Qc side:=sdiff_subset
   have h1:=Wj H0 Qc side hbip0 d0 hmin0 Y hYW
   have hYY:Ql Qc side\Y=X:=by rw[hY,Finset.sdiff_sdiff_eq_self hX]
   rw[hYY,WN] at h1
   have hYs:(Y.card:ℝ)<=s*Δ/2:=by linarith
   have:κ<=d0-Y.card/2:=by linarith
   nlinarith
end Qct
end Qj
end Qa.Qb.Qe
namespace Qa.Qb.Qe
open Finset
namespace Qj
section QcP
open Cut
open scoped Classical
lemma Qbh (D Dw:ℝ) {n n':ℝ} (hn:0<=n) (h:n<=n'):
  T9G.WbG D Dw n<=T9G.WbG D Dw n':=by
 unfold T9G.WbG
 have:Real.log (4*(n+1))<=Real.log (4*(n'+1)):=
  Real.log_le_log (by positivity) (by linarith)
 linarith
structure QdZ (Δ:ℕ) (δ τ γ s gD g0 θ rV rC rT κ:ℝ):Prop where
 QcJ:2^80<=Δ
 gD0:0<=gD
 g00:0<=g0
 rV0:0<=rV
 QJ:0<κ
 ZS:(κ*(s*Δ/2)+(3*Δ*gD+rT)<=τ*(Δ:ℝ)^2/\
   κ+Δ/4<=(1-δ)*Δ-(gD+rV)/2)\/κ+s*Δ/4<=(1-δ)*Δ-(gD+rV)/2
 Zh:0<=δ+(gD+rV)/2/Δ
 ZF:δ+(gD+rV)/2/Δ<=4/25
 h3r:3*(γ*Δ+gD+rC)<κ
 Q7:2*(γ*Δ+gD+rC)<=(1-2*(δ+(gD+rV)/2/Δ))*(κ-3*(γ*Δ+gD+rC))
 Zo:κ-(γ*Δ+gD+rC)<=2*(1-2*(δ+(gD+rV)/2/Δ))*(κ-3*(γ*Δ+gD+rC))
 Qo:0<θ
 QcN:16*T9G.WbG (Δ:ℝ) g0 (16*(Δ:ℝ)^2)<=θ
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}
end QcP
end Qj
end Qa.Qb.Qe
end
section
namespace Qa.Qb.Qe
open Finset
namespace Qj
section Qec
noncomputable def pE (Δ:ℕ):ℝ:=640*Real.log Δ*Real.sqrt (Real.log Δ/Δ)
lemma Jm {Δ K:ℕ} (hΔ:2^K<=Δ):(K:ℝ)*0.6931471803<=Real.log Δ:=by
 have h1:((2:ℝ)^K)<=Δ:=by exact_mod_cast hΔ
 have h2:Real.log ((2:ℝ)^K)<=Real.log Δ:=Real.log_le_log (by positivity) h1
 rw[Real.log_pow] at h2;have:=Real.log_two_gt_d9;have hK:(0:ℝ)<=K:=Nat.cast_nonneg _;nlinarith
lemma Qdz {Δ:ℕ} (hx:0<=Real.log Δ) (hΔ:0<Δ):
  Real.sqrt (Real.log Δ/Δ)^2=Real.log Δ/Δ:=
 Real.sq_sqrt (div_nonneg hx (Nat.cast_nonneg _))
lemma JT {Δ:ℕ} (hx:0<=Real.log Δ) (hΔ:0<Δ):
  pE Δ^2*Δ=409600*Real.log Δ^3:=by
 have hΔr:(0:ℝ)<Δ:=by exact_mod_cast hΔ
 unfold pE
 rw[mul_pow,mul_pow,Qdz hx hΔ]
 field_simp
 ring
lemma QbW (Δ:ℕ) (hx:0<=Real.log Δ):0<=pE Δ:=by
 unfold pE;positivity
lemma W7 {y:ℝ} (hy:y<1):Real.exp y<=1/(1-y):=by
 have h:=Real.add_one_le_exp (-y);rw[Real.exp_neg] at h;have hpos:=Real.exp_pos y;rw[le_div_iff₀ (by linarith)]
 have:(1-y)<=(Real.exp y)⁻¹:=by linarith
 calc Real.exp y*(1-y)<=Real.exp y*(Real.exp y)⁻¹:=
       mul_le_mul_of_nonneg_left this hpos.le
  _=1:=mul_inv_cancel₀ hpos.ne'
lemma JY {Δ0 Δ:ℝ} (h0:0<Δ0) (hle:Δ0<=Δ) (hL:3<=Real.log Δ0):
  Real.log Δ^3/Δ<=Real.log Δ0^3/Δ0:=by
 have hΔ:0<Δ:=lt_of_lt_of_le h0 hle
 set L0:=Real.log Δ0 with hL0
 set u:=Real.log (Δ/Δ0) with hu
 have hu0:0<=u:=Real.log_nonneg (by rw[le_div_iff₀ h0];linarith)
 have hlog:Real.log Δ=L0+u:=by
  rw[hu,Real.log_div hΔ.ne' h0.ne'];ring
 have ht:Real.exp u=Δ/Δ0:=by rw[hu,Real.exp_log (by positivity)]
 have hL0pos:0<L0:=by linarith
 have h1:L0+u<=L0*Real.exp (u/L0):=by
  have:=Real.add_one_le_exp (u/L0);have e:L0*(u/L0+1)=L0+u:=by field_simp;ring
  nlinarith
 have h2:(L0+u)^3<=L0^3*Real.exp (u/L0)^3:=by
  have hp:0<=L0+u:=by linarith
  calc(L0+u)^3<=(L0*Real.exp (u/L0))^3:=pow_le_pow_left₀ hp h1 3
   _=L0^3*Real.exp (u/L0)^3:=by ring
 have h3:Real.exp (u/L0)^3<=Real.exp u:=by
  rw[<-Real.exp_nat_mul];apply Real.exp_le_exp.mpr;have:(3:ℝ)*(u/L0)=u*(3/L0):=by ring
  push_cast;rw[this];have h3L:3/L0<=1:=by rw[div_le_one hL0pos];linarith
  nlinarith
 rw[hlog,div_le_div_iff₀ hΔ h0]
 have h4:(L0+u)^3<=L0^3*(Δ/Δ0):=by
  rw[<-ht];nlinarith[pow_pos hL0pos 3]
 rw[mul_div_assoc'] at h4
 rw[le_div_iff₀ h0] at h4
 linarith
lemma JZ {Δ K:ℕ} (hK:5<=K) (hΔ:2^K<=Δ):
  pE Δ^2<=409600*((K:ℝ)*0.6931471808)^3/2^K:=by
 have hΔ0:0<Δ:=lt_of_lt_of_le (by positivity) hΔ
 have hΔr:(0:ℝ)<Δ:=by exact_mod_cast hΔ0
 have hx:=Jm hΔ
 have hx0:0<=Real.log Δ:=by
  have:(0:ℝ)<=(K:ℝ)*0.6931471803:=by positivity
  linarith
 have e:=JT hx0 hΔ0
 have hp:pE Δ^2=409600*(Real.log Δ^3/Δ):=by
  rw[mul_div_assoc',eq_div_iff hΔr.ne'];exact e
 have h2K:(0:ℝ)<2^K:=by positivity
 have hle:(2:ℝ)^K<=Δ:=by exact_mod_cast hΔ
 have hL:Real.log ((2:ℝ)^K)=K*Real.log 2:=by rw[Real.log_pow]
 have hL3:3<=Real.log ((2:ℝ)^K):=by
  rw[hL];have:=Real.log_two_gt_d9;have hK':(5:ℝ)<=K:=by exact_mod_cast hK
  nlinarith
 have hm:=JY h2K hle hL3
 have hLu:Real.log ((2:ℝ)^K)<=K*0.6931471808:=by
  rw[hL];have:=Real.log_two_lt_d9;have:(0:ℝ)<=K:=Nat.cast_nonneg _;nlinarith
 have hL0:0<=Real.log ((2:ℝ)^K):=by linarith
 have hc:Real.log ((2:ℝ)^K)^3<=((K:ℝ)*0.6931471808)^3:=pow_le_pow_left₀ hL0 hLu 3
 rw[hp,mul_div_assoc]
 apply mul_le_mul_of_nonneg_left _ (by norm_num)
 exact hm.trans (div_le_div_of_nonneg_right hc h2K.le)
lemma ZP {Δ K:ℕ} (hK:5<=K) (hΔ:2^K<=Δ) {b:ℝ} (QM:0<=b)
  (hb:409600*((K:ℝ)*0.6931471808)^3/2^K<=b^2):pE Δ<=b:=by
 have hΔ0:0<Δ:=lt_of_lt_of_le (by positivity) hΔ
 have hx:=Jm hΔ
 have hp0:=QbW Δ (by
  have:(0:ℝ)<=(K:ℝ)*0.6931471803:=by positivity
  linarith)
 have hsq:=JZ hK hΔ
 nlinarith
end Qec
end Qj
end Qa.Qb.Qe
end
section
namespace Qa.Qb.T10H
open Finset Qa.Qb.T9 Qa.Qb.T9Eq
section Qt
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
structure Qu (𝒯:Finset (Finset α)) (w:Finset α->ℝ) (N:ι->Finset α) (W:ℝ):Prop where
 ZN: ∀f∈𝒯,f.card=3
 lin: ∀f∈𝒯,∀f'∈𝒯,∀g h,g≠h->g∈f->h∈f->g∈f'->h∈f'->f=f'
 w0: ∀f∈𝒯,0<=w f
 wW: ∀f∈𝒯,w f<=W
 W0:0<=W
 WZ: ∀e,∑f∈𝒯 with e∈f,w f=1
 J7: ∀v,∀f∈𝒯,(f∩N v).card<=2
 QdK : ∀ e, ∃ u v, ∀ f ∈ 𝒯, e ∈ f -> f.erase e ⊆ N u ∪ N v
variable {𝒯 : Finset (Finset α)} {w : Finset α -> ℝ} {N : ι -> Finset α} {W : ℝ}
theorem Qt.Qd1 {m:ℝ} (hS:Qt 𝒯 w N m)
  (hend: ∀e,∃u v,∀f∈𝒯,e∈f->f.erase e⊆N u∪N v):Qu 𝒯 w N (8/m) where
 ZN:=hS.ZN
 lin:=hS.lin
 w0:=hS.w0
 wW:=hS.w8
 W0:=by have:=hS.hm;positivity
 WZ:=hS.WZ
 J7:=hS.J7
 QdK := hend
theorem Qb8 (hS:Qu 𝒯 w N W):3* ∑f∈𝒯,w f=Fintype.card α:=by
 have h1: ∑e:α,∑f∈𝒯 with e∈f,w f=Fintype.card α:=by
  simp[hS.WZ]
 have h2: ∑e:α,∑f∈𝒯 with e∈f,w f= ∑f∈𝒯,(3:ℝ)*w f:=by
  simp_rw [Finset.sum_filter];rw[Finset.sum_comm];refine Finset.sum_congr rfl λ f hf=> ?_;rw[Finset.sum_ite_mem Finset.univ f (λ _=>w f)];simp[Finset.univ_inter,hS.ZN f hf]
 rw[<-h1,h2,Finset.mul_sum]
theorem QbU (hS:Qu 𝒯 w N W) {g h:α} (hgh:g≠h):
  ∑f∈𝒯 with(g∈f/\h∈f),w f<=W:=by
 by_cases hex: ∃f0∈𝒯,g∈f0/\h∈f0
 · obtain⟨f0,hf0,hg0,hh0⟩:=hex
   have:𝒯.filter (λ f=>g∈f/\h∈f)={f0}:=by
    ext f;simp only[Finset.mem_filter,Finset.mem_singleton];constructor
    ·rintro⟨hf,hg,hh⟩;exact hS.lin f hf f0 hf0 g h hgh hg hh hg0 hh0
    ·rintro rfl;exact⟨hf0,hg0,hh0⟩
   rw[this,Finset.sum_singleton];exact hS.wW f0 hf0
 · have:𝒯.filter (λ f=>g∈f/\h∈f)=∅:=by
    rw[Finset.filter_eq_empty_iff];intro f hf hc;exact hex ⟨f,hf,hc⟩
   rw[this,Finset.sum_empty];exact hS.W0
theorem Qcx (hS:Qu 𝒯 w N W) (e:α):Aw 𝒯 w Finset.univ e=1:=by
 rw[<-hS.WZ e];unfold Aw;congr 1;ext f;simp
theorem Qbp (hS:Qu 𝒯 w N W) (L:Finset α) (e:α):Aw 𝒯 w L e<=1:=by
 rw[<-hS.WZ e];unfold Aw;refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
 · intro f hf
   rw[Finset.mem_filter] at hf⊢
   exact⟨hf.1,hf.2.1⟩
 · intro f hf _
   exact hS.w0 f (Finset.mem_filter.mp hf).1
theorem Qc3 (hS:Qu 𝒯 w N W) (e:α) (U S:Finset α)
  (hU: ∀f∈𝒯,e∈f->f.erase e⊆U):
  Dk 𝒯 w Finset.univ e S<=((S∩U).card:ℝ)*W:=by
 have h1:Dk 𝒯 w Finset.univ e S<= ∑g∈S∩U,∑f∈𝒯 with(e∈f/\f.erase e⊆Finset.univ),
   w f*(if g∈f.erase e then 1 else 0):=by
  unfold Dk
  rw[Finset.sum_comm]
  refine Finset.sum_le_sum λ f hf=> ?_
  have hf':=Finset.mem_filter.mp hf
  have hw:=hS.w0 f hf'.1
  rw[<-Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hw
  split_ifs with hd
  ·exact Finset.sum_nonneg λ g _=>by split_ifs<;>norm_num
  · rw[Finset.not_disjoint_iff] at hd
    obtain⟨g,hg1,hg2⟩:=hd
    have hgU:g∈S∩U:=Finset.mem_inter.mpr ⟨hg2,hU f hf'.1 hf'.2.1 hg1⟩
    have:=Finset.single_le_sum (f:=λ g=>if g∈f.erase e then(1:ℝ) else 0)
     (λ g _=>by split_ifs<;>norm_num) hgU
    simpa[hg1] using this
 refine h1.trans ?_
 rw[<-nsmul_eq_mul,<-Finset.sum_const]
 refine Finset.sum_le_sum λ g _=> ?_
 by_cases hge:g=e
 · subst hge
   have: ∀f:Finset α,(if g∈f.erase g then(1:ℝ) else 0)=0:=λ f=>by simp
   simp only[this,mul_zero,Finset.sum_const_zero]
   exact hS.W0
 · refine le_trans ?_ (QbU hS (Ne.symm hge))
   rw[Finset.sum_filter,Finset.sum_filter]
   refine Finset.sum_le_sum λ f hf=> ?_
   have hw:=hS.w0 f hf
   by_cases c2:e∈f/\g∈f
   · rw[if_pos c2]
     split_ifs<;>simp[hw]
   · rw[if_neg c2]
     by_cases he:e∈f
     · have:g∉f.erase e:=λ hc=>c2 ⟨he,Finset.mem_of_mem_erase hc⟩
       simp[this]
     ·simp[he]
theorem Qef (hS:Qu 𝒯 w N W) (L:Finset α) (e:α) (Δ:ℝ)
  (hdeg: ∀v,((N v\L).card:ℝ)<=Δ):
  1-2*Δ*W<=Aw 𝒯 w L e:=by
 obtain⟨u,v,huv⟩:=hS.QdK e
 have hLS:L=Finset.univ\(Finset.univ\L):=by
  rw[Finset.sdiff_sdiff_eq_self (Finset.subset_univ L)]
 have h1:Aw 𝒯 w L e=1-Dk 𝒯 w Finset.univ e (Finset.univ\L):=by
  conv_lhs=>rw[hLS]
  rw[Qam,Qcx hS]
 rw[h1]
 have h2:=Qc3 hS e (N u∪N v) (Finset.univ\L) huv
 have h3:((Finset.univ\L)∩(N u∪N v)).card<=(N u\L).card+(N v\L).card:=by
  rw[Finset.inter_union_distrib_left]
  refine(Finset.card_union_le _ _).trans (add_le_add (Finset.card_le_card ?_)
   (Finset.card_le_card ?_))
  · intro x hx;simp only[Finset.mem_inter,Finset.mem_sdiff,Finset.mem_univ,true_and] at hx⊢
    exact⟨hx.2,hx.1⟩
  · intro x hx;simp only[Finset.mem_inter,Finset.mem_sdiff,Finset.mem_univ,true_and] at hx⊢
    exact⟨hx.2,hx.1⟩
 have h4:(((Finset.univ\L)∩(N u∪N v)).card:ℝ)<=2*Δ:=by
  have:(((Finset.univ\L)∩(N u∪N v)).card:ℝ)
     <=((N u\L).card:ℝ)+((N v\L).card:ℝ):=by exact_mod_cast h3
  linarith[hdeg u,hdeg v]
 have:=mul_le_mul_of_nonneg_right h4 hS.W0
 linarith
noncomputable def Z0 (𝒯:Finset (Finset α)) (w:Finset α->ℝ) (q:ℝ) (L:Finset α):
  Finset α⊕α->ℝ
 | Sum.inl f=>if f∈𝒯 then(if f⊆L then q*w f else 0) else 0
 | Sum.inr _=>0
noncomputable def pP (𝒯:Finset (Finset α)) (w:Finset α->ℝ) (q:ℝ) (L:Finset α):
  Ev α->ℝ
 | none=>1- ∑b,Z0 𝒯 w q L b
 | some b=>Z0 𝒯 w q L b
theorem JH (q:ℝ) (L:Finset α) (φ:Ev α->ℝ):
  ∑b,Z0 𝒯 w q L b*φ (some b)
   =q* ∑f∈𝒯 with f⊆L,w f*φ (some (Sum.inl f)):=by
 rw[Fintype.sum_sum_type]
 simp only[Z0,zero_mul,Finset.sum_const_zero,add_zero]
 simp_rw [ite_mul,zero_mul]
 rw[<-Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
 rw[<-Finset.sum_filter,Finset.mul_sum]
 exact Finset.sum_congr rfl λ f _=>by ring
theorem Qaf (q:ℝ) (L:Finset α) (φ:Ev α->ℝ):
  ∑ev,pP 𝒯 w q L ev*φ ev
   =(1- ∑b,Z0 𝒯 w q L b)*φ none+ ∑b,Z0 𝒯 w q L b*φ (some b):=by
 rw[Fintype.sum_option]
 rfl
theorem Qcd (hS:Qu 𝒯 w N W) (q:ℝ) (hq:0<=q) (L:Finset α):
  ∑b,Z0 𝒯 w q L b=q* ∑f∈𝒯 with f⊆L,w f:=by
 have:=JH (𝒯:=𝒯) (w:=w) q L (λ _=>1)
 simpa using this
theorem Qat (hS:Qu 𝒯 w N W) (q:ℝ) (hq:0<=q) (L:Finset α)
  (hL:q*Fintype.card α<=1): ∑b,Z0 𝒯 w q L b<=1/3:=by
 rw[Qcd hS q hq]
 have h1: ∑f∈𝒯 with f⊆L,w f<= ∑f∈𝒯,w f:=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
   (λ f hf _=>hS.w0 f hf)
 have h3:=Qb8 hS
 have:=mul_le_mul_of_nonneg_left h1 hq
 nlinarith
theorem Qbn (hS:Qu 𝒯 w N W) (q:ℝ) (hq:0<=q) (L:Finset α)
  (b:Finset α⊕α):0<=Z0 𝒯 w q L b:=by
 rcases b with f | e
 · simp only[Z0]
   split_ifs with h1 h2
   ·exact mul_nonneg hq (hS.w0 f h1)
   ·exact le_rfl
   ·exact le_rfl
 ·simp[Z0]
theorem QS (hS:Qu 𝒯 w N W) (q:ℝ) (hq:0<=q) (L:Finset α)
  (hL:q*Fintype.card α<=1) (ev:Ev α):0<=pP 𝒯 w q L ev:=by
 rcases ev with _ | b
 · have:=Qat hS q hq L hL
   simp only[pP];linarith
 ·exact Qbn hS q hq L b
theorem Q8 (q:ℝ) (L:Finset α): ∑ev,pP 𝒯 w q L ev=1:=by
 have:=Qaf (𝒯:=𝒯) (w:=w) q L (λ _=>1);simp only[mul_one] at this;rw[this];ring
theorem JD (q:ℝ) (L:Finset α) (ev:Ev α) (h:pP 𝒯 w q L ev≠0):
  ev=none\/ ∃f∈𝒯,f⊆L/\ev=some (Sum.inl f):=by
 rcases ev with _ | b
 ·exact Or.inl rfl
 · right
   rcases b with f | e
   · simp only[pP,Z0] at h
     by_cases h1:f∈𝒯
     · by_cases h2:f⊆L
       ·exact⟨f,h1,h2,rfl⟩
       ·simp[h1,h2] at h
     ·simp[h1] at h
   ·simp[pP,Z0] at h
noncomputable def QZ (𝒯:Finset (Finset α)) (w:Finset α->ℝ) (q:ℝ) {T:ℕ}
  (x:St α T):Ev α->ℝ:=pP 𝒯 w q x.1
noncomputable def KE (𝒯:Finset (Finset α)) (w:Finset α->ℝ) (q:ℝ) (T:ℕ):
  St α T->St α T->ℝ:=JN (QZ 𝒯 w q) (nx T)
def QdV (N:ι->Finset α) (Δ:ℝ) {T:ℕ} (x:St α T):Prop:=
 ∀v,((N v\x.1).card:ℝ)<=Δ
theorem J6 (q:ℝ) (L:Finset α) {g:α} (hg:g∈L):
  ∑ev,pP 𝒯 w q L ev*(if g∈ks ev then 1 else 0)=q*Aw 𝒯 w L g:=by
 rw[Qaf]
 have hrs:=JH (𝒯:=𝒯) (w:=w) q L (λ ev=>if g∈ks ev then 1 else 0)
 beta_reduce at hrs
 rw[hrs]
 have h1: ∑f∈𝒯 with f⊆L,w f*(if g∈ks (some (Sum.inl f)) then(1:ℝ) else 0)
   =Aw 𝒯 w L g:=by
  unfold Aw
  simp_rw [mul_ite,mul_one,mul_zero]
  rw[<-Finset.sum_filter,Finset.filter_filter]
  congr 1
  ext f
  rw[Finset.mem_filter,Finset.mem_filter]
  show f∈𝒯/\f⊆L/\g∈f↔f∈𝒯/\g∈f/\f.erase g⊆L
  have hsub:f⊆L↔f.erase g⊆L:=by
   rw[<-Finset.subset_insert_iff,Finset.insert_eq_of_mem hg]
  rw[hsub]
  tauto
 rw[h1]
 simp[ks]
theorem WB (hS:Qu 𝒯 w N W) (q:ℝ) (hq:0<=q) (L:Finset α) {g:α}
  (hg:g∈L):
  ∑ev,pP 𝒯 w q L ev*(if g∈ks ev then 1 else 0)<=q:=by
 rw[J6 q L hg]
 exact mul_le_of_le_one_right hq (Qbp hS L g)
theorem Qb6 (hS:Qu 𝒯 w N W) (q:ℝ) (hq:0<=q) (L:Finset α) {g:α}
  (hg:g∈L) (Δ:ℝ) (hdeg: ∀v,((N v\L).card:ℝ)<=Δ):
  q*(1-2*Δ*W)<= ∑ev,pP 𝒯 w q L ev*(if g∈ks ev then 1 else 0):=by
 rw[J6 q L hg]
 exact mul_le_mul_of_nonneg_left (Qef hS L g Δ hdeg) hq
theorem Qbs (hS:Qu 𝒯 w N W) (q:ℝ) (hq:0<=q) (L:Finset α) {g h:α}
  (hgh:g≠h):
  ∑ev,pP 𝒯 w q L ev*(if g∈ks ev/\h∈ks ev then 1 else 0)<=q*W:=by
 rw[Qaf]
 have hrs:=JH (𝒯:=𝒯) (w:=w) q L (λ ev=>if g∈ks ev/\h∈ks ev then 1 else 0)
 beta_reduce at hrs
 rw[hrs]
 simp only[ks,Finset.notMem_empty,false_and,if_false,mul_zero,zero_add]
 refine mul_le_mul_of_nonneg_left ?_ hq
 refine le_trans ?_ (QbU hS hgh)
 rw[Finset.sum_filter,Finset.sum_filter]
 refine Finset.sum_le_sum λ f hf=> ?_
 have hw:=hS.w0 f hf
 show (if f⊆L then w f*(if g∈f/\h∈f then(1:ℝ) else 0) else 0)
   <=if g∈f/\h∈f then w f else 0
 by_cases hc:g∈f/\h∈f<;>by_cases hs:f⊆L<;>simp[hc,hs,hw]
def JA (𝒯:Finset (Finset α)) {T:ℕ} (x:St α T):Prop:=
 x.2.1=∅/\(∀g∈x.2.2.1,g∈𝒯)/\x.1=Finset.univ\x.2.2.1.biUnion id/\
  (∀g∈x.2.2.1,∀g'∈x.2.2.1,g≠g'->Disjoint g g')
theorem Qdd (T:ℕ):JA 𝒯 (x0 α T):=by
 refine⟨rfl,by simp[x0],by simp[x0],by simp[x0]⟩
theorem Qci {T:ℕ} {x:St α T} (hI:JA 𝒯 x) (q:ℝ)
  (ev:Ev α) (h:pP 𝒯 w q x.1 ev≠0):JA 𝒯 (nx T x ev):=by
 obtain⟨h1,h2,h3,h4⟩:=hI
 rcases JD q x.1 ev h with rfl | ⟨f,hf,hfL,rfl⟩
 · refine⟨?_, ?_, ?_, ?_⟩
   · show x.2.1∪∅=∅
     rw[Finset.union_empty,h1]
   · intro g hg
     exact h2 g (by simpa[nx,tk] using hg)
   · show x.1\∅=_
     rw[Finset.sdiff_empty,h3];simp[nx,tk]
   · intro g hg g' hg' hne
     exact h4 g (by simpa[nx,tk] using hg) g' (by simpa[nx,tk] using hg') hne
 · have hPf: ∀g∈x.2.2.1,Disjoint f g:=by
    intro g hg;rw[Finset.disjoint_left];intro y hy hyg;have hyL:y∈x.1:=hfL hy;rw[h3] at hyL
    simp only[Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_biUnion,
     id] at hyL
    exact hyL ⟨g,hg,hyg⟩
   have hP':(nx T x (some (Sum.inl f))).2.2.1=insert f x.2.2.1:=by
    simp[nx,tk,Finset.union_comm]
   refine⟨?_, ?_, ?_, ?_⟩
   · show x.2.1∪∅=∅
     rw[Finset.union_empty,h1]
   · intro g hg
     rw[hP',Finset.mem_insert] at hg
     rcases hg with rfl | hg
     ·exact hf
     ·exact h2 g hg
   · show x.1\f=_
     rw[hP',h3,Finset.biUnion_insert]
     ext y;simp only[Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_union,id]
     tauto
   · intro g hg g' hg' hne
     rw[hP',Finset.mem_insert] at hg hg'
     rcases hg with rfl | hg<;>rcases hg' with rfl | hg'
     ·exact absurd rfl hne
     ·exact hPf g' hg'
     ·exact(hPf g hg).symm
     ·exact h4 g hg g' hg' hne
theorem Jn (hS:Qu 𝒯 w N W) (q:ℝ) (hq:0<=q) {T:ℕ} (Δ:ℝ)
  {x:St α T} (hD:QdV N Δ x) {g:α} (hg:g∈x.1):
  q*(1-2*Δ*W)<= ∑ev,QZ 𝒯 w q x ev*(if g∈ks ev then 1 else 0):=
 Qb6 hS q hq x.1 hg Δ hD
theorem WS (hS:Qu 𝒯 w N W) (q:ℝ) (hq:0<=q) (T:ℕ)
  (hL:q*Fintype.card α<=1):IsKernel (KE 𝒯 w q T):=by
 refine⟨λ x y=>W8 _ _ x y (QS hS q hq x.1 hL),λ x=> ?_⟩
 have:=WI (QZ 𝒯 w q) (nx T) x (λ _=>1)
 simp only[mul_one] at this
 unfold KE;rw[this];exact Q8 q x.1
theorem Ju {T:ℕ} (q:ℝ) (x:St α T) (F:St α T->ℝ):
  ∑y,KE 𝒯 w q T x y*F y= ∑ev,QZ 𝒯 w q x ev*F (nx T x ev):=
 WI _ _ x F
theorem Ji {T:ℕ} (q:ℝ) (x y:St α T) (h:0<KE 𝒯 w q T x y):
  ∃ev,QZ 𝒯 w q x ev≠0/\nx T x ev=y:=Qa2 _ _ x y h
end Qt
end Qa.Qb.T10H
end
section
namespace Qa.Qb.T10H
open Finset Qa.Qb.T9 Qa.Qb.T9Eq
 Qa.Qb.Freedman
section Cnt
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α -> ℝ} {N : ι -> Finset α} {W : ℝ}
noncomputable def QA (I:Finset (α×α)) (L:Finset α):ℝ:=
 ∑ab∈I,if(ab.1∉L\/ab.2∉L) then 1 else 0
noncomputable def QY (I:Finset (α×α)) (L K:Finset α):ℝ:=
 ∑ab∈I,if((ab.1∈L/\ab.2∈L)/\(ab.1∈K\/ab.2∈K)) then 1 else 0
noncomputable def wt (ab:α×α):ℝ:=if ab.1=ab.2 then 1 else 2
def Q9 (𝒯:Finset (Finset α)) (I:Finset (α×α)) (h:ℕ):Prop:=
 ∀f∈𝒯,(I.filter (λ ab=>ab.1∈f\/ab.2∈f)).card<=h
def diag (M:Finset α):Finset (α×α):=M.image (λ g=>(g,g))
omit [Fintype α] in
theorem WA (ab:α×α):0<=wt ab:=by unfold wt;split_ifs<;>norm_num
omit [Fintype α] in
theorem QbR (I:Finset (α×α)) (L K:Finset α):
  QA I (L\K)=QA I L+QY I L K:=by
 unfold QA QY
 rw[<-Finset.sum_add_distrib]
 refine Finset.sum_congr rfl λ ab _=> ?_
 simp only[Finset.mem_sdiff]
 by_cases h1:ab.1∈L<;>by_cases h2:ab.2∈L<;>by_cases k1:ab.1∈K<;>
  by_cases k2:ab.2∈K<;>simp[h1,h2,k1,k2]
omit [Fintype α] in
theorem QaJ (I:Finset (α×α)) (L:Finset α):0<=QA I L:=
 Finset.sum_nonneg λ _ _=>by split_ifs<;>norm_num
omit [Fintype α] in
theorem QaO (I:Finset (α×α)) (L K:Finset α):0<=QY I L K:=
 Finset.sum_nonneg λ _ _=>by split_ifs<;>norm_num
theorem QbK (I:Finset (α×α)):QA I Finset.univ=0:=by
 unfold QA;simp
omit [Fintype α] in
theorem ZM (M L:Finset α):QA (diag M) L=((M\L).card:ℝ):=by
 unfold QA diag;rw[Finset.sum_image (λ a _ b _ h=>by simpa using congrArg Prod.fst h)]
 simp only[or_self];rw[show M\L=M.filter (λ g=>g∉L) by ext;simp,Finset.natCast_card_filter]
omit [Fintype α] in
theorem ZO (M:Finset α): ∑ab∈diag M,wt ab=(M.card:ℝ):=by
 unfold diag wt;rw[Finset.sum_image (λ a _ b _ h=>by simpa using congrArg Prod.fst h)]
 simp
omit [Fintype α] in
theorem Wy (𝒯:Finset (Finset α)) (M:Finset α) (h:ℕ)
  (hM: ∀f∈𝒯,(f∩M).card<=h):Q9 𝒯 (diag M) h:=by
 intro f hf
 refine le_trans ?_ (hM f hf)
 unfold diag
 rw[Finset.filter_image]
 refine(Finset.card_image_le).trans (Finset.card_le_card ?_)
 intro g hg
 simp only[Finset.mem_filter,or_self] at hg
 exact Finset.mem_inter.mpr ⟨hg.2,hg.1⟩
theorem QbH (hS:Qu 𝒯 w N W) (v:ι):Q9 𝒯 (diag (N v)) 2:=
 Wy 𝒯 (N v) 2 (λ f hf=>hS.J7 v f hf)
theorem QbE (hS:Qu 𝒯 w N W):Q9 𝒯 (diag Finset.univ) 3:=
 Wy 𝒯 Finset.univ 3 (λ f hf=>by rw[Finset.inter_univ,hS.ZN f hf])
theorem Qa6 {I:Finset (α×α)} {h:ℕ} (hH:Q9 𝒯 I h) (q:ℝ) (L:Finset α)
  (ev:Ev α) (hev:pP 𝒯 w q L ev≠0):QY I L (ks ev)<=h:=by
 rcases JD q L ev hev with rfl | ⟨f,hf,-,rfl⟩
 ·unfold QY;simp[ks]
 · refine le_trans ?_ (Nat.cast_le.mpr (hH f hf))
   push_cast
   unfold QY
   rw[Finset.natCast_card_filter]
   refine Finset.sum_le_sum λ ab _=> ?_
   by_cases h1:ab.1∈f\/ab.2∈f
   ·rw[if_pos h1];split_ifs<;>norm_num
   ·rw[if_neg h1,if_neg];exact λ h=>h1 h.2
theorem Qcj (hS:Qu 𝒯 w N W) (q:ℝ) (hq:0<=q) (hL:q*Fintype.card α<=1)
  (I:Finset (α×α)) (L:Finset α):
  ∑ev,pP 𝒯 w q L ev*QY I L (ks ev)<=q* ∑ab∈I,wt ab:=by
 unfold QY
 simp_rw [Finset.mul_sum]
 rw[Finset.sum_comm]
 refine Finset.sum_le_sum λ ab _=> ?_
 have hp:=QS hS q hq L hL
 by_cases hl:ab.1∈L/\ab.2∈L
 · have QO:=WB hS q hq L hl.1
   have hb2:=WB hS q hq L hl.2
   have hpt: ∀ev,pP 𝒯 w q L ev*
     (if(ab.1∈L/\ab.2∈L)/\(ab.1∈ks ev\/ab.2∈ks ev) then(1:ℝ) else 0)
      <=pP 𝒯 w q L ev*(if ab.1∈ks ev then 1 else 0)
      +(if ab.1=ab.2 then 0 else pP 𝒯 w q L ev*(if ab.2∈ks ev then 1 else 0)):=by
    intro ev
    have:=hp ev
    by_cases e12:ab.1=ab.2
    · rw[if_pos e12];rw[<-e12]
      by_cases k:ab.1∈ks ev<;>simp[k,hl]
    · rw[if_neg e12]
      by_cases k1:ab.1∈ks ev<;>by_cases k2:ab.2∈ks ev<;>simp[k1,k2,hl]<;>
       linarith
   refine(Finset.sum_le_sum λ ev _=>hpt ev).trans ?_
   rw[Finset.sum_add_distrib]
   unfold wt
   by_cases e12:ab.1=ab.2
   · simp only[e12,if_true,Finset.sum_const_zero,add_zero,mul_one]
     rw[<-e12];exact QO
   · simp only[e12,if_false]
     linarith
 · have: ∀ev,pP 𝒯 w q L ev*
     (if(ab.1∈L/\ab.2∈L)/\(ab.1∈ks ev\/ab.2∈ks ev) then(1:ℝ) else 0)=0:=by
    intro ev;rw[if_neg (λ h=>hl h.1)];ring
   simp only[this,Finset.sum_const_zero]
   exact mul_nonneg hq (WA ab)
noncomputable def Zc (I:Finset (α×α)) (c:ℝ) {T:ℕ} (y:St α T):ℝ:=
 QA I y.1-c*(ck y:ℝ)
theorem Qdh (I:Finset (α×α)) (c:ℝ) {T:ℕ} {x:St α T} (hT:ck x<T)
  (ev:Ev α):Zc I c (nx T x ev)-Zc I c x=QY I x.1 (ks ev)-c:=by
 unfold Zc
 rw[Q2 hT ev,show (nx T x ev).1=x.1\ks ev from rfl,QbR]
 push_cast;ring
theorem W5 (hS:Qu 𝒯 w N W) (q:ℝ) (hq:0<=q) (hL:q*Fintype.card α<=1)
  {I:Finset (α×α)} {h:ℕ} (hH:Q9 𝒯 I h) {c:ℝ} (hc:q* ∑ab∈I,wt ab<=c)
  {T:ℕ} (x:St α T) (hT:ck x<T):
  ∑ev,QZ 𝒯 w q x ev*(Zc I c (nx T x ev)-Zc I c x)<=0/\
  ∑ev,QZ 𝒯 w q x ev*(Zc I c (nx T x ev)-Zc I c x)^2<=h*c+c^2/\
  ∀ev,QZ 𝒯 w q x ev≠0->Zc I c (nx T x ev)-Zc I c x<=h:=by
 have hp:=QS hS q hq x.1 hL
 have h1:=Q8 (𝒯:=𝒯) (w:=w) q x.1
 have hm:=Qcj hS q hq hL I x.1
 have hc0:0<=c:=le_trans (mul_nonneg hq (Finset.sum_nonneg λ ab _=>WA ab)) hc
 simp only[Qdh I c hT]
 unfold QZ
 refine⟨?_, ?_,λ ev hev=> ?_⟩
 · have: ∑ev,pP 𝒯 w q x.1 ev*(QY I x.1 (ks ev)-c)
     = ∑ev,pP 𝒯 w q x.1 ev*QY I x.1 (ks ev)-c* ∑ev,pP 𝒯 w q x.1 ev:=by
    rw[Finset.mul_sum,<-Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl λ ev _=>by ring
   rw[this,h1];linarith
 · have hpt: ∀ev,pP 𝒯 w q x.1 ev*(QY I x.1 (ks ev)-c)^2
      <=h*(pP 𝒯 w q x.1 ev*QY I x.1 (ks ev))+c^2*pP 𝒯 w q x.1 ev:=by
    intro ev
    by_cases h0:pP 𝒯 w q x.1 ev=0
    ·rw[h0];simp
    · have hle:=Qa6 hH q x.1 ev h0
      have hge:=QaO I x.1 (ks ev)
      have hpe:=hp ev
      have:(QY I x.1 (ks ev)-c)^2<=h*QY I x.1 (ks ev)+c^2:=by
       nlinarith
      nlinarith
   refine(Finset.sum_le_sum λ ev _=>hpt ev).trans ?_
   rw[Finset.sum_add_distrib,<-Finset.mul_sum,<-Finset.mul_sum,h1]
   have:(h:ℝ)* ∑ev,pP 𝒯 w q x.1 ev*QY I x.1 (ks ev)<=h*c:=
    mul_le_mul_of_nonneg_left (hm.trans hc) (by positivity)
   linarith
 · have:=Qa6 hH q x.1 ev hev
   linarith
def Qbv {ρ:Type} (I:ρ->Finset (α×α)) (Δc:ρ->ℝ) {T:ℕ} (x:St α T):Prop:=
 ∀r,QA (I r) x.1<=Δc r
noncomputable def Xc (T:ℕ) (h:ℕ) (c Δc θ:ℝ):ℝ:=
 θ*(Δc-c*T)-bk (θ*h)*θ^2*(T*(h*c+c^2))
theorem Qbu (T:ℕ) (h:ℕ) (c Δc θ:ℝ) (hc:0<=c) (Qo:0<=θ)
  (hθ1:θ*h<=1) (j:ℕ) (hj:j<=T):
  -θ*((Δc-c*j)-0)+bk (θ*h)*θ^2* ∑_k∈Finset.Ico 0 j,((h:ℝ)*c+c^2)
    <= -Xc T h c Δc θ:=by
 unfold Xc
 rw[Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.sub_zero]
 have hjT:(j:ℝ)<=T:=by exact_mod_cast hj
 have hbk:=QQ (mul_nonneg Qo (Nat.cast_nonneg h))
 have hv:0<=(h:ℝ)*c+c^2:=by positivity
 have e1:θ*(c*j)<=θ*(c*T):=
  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hjT hc) Qo
 have e2:bk (θ*h)*θ^2*((j:ℝ)*((h:ℝ)*c+c^2))
    <=bk (θ*h)*θ^2*((T:ℝ)*((h:ℝ)*c+c^2)):=
  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hjT hv) (by positivity)
 nlinarith
theorem QcG {T:ℕ} (q:ℝ) (n:ℕ) {x y:St α T} (hI:JA 𝒯 x) (hn:ck x+n<=T)
  (hr:Wa (KE 𝒯 w q T) n x y):JA 𝒯 y/\ck y=ck x+n:=by
 induction n generalizing x with
 | zero=>rw[show y=x from hr];exact⟨hI,rfl⟩
 | succ n ih=>
  obtain⟨z,hz,hzy⟩:=hr;obtain⟨ev,hev,rfl⟩:=Ji q x z hz;have hck:=Q2 (show ck x<T by omega) ev
  obtain⟨h1,h2⟩:=ih (Qci hI q ev hev) (by omega) hzy
  exact⟨h1,by omega⟩
end Cnt
end Qa.Qb.T10H
end
section
namespace Qa.Qb.T10H
open Finset Qa.Qb.T9 Qa.Qb.T9Eq
 Qa.Qb.Freedman
noncomputable def U (q':ℝ) (T j:ℕ):ℝ:=1-(1-q')^(T-j)
section U
variable {q' : ℝ} {T : ℕ}
theorem Qcl {j:ℕ} (hj:j<T):U q' T j=q'+(1-q')*U q' T (j+1):=by
 unfold U;rw[show T-j=(T-(j+1))+1 by omega,pow_succ]
 ring
theorem U_T:U q' T T=0:=by simp[U]
theorem Zf (h0:0<=q') (h1:q'<=1) (j:ℕ):0<=U q' T j:=by
 unfold U;have:=pow_le_one₀ (n:=T-j) (by linarith:0<=1-q') (by linarith)
 linarith
theorem W3 (h0:0<=q') (h1:q'<=1) (j:ℕ):U q' T j<=1:=by
 unfold U;have:=pow_nonneg (n:=T-j) (by linarith:0<=1-q')
 linarith
theorem Qdp (h0:0<=q') (h1:q'<=1) {i j:ℕ} (hij:i<=j):U q' T j<=U q' T i:=by
 unfold U
 have:=pow_le_pow_of_le_one (by linarith:0<=1-q') (by linarith:1-q'<=1)
  (show T-j<=T-i by omega)
 linarith
theorem Qd9 (h0:0<=q') (h1:q'<=1) {j:ℕ} (hj:j<T):
  0<=U q' T j-U q' T (j+1)/\U q' T j-U q' T (j+1)<=q':=by
 rw[Qcl hj]
 have:=Zf (T:=T) h0 h1 (j+1)
 have:=W3 (T:=T) h0 h1 (j+1)
 constructor<;>nlinarith
theorem Qb1 (h0:0<=q') (h1:q'<=1):U q' T 0<=q'*T:=by
 unfold U;have:=one_add_mul_le_pow (a:= -q') (by linarith) T
 rw[Nat.sub_zero,<-sub_eq_add_neg] at*;linarith
theorem Qce (h0:0<=q') (h1:q'<=1):q'*T-(q'*T)^2/2<=U q' T 0:=by
 unfold U;rw[Nat.sub_zero]
 have e1:(1-q')^T<=Real.exp (-q')^T:=
  pow_le_pow_left₀ (by linarith) (by linarith[Real.add_one_le_exp (-q')]) T
 rw[<-Real.exp_nat_mul] at e1
 have e2:=Freedman.exp_le_quad_neg (t:=(T:ℝ)* -q') (by
  have:(0:ℝ)<=T:=Nat.cast_nonneg T;nlinarith)
 have:((T:ℝ)* -q')^2=(q'*T)^2:=by ring
 linarith
end U
section Alg
theorem Qcq (la lb ka kb:Prop) [Decidable la] [Decidable lb] [Decidable ka]
  [Decidable kb] (u u':ℝ) (h0:0<=u') (h1:u'<=u) (h2:u<=1):
  let P':=(if la/\ ¬ka then u' else 1)*(if lb/\ ¬kb then u' else 1)
  let P0:=(if la then u' else 1)*(if lb then u' else 1)
  let P:=(if la then u else 1)*(if lb then u else 1)
  0<=P'-P0/\
  P'-P0<=(if la/\ka then 1 else 0)+(if lb/\kb then 1 else 0)/\
  (P'-P0)^2<=u'^2*((if la/\ka then 1 else 0)+(if lb/\kb then 1 else 0))
   +(if la/\lb/\ka/\kb then 1 else 0)
   +(if la/\lb then 0 else 1)*((if la/\ka then 1 else 0)+(if lb/\kb then 1 else 0))/\
  (¬ka-> ¬kb->P'-P0=0)/\
  |P0-P| <=2*(u-u'):=by
 intro P' P0 P
 have hu1:u'<=1:=h1.trans h2
 by_cases a:la<;>by_cases b:lb<;>by_cases c:ka<;>by_cases d:kb<;>
  simp only[P',P0,P,a,b,c,d,true_and,and_true,not_true,not_false_eq_true,
   and_false,false_and,if_true,if_false,one_mul,mul_one,and_self]<;>
  refine⟨?_, ?_, ?_, ?_, ?_⟩<;>
  first
  | (intros;contradiction)
  | (intros;ring1)
  | (rw[abs_le];constructor<;>nlinarith)
  | nlinarith
  | nlinarith[mul_nonneg h0 h0,mul_le_one₀ hu1 h0 hu1,mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.mpr (mul_le_one₀ hu1 h0 hu1))]
  | norm_num
end Alg
section Dist
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α -> ℝ} {N : ι -> Finset α} {W : ℝ}
noncomputable def Qs (q':ℝ) {T:ℕ} (x:St α T) (g:α):ℝ:=
 if g∈x.1 then U q' T (ck x) else 1
noncomputable def QX (q':ℝ) (S:Finset (α×α)) {T:ℕ} (x:St α T):ℝ:=
 ∑ab∈S,Qs q' x ab.1*Qs q' x ab.2
noncomputable def ZW (q':ℝ) (S:Finset (α×α)) {T:ℕ} (x:St α T):ℝ:=
 -QX q' S x-(S.card:ℝ)*q'^2*(ck x:ℝ)
omit [Fintype α] in
theorem Jh (q':ℝ) {T:ℕ} {x:St α T} (hT:ck x<T) (ev:Ev α) (g:α):
  Qs q' (nx T x ev) g=if(g∈x.1/\ ¬g∈ks ev) then U q' T (ck x+1) else 1:=by
 unfold Qs
 rw[Q2 hT ev]
 by_cases h:g∈x.1/\ ¬g∈ks ev
 ·rw[if_pos h,if_pos (show g∈(nx T x ev).1 from Finset.mem_sdiff.mpr h)]
 ·rw[if_neg h,if_neg (show g∉(nx T x ev).1 from λ h'=>h (Finset.mem_sdiff.mp h'))]
omit [Fintype α] in
theorem Zl (q':ℝ) {T:ℕ} {x:St α T} (hT:ck x<T) (ev:Ev α) {g:α}
  (hg:g∈x.1):Qs q' (nx T x ev) g
   =U q' T (ck x+1)+(1-U q' T (ck x+1))*(if g∈ks ev then 1 else 0):=by
 rw[Jh q' hT]
 by_cases h:g∈ks ev<;>simp[h,hg]
omit [Fintype α] in
theorem Zk (q':ℝ) {T:ℕ} {x:St α T} (hT:ck x<T) (ev:Ev α) {g:α}
  (hg:g∉x.1):Qs q' (nx T x ev) g=1:=by
 rw[Jh q' hT];simp[hg]
theorem ZD {ε:Type} [Fintype ε] (p f g:ε->ℝ) (c d e:ℝ):
  ∑i,p i*(c+d*f i+e*g i)
   =c* ∑i,p i+d* ∑i,p i*f i+e* ∑i,p i*g i:=by
 rw[Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,
   <-Finset.sum_add_distrib]
 exact Finset.sum_congr rfl λ _ _=>by ring
theorem Qaa (hS:Qu 𝒯 w N W) (q:ℝ) (hq:0<=q) (hL:q*Fintype.card α<=1)
  {T:ℕ} (x:St α T) (hT:ck x<T) (q':ℝ) (h0:0<=q') (h1:q'<=1)
  (hhaz: ∀g∈x.1,q'<= ∑ev,QZ 𝒯 w q x ev*(if g∈ks ev then 1 else 0)) (a b:α):
  Qs q' x a*Qs q' x b-q'^2
    <= ∑ev,QZ 𝒯 w q x ev*(Qs q' (nx T x ev) a*Qs q' (nx T x ev) b):=by
 set p:=QZ 𝒯 w q x with hpd
 have hp0: ∀ev,0<=p ev:=QS hS q hq x.1 hL
 have hp1: ∑ev,p ev=1:=Q8 q x.1
 set u':=U q' T (ck x+1) with hu'
 have hu0:0<=u':=Zf h0 h1 _
 have hu1:u'<=1:=W3 h0 h1 _
 have hu:U q' T (ck x)=q'+(1-q')*u':=Qcl hT
 set ia:Ev α->ℝ:=λ ev=>if a∈ks ev then 1 else 0 with hia
 set ib:Ev α->ℝ:=λ ev=>if b∈ks ev then 1 else 0 with hib
 have hia0: ∀ev,0<=ia ev:=λ ev=>by simp only[hia];split_ifs<;>norm_num
 have hib0: ∀ev,0<=ib ev:=λ ev=>by simp only[hib];split_ifs<;>norm_num
 by_cases ha:a∈x.1<;>by_cases hb:b∈x.1
 · have hpa:=hhaz a ha
   have hpb:=hhaz b hb
   have hpt: ∀ev,p ev*(u'^2+u'*(1-u')*ia ev+u'*(1-u')*ib ev)
      <=p ev*(Qs q' (nx T x ev) a*Qs q' (nx T x ev) b):=by
    intro ev
    rw[Zl q' hT ev ha,Zl q' hT ev hb]
    apply mul_le_mul_of_nonneg_left _ (hp0 ev)
    have:=mul_nonneg (hia0 ev) (hib0 ev)
    have:0<=(1-u')^2*(ia ev*ib ev):=mul_nonneg (sq_nonneg _) this
    nlinarith
   refine le_trans ?_ (Finset.sum_le_sum λ ev _=>hpt ev)
   rw[ZD,hp1]
   simp only[Qs,ha,hb,if_true]
   rw[hu]
   have hd:0<=u'*(1-u'):=mul_nonneg hu0 (by linarith)
   have e1:=mul_le_mul_of_nonneg_left hpa hd
   have e2:=mul_le_mul_of_nonneg_left hpb hd
   nlinarith[sq_nonneg (1-u'),mul_nonneg (sq_nonneg q') (sq_nonneg (1-u')),
    show (1-u')^2<=1 by nlinarith]
 · have hpa:=hhaz a ha
   have hpt: ∀ev,p ev*(Qs q' (nx T x ev) a*Qs q' (nx T x ev) b)
     =p ev*(u'+(1-u')*ia ev+0*ia ev):=by
    intro ev
    rw[Zl q' hT ev ha,Zk q' hT ev hb];ring
   rw[Finset.sum_congr rfl λ ev _=>hpt ev,ZD,hp1]
   simp only[Qs,ha,hb,if_true,if_false,mul_one]
   rw[hu]
   have:=mul_le_mul_of_nonneg_left hpa (by linarith:0<=1-u')
   nlinarith[sq_nonneg q']
 · have hpb:=hhaz b hb
   have hpt: ∀ev,p ev*(Qs q' (nx T x ev) a*Qs q' (nx T x ev) b)
     =p ev*(u'+(1-u')*ib ev+0*ib ev):=by
    intro ev
    rw[Zk q' hT ev ha,Zl q' hT ev hb];ring
   rw[Finset.sum_congr rfl λ ev _=>hpt ev,ZD,hp1]
   simp only[Qs,ha,hb,if_true,if_false,one_mul]
   rw[hu]
   have:=mul_le_mul_of_nonneg_left hpb (by linarith:0<=1-u')
   nlinarith[sq_nonneg q']
 · have hpt: ∀ev,p ev*(Qs q' (nx T x ev) a*Qs q' (nx T x ev) b)
     =p ev*(1+0*ia ev+0*ia ev):=by
    intro ev
    rw[Zk q' hT ev ha,Zk q' hT ev hb];ring
   rw[Finset.sum_congr rfl λ ev _=>hpt ev,ZD,hp1]
   simp only[Qs,ha,hb,if_false]
   nlinarith[sq_nonneg q']
noncomputable def rW (q':ℝ) {T:ℕ} (x:St α T) (ev:Ev α) (ab:α×α):ℝ:=
 Qs q' (nx T x ev) ab.1*Qs q' (nx T x ev) ab.2
  -(if ab.1∈x.1 then U q' T (ck x+1) else 1)*(if ab.2∈x.1 then U q' T (ck x+1) else 1)
noncomputable def aW (q':ℝ) {T:ℕ} (x:St α T) (ab:α×α):ℝ:=
 (if ab.1∈x.1 then U q' T (ck x+1) else 1)*(if ab.2∈x.1 then U q' T (ck x+1) else 1)
  -Qs q' x ab.1*Qs q' x ab.2
theorem Qas {ε:Type} [Fintype ε] (p f g k:ε->ℝ) (d e:ℝ):
  ∑i,p i*(d*f i+e*g i+k i)
   =d* ∑i,p i*f i+e* ∑i,p i*g i+ ∑i,p i*k i:=by
 rw[Finset.mul_sum,Finset.mul_sum,<-Finset.sum_add_distrib,<-Finset.sum_add_distrib]
 exact Finset.sum_congr rfl λ _ _=>by ring
theorem Js (hS:Qu 𝒯 w N W) (q:ℝ) (hq:0<=q) (hL:q*Fintype.card α<=1)
  (L:Finset α) (a:α):
  0<= ∑ev,pP 𝒯 w q L ev*(if a∈L/\a∈ks ev then 1 else 0)/\
  ∑ev,pP 𝒯 w q L ev*(if a∈L/\a∈ks ev then 1 else 0)<=if a∈L then q else 0:=by
 have hp0:=QS hS q hq L hL
 refine⟨Finset.sum_nonneg λ ev _=>mul_nonneg (hp0 ev) (by split_ifs<;>norm_num), ?_⟩
 by_cases ha:a∈L
 ·simp only[ha,true_and,if_true];exact WB hS q hq L ha
 ·simp[ha]
theorem JJ (hS:Qu 𝒯 w N W) (q:ℝ) (hq:0<=q) (hL:q*Fintype.card α<=1)
  {T:ℕ} (x:St α T) (hT:ck x<T) (q':ℝ) (h0:0<=q') (h1:q'<=1)
  (ab:α×α) (hab:ab.1≠ab.2):
  (∀ev,0<=rW q' x ev ab)/\
  (∀ev,¬ab.1∈ks ev-> ¬ab.2∈ks ev->rW q' x ev ab=0)/\
  ∑ev,QZ 𝒯 w q x ev*rW q' x ev ab<=2*q/\
  ∑ev,QZ 𝒯 w q x ev*rW q' x ev ab^2
    <=2*q*U q' T (ck x+1)^2+q*W
    +q*(if ab.1∈x.1/\ab.2∈x.1 then 0 else 1)/\
  |aW q' x ab| <=2*q':=by
 set u:=U q' T (ck x) with hu
 set u':=U q' T (ck x+1) with hu'
 have hu0:0<=u':=Zf h0 h1 _
 have hgap:=Qd9 (T:=T) h0 h1 hT
 have hu1:u<=1:=W3 h0 h1 _
 have hpt:=λ ev=>Qcq (ab.1∈x.1) (ab.2∈x.1) (ab.1∈ks ev) (ab.2∈ks ev) u u'
  hu0 (by linarith[hgap.1]) hu1
 have hr: ∀ev,rW q' x ev ab=(if ab.1∈x.1/\ ¬ab.1∈ks ev then u' else 1)
   *(if ab.2∈x.1/\ ¬ab.2∈ks ev then u' else 1)
   -(if ab.1∈x.1 then u' else 1)*(if ab.2∈x.1 then u' else 1):=by
  intro ev;unfold rW;rw[Jh q' hT,Jh q' hT]
 have hp0:=QS hS q hq x.1 hL
 have hp1:=Q8 (𝒯:=𝒯) (w:=w) q x.1
 obtain⟨Ea0,Ea⟩:=Js hS q hq hL x.1 ab.1
 obtain⟨Eb0,Eb⟩:=Js hS q hq hL x.1 ab.2
 have hW0:=hS.W0
 have Eab: ∑ev,pP 𝒯 w q x.1 ev
   *(if ab.1∈x.1/\ab.2∈x.1/\ab.1∈ks ev/\ab.2∈ks ev then 1 else 0)<=q*W:=by
  refine le_trans (Finset.sum_le_sum λ ev _=> ?_) (Qbs hS q hq x.1 hab)
  apply mul_le_mul_of_nonneg_left _ (hp0 ev)
  by_cases h:ab.1∈x.1/\ab.2∈x.1/\ab.1∈ks ev/\ab.2∈ks ev
  ·rw[if_pos h,if_pos ⟨h.2.2.1,h.2.2.2⟩]
  ·rw[if_neg h];split_ifs<;>norm_num
 have hqa:(if ab.1∈x.1 then q else 0)<=q:=by split_ifs<;>linarith
 have hqb:(if ab.2∈x.1 then q else 0)<=q:=by split_ifs<;>linarith
 refine⟨λ ev=>by rw[hr];exact(hpt ev).1,λ ev h1 h2=>by rw[hr];exact(hpt ev).2.2.2.1 h1 h2,
  ?_, ?_, ?_⟩
 · unfold QZ
   have: ∀ev,pP 𝒯 w q x.1 ev*rW q' x ev ab<=pP 𝒯 w q x.1 ev*
     (1*(if ab.1∈x.1/\ab.1∈ks ev then 1 else 0)
      +1*(if ab.2∈x.1/\ab.2∈ks ev then 1 else 0)+0):=by
    intro ev
    apply mul_le_mul_of_nonneg_left _ (hp0 ev)
    rw[hr];have:=(hpt ev).2.1;linarith
   refine(Finset.sum_le_sum λ ev _=>this ev).trans ?_
   rw[Qas]
   simp only[mul_zero,Finset.sum_const_zero,add_zero,one_mul]
   linarith
 · unfold QZ
   set tt:ℝ:=if ab.1∈x.1/\ab.2∈x.1 then 0 else 1 with htt
   have: ∀ev,pP 𝒯 w q x.1 ev*rW q' x ev ab^2<=pP 𝒯 w q x.1 ev*
     ((u'^2+tt)*(if ab.1∈x.1/\ab.1∈ks ev then 1 else 0)
      +(u'^2+tt)*(if ab.2∈x.1/\ab.2∈ks ev then 1 else 0)
      +(if ab.1∈x.1/\ab.2∈x.1/\ab.1∈ks ev/\ab.2∈ks ev then 1 else 0)):=by
    intro ev
    apply mul_le_mul_of_nonneg_left _ (hp0 ev)
    rw[hr];have:=(hpt ev).2.2.1;rw[htt];linarith
   refine(Finset.sum_le_sum λ ev _=>this ev).trans ?_
   rw[Qas]
   by_cases hl:ab.1∈x.1/\ab.2∈x.1
   · have htt0:tt=0:=by rw[htt,if_pos hl]
     rw[htt0]
     have:u'^2*(∑ev,pP 𝒯 w q x.1 ev*(if ab.1∈x.1/\ab.1∈ks ev then 1 else 0))
        <=u'^2*q:=mul_le_mul_of_nonneg_left (Ea.trans hqa) (sq_nonneg _)
     have:u'^2*(∑ev,pP 𝒯 w q x.1 ev*(if ab.2∈x.1/\ab.2∈ks ev then 1 else 0))
        <=u'^2*q:=mul_le_mul_of_nonneg_left (Eb.trans hqb) (sq_nonneg _)
     nlinarith
   · have htt1:tt=1:=by rw[htt,if_neg hl]
     rw[htt1]
     have hz: ∑ev,pP 𝒯 w q x.1 ev
       *(if ab.1∈x.1/\ab.2∈x.1/\ab.1∈ks ev/\ab.2∈ks ev then 1 else 0)=0:=by
      refine Finset.sum_eq_zero λ ev _=> ?_
      rw[if_neg (λ h=>hl ⟨h.1,h.2.1⟩)];ring
     rw[hz]
     have hsum:(∑ev,pP 𝒯 w q x.1 ev*(if ab.1∈x.1/\ab.1∈ks ev then 1 else 0))
       +(∑ev,pP 𝒯 w q x.1 ev*(if ab.2∈x.1/\ab.2∈ks ev then 1 else 0))<=q:=by
      by_cases ha:ab.1∈x.1
      · have hb:ab.2∉x.1:=λ hb=>hl ⟨ha,hb⟩
        rw[if_neg hb] at Eb;rw[if_pos ha] at Ea;linarith
      ·rw[if_neg ha] at Ea;linarith
     have h2:0<=u'^2+1:=by positivity
     have:=mul_le_mul_of_nonneg_left hsum h2
     have hu'1:u'<=1:=by linarith[hgap.1]
     nlinarith[mul_nonneg hq (sq_nonneg u')]
 · unfold aW
   have:=(hpt none).2.2.2.2
   have e:(if ab.1∈x.1 then u else 1)*(if ab.2∈x.1 then u else 1)
     =Qs q' x ab.1*Qs q' x ab.2:=by simp only[Qs,hu]
   rw[<-e]
   linarith[hgap.2]
omit [Fintype α] in
theorem Qc8 (q':ℝ) (S:Finset (α×α)) {T:ℕ} {x:St α T} (hT:ck x<T)
  (ev:Ev α):
  ZW q' S (nx T x ev)-ZW q' S x
   = -((∑ab∈S,aW q' x ab)+(S.card:ℝ)*q'^2)- ∑ab∈S,rW q' x ev ab:=by
 have e: ∀ab:α×α,Qs q' (nx T x ev) ab.1*Qs q' (nx T x ev) ab.2
   -Qs q' x ab.1*Qs q' x ab.2=aW q' x ab+rW q' x ev ab:=by
  intro ab;unfold aW rW;ring
 have e2:QX q' S (nx T x ev)-QX q' S x
   = ∑ab∈S,aW q' x ab+ ∑ab∈S,rW q' x ev ab:=by
  unfold QX
  rw[<-Finset.sum_sub_distrib,<-Finset.sum_add_distrib]
  exact Finset.sum_congr rfl λ ab _=>e ab
 unfold ZW
 rw[Q2 hT ev]
 push_cast
 linarith
theorem R_sq (hS:Qu 𝒯 w N W) (q:ℝ) (hq:0<=q) (hL:q*Fintype.card α<=1)
  {T:ℕ} (x:St α T) (hT:ck x<T) (q':ℝ) (h0:0<=q') (h1:q'<=1)
  (S:Finset (α×α)) (hne: ∀ab∈S,ab.1≠ab.2) {h:ℕ} (hH:Q9 𝒯 S h)
  (ev:Ev α) (hev:pP 𝒯 w q x.1 ev≠0):
  (∑ab∈S,rW q' x ev ab)^2<=h* ∑ab∈S,rW q' x ev ab^2:=by
 have hm:=λ ab (hab:ab∈S)=>JJ hS q hq hL x hT q' h0 h1 ab (hne ab hab)
 have hsq0:0<= ∑ab∈S,rW q' x ev ab^2:=Finset.sum_nonneg λ _ _=>sq_nonneg _
 rcases JD q x.1 ev hev with rfl | ⟨f,hf,-,rfl⟩
 · have: ∑ab∈S,rW q' x none ab=0:=
    Finset.sum_eq_zero λ ab hab=>(hm ab hab).2.1 none (by simp[ks]) (by simp[ks])
   rw[this];simp only[ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
   positivity
 · set F:=S.filter (λ ab=>ab.1∈f\/ab.2∈f) with hF
   have e1: ∑ab∈F,rW q' x (some (Sum.inl f)) ab= ∑ab∈S,rW q' x (some (Sum.inl f)) ab:=by
    rw[hF];refine Finset.sum_filter_of_ne λ ab hab hne0=> ?_;by_contra hc;push Not at hc;exact hne0 ((hm ab hab).2.1 _ hc.1 hc.2)
   rw[<-e1]
   refine(sq_sum_le_card_mul_sum_sq).trans ?_
   have hc:((F.card:ℕ):ℝ)<=h:=by exact_mod_cast hH f hf
   have hsub: ∑ab∈F,rW q' x (some (Sum.inl f)) ab^2
      <= ∑ab∈S,rW q' x (some (Sum.inl f)) ab^2:=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
     (λ _ _ _=>sq_nonneg _)
   have h0':0<= ∑ab∈F,rW q' x (some (Sum.inl f)) ab^2:=
    Finset.sum_nonneg λ _ _=>sq_nonneg _
   calc (F.card:ℝ)* ∑ab∈F,rW q' x (some (Sum.inl f)) ab^2
      <=h* ∑ab∈F,rW q' x (some (Sum.inl f)) ab^2:=
         mul_le_mul_of_nonneg_right hc h0'
    _<=h* ∑ab∈S,rW q' x (some (Sum.inl f)) ab^2:=
         mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg _)
omit [Fintype α] in
theorem Qbo (S:Finset (α×α)) (L:Finset α):
  QA S L= ∑ab∈S,(if ab.1∈L/\ab.2∈L then 0 else 1):=by
 unfold QA
 refine Finset.sum_congr rfl λ ab _=> ?_
 by_cases h1:ab.1∈L<;>by_cases h2:ab.2∈L<;>simp[h1,h2]
theorem Z9 (hS:Qu 𝒯 w N W) (q:ℝ) (hq:0<=q) (hL:q*Fintype.card α<=1)
  (hq1:q<=1) {T:ℕ} (x:St α T) (hT:ck x<T) (q':ℝ) (h0:0<=q') (hqq:q'<=q)
  (S:Finset (α×α)) (hne: ∀ab∈S,ab.1≠ab.2) {h:ℕ} (hH:Q9 𝒯 S h)
  (hhaz: ∀g∈x.1,q'<= ∑ev,QZ 𝒯 w q x ev*(if g∈ks ev then 1 else 0)):
  ∑ev,QZ 𝒯 w q x ev*(ZW q' S (nx T x ev)-ZW q' S x)<=0/\
  (∀Δ2:ℝ,QA S x.1<=Δ2->
   ∑ev,QZ 𝒯 w q x ev*(ZW q' S (nx T x ev)-ZW q' S x)^2
     <=21*(S.card:ℝ)^2*q^2
     +h*q*(2*S.card*U q' T (ck x+1)^2+S.card*W+Δ2))/\
  ∀ev,ZW q' S (nx T x ev)-ZW q' S x<=2*S.card*q':=by
 have h1:q'<=1:=hqq.trans hq1
 have hm:=λ ab (hab:ab∈S)=>JJ hS q hq hL x hT q' h0 h1 ab (hne ab hab)
 set p:=QZ 𝒯 w q x with hpd
 have hp0: ∀ev,0<=p ev:=QS hS q hq x.1 hL
 have hp1: ∑ev,p ev=1:=Q8 q x.1
 set s:ℝ:=(S.card:ℝ) with hs
 have hs0:0<=s:=Nat.cast_nonneg _
 set A:= ∑ab∈S,aW q' x ab with hA
 have hAabs: |A| <=2*s*q':=by
  refine(Finset.abs_sum_le_sum_abs _ _).trans ?_;refine(Finset.sum_le_sum λ ab hab=>(hm ab hab).2.2.2.2).trans (le_of_eq ?_);rw[Finset.sum_const,nsmul_eq_mul,hs];ring
 have hstep:=λ ev=>Qc8 q' S hT ev
 refine⟨?_,λ Δ2 hΔ2=> ?_,λ ev=> ?_⟩
 ·
  have hdr: ∀ab∈S,Qs q' x ab.1*Qs q' x ab.2-q'^2
     <= ∑ev,p ev*(Qs q' (nx T x ev) ab.1*Qs q' (nx T x ev) ab.2):=
   λ ab _=>Qaa hS q hq hL x hT q' h0 h1 hhaz ab.1 ab.2
  have e: ∀ev,ZW q' S (nx T x ev)-ZW q' S x
    = -QX q' S (nx T x ev)+(QX q' S x-s*q'^2):=by
   intro ev;unfold ZW;rw[Q2 hT ev];push_cast;ring
  simp_rw [e]
  have e2: ∑ev,p ev*(-QX q' S (nx T x ev)+(QX q' S x-s*q'^2))
    = -(∑ab∈S,∑ev,p ev*(Qs q' (nx T x ev) ab.1*Qs q' (nx T x ev) ab.2))
     +(QX q' S x-s*q'^2)* ∑ev,p ev:=by
   unfold QX
   rw[Finset.sum_comm (s:=S),Finset.mul_sum (s:=Finset.univ),<-Finset.sum_neg_distrib,
     <-Finset.sum_add_distrib]
   refine Finset.sum_congr rfl λ ev _=> ?_
   rw[mul_add,mul_neg,Finset.mul_sum];ring
  rw[e2,hp1];have:=Finset.sum_le_sum hdr;rw[Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at this;unfold QX;rw[hs];linarith
 ·
  set R:Ev α->ℝ:=λ ev=> ∑ab∈S,rW q' x ev ab with hR;set C:=A+s*q'^2 with hC
  have hz: ∀ev,(ZW q' S (nx T x ev)-ZW q' S x)^2=C^2+2*C*R ev+1*R ev^2:=by
   intro ev;rw[hstep ev];ring
  simp_rw [hz];rw[ZD,hp1]
  have hER: ∑ev,p ev*R ev<=2*q*s:=by
   simp only[hR,Finset.mul_sum];rw[Finset.sum_comm];refine(Finset.sum_le_sum λ ab hab=>(hm ab hab).2.2.1).trans (le_of_eq ?_);rw[Finset.sum_const,nsmul_eq_mul,hs];ring
  have hER0:0<= ∑ev,p ev*R ev:=Finset.sum_nonneg λ ev _=>
   mul_nonneg (hp0 ev) (Finset.sum_nonneg λ ab hab=>(hm ab hab).1 ev)
  have hER2: ∑ev,p ev*R ev^2
     <=h*q*(2*s*U q' T (ck x+1)^2+s*W+Δ2):=by
   have hpt: ∀ev,p ev*R ev^2<=h*(∑ab∈S,p ev*rW q' x ev ab^2):=by
    intro ev;rw[<-Finset.mul_sum];by_cases hpe:p ev=0
    ·rw[hpe];simp
    · have:=R_sq hS q hq hL x hT q' h0 h1 S hne hH ev hpe
      have:=mul_le_mul_of_nonneg_left this (hp0 ev)
      simp only[hR];nlinarith
   refine(Finset.sum_le_sum λ ev _=>hpt ev).trans ?_
   rw[<-Finset.mul_sum,Finset.sum_comm]
   have hsum: ∑ab∈S,∑ev,p ev*rW q' x ev ab^2
      <= ∑ab∈S,(2*q*U q' T (ck x+1)^2+q*W
      +q*(if ab.1∈x.1/\ab.2∈x.1 then 0 else 1)):=
    Finset.sum_le_sum λ ab hab=>(hm ab hab).2.2.2.1
   have hcl: ∑ab∈S,(2*q*U q' T (ck x+1)^2+q*W
      +q*(if ab.1∈x.1/\ab.2∈x.1 then 0 else 1))
     =s*(2*q*U q' T (ck x+1)^2+q*W)+q*QA S x.1:=by
    rw[Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Qbo,Finset.mul_sum]
   rw[hcl] at hsum
   have hq0:0<=q*QA S x.1:=mul_nonneg hq (QaJ S x.1)
   have:q*QA S x.1<=q*Δ2:=mul_le_mul_of_nonneg_left hΔ2 hq
   have hh0:(0:ℝ)<=h:=Nat.cast_nonneg _
   have:=mul_le_mul_of_nonneg_left hsum hh0
   nlinarith
  have hCabs: |C| <=3*s*q:=by
   refine(abs_add_le _ _).trans ?_;have hq'2:q'^2<=q:=by nlinarith
   rw[abs_of_nonneg (by positivity:0<=s*q'^2)]
   nlinarith
  have h2C:2*C* ∑ev,p ev*R ev<=2*(3*s*q)*(2*q*s):=by
   have:=neg_abs_le C
   have:C* ∑ev,p ev*R ev<= |C| * ∑ev,p ev*R ev:=
    mul_le_mul_of_nonneg_right (le_abs_self C) hER0
   have: |C| * ∑ev,p ev*R ev<=(3*s*q)*(2*q*s):=
    mul_le_mul hCabs hER hER0 (by positivity)
   linarith
  have hC2:C^2<=(3*s*q)^2:=by
   rw[<-sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hCabs 2
  nlinarith
 ·
  rw[hstep ev];have:0<= ∑ab∈S,rW q' x ev ab:=Finset.sum_nonneg λ ab hab=>(hm ab hab).1 ev;have:=neg_abs_le A;have:0<=s*q'^2:=by positivity
  linarith
end Dist
section QeN
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι]
variable {𝒯 : Finset (Finset α)} {w : Finset α -> ℝ} {N : ι -> Finset α} {W : ℝ}
theorem QdB (q':ℝ) (S:Finset (α×α)) {T:ℕ} (x:St α T) (hx:ck x=T):
  QX q' S x=((S.filter (λ ab=>ab.1∉x.1/\ab.2∉x.1)).card:ℝ):=by
 unfold QX Qs
 rw[hx,U_T,Finset.natCast_card_filter]
 refine Finset.sum_congr rfl λ ab _=> ?_
 by_cases h1:ab.1∈x.1<;>by_cases h2:ab.2∈x.1<;>simp[h1,h2]
theorem Qc1 (q':ℝ) (S:Finset (α×α)) (T:ℕ):
  QX q' S (x0 α T)=(S.card:ℝ)*U q' T 0^2:=by
 unfold QX Qs
 have:ck (x0 α T)=0:=rfl
 simp only[this,show (x0 α T).1=Finset.univ from rfl,Finset.mem_univ,if_true]
 rw[Finset.sum_const,nsmul_eq_mul];ring
noncomputable def vW (q q' W:ℝ) (T hw:ℕ) (sD Δ2:ℝ):ℝ:=
 21*sD^2*q^2+hw*q*(2*sD*U q' T 0^2+sD*W+Δ2)
noncomputable def XW (q q' W:ℝ) (T hw:ℕ) (sD Δ2 θw lw:ℝ):ℝ:=
 θw*lw-bk (θw*(2*sD*q))*θw^2*(T*vW q q' W T hw sD Δ2)
def Jp {ρ κ:Type} (I:ρ->Finset (α×α)) (Δc:ρ->ℝ) (q':ℝ)
  (S:κ->Finset (α×α)) (lw:ℝ) {T:ℕ} (x:St α T):Prop:=
 Qbv I Δc x/\(ck x=T-> ∀k,((S k).card:ℝ)*U q' T 0^2
  -(S k).card*q'^2*T-lw<=QX q' (S k) x)
set_option maxHeartbeats 2000000 in
theorem Qcp (hS:Qu 𝒯 w N W) (q:ℝ) (hq:0<=q) (hq1:q<=1)
  (hL:q*Fintype.card α<=1) (T:ℕ)
  {ρ:Type} [Fintype ρ] (I:ρ->Finset (α×α)) (h:ρ->ℕ) (c Δc θ:ρ->ℝ)
  (hH: ∀r,Q9 𝒯 (I r) (h r)) (hc: ∀r,q* ∑ab∈I r,wt ab<=c r)
  (Qo: ∀r,0<=θ r) (hθ1: ∀r,θ r*h r<=1)
  (Δ:ℝ) (dv:ι->ρ) (hdv: ∀v,I (dv v)=diag (N v)) (hΔdv: ∀v,Δc (dv v)<=Δ)
  (q':ℝ) (hq'0:0<=q') (hq'q:q'<=q) (hq'Δ:q'<=q*(1-2*Δ*W))
  {κ:Type} [Fintype κ] (S:κ->Finset (α×α)) (hne: ∀k,∀ab∈S k,ab.1≠ab.2)
  (hw:ℕ) (hHw: ∀k,Q9 𝒯 (S k) hw) (sD:ℝ) (hsD0':0<=sD) (hsD: ∀k,((S k).card:ℝ)<=sD)
  (Δ2:ℝ) (wk:κ->ρ) (hwk: ∀k,I (wk k)=S k) (hΔwk: ∀k,Δc (wk k)<=Δ2)
  (hΔ2:0<=Δ2) (θw lw:ℝ) (hθw:0<=θw) (hθw1:θw*(2*sD*q)<=1):
  Pr (KE 𝒯 w q T) T (x0 α T) (λ y=> ¬Jp I Δc q' S lw y)<=
   ((T:ℝ)+1)* ∑r,Real.exp (-Xc T (h r) (c r) (Δc r) (θ r))
    +(Fintype.card κ:ℝ)*Real.exp (-XW q q' W T hw sD Δ2 θw lw):=by
 classical
 have hK:=WS hS q hq T hL
 have hc0: ∀r,0<=c r:=λ r=>
  le_trans (mul_nonneg hq (Finset.sum_nonneg λ ab _=>WA ab)) (hc r)
 have hjT: ∀j:Fin (T+1),j.val<=T:=λ j=>Nat.lt_succ_iff.mp j.isLt
 have hq'1:q'<=1:=hq'q.trans hq1
 have hsD0: ∀_k:κ,0<=sD:=λ _=>hsD0'
 have hW0:=hS.W0
 have hU0:=Zf (T:=T) hq'0 hq'1 0
 have hvW: ∀k (x:St α T),ck x<T->QA (S k) x.1<=Δ2->
   21*((S k).card:ℝ)^2*q^2
    +hw*q*(2*(S k).card*U q' T (ck x+1)^2+(S k).card*W+Δ2)
    <=vW q q' W T hw sD Δ2:=by
  intro k x _ _
  unfold vW
  have hs:=hsD k
  have hs0:(0:ℝ)<=(S k).card:=Nat.cast_nonneg _
  have hu:U q' T (ck x+1)^2<=U q' T 0^2:=
   pow_le_pow_left₀ (Zf hq'0 hq'1 _) (Qdp hq'0 hq'1 (Nat.zero_le _)) 2
  have h1:((S k).card:ℝ)^2<=sD^2:=pow_le_pow_left₀ hs0 hs 2
  have h2:2*((S k).card:ℝ)*U q' T (ck x+1)^2+(S k).card*W
     <=2*sD*U q' T 0^2+sD*W:=by
   have:=mul_le_mul hs hu (sq_nonneg _) (hsD0 k)
   nlinarith[mul_le_mul_of_nonneg_right hs hW0]
  have hhq:(0:ℝ)<=hw*q:=mul_nonneg (Nat.cast_nonneg _) hq
  nlinarith[mul_le_mul_of_nonneg_left h2 hhq,mul_le_mul_of_nonneg_right h1 (sq_nonneg q)]
 have hvW0:0<=vW q q' W T hw sD Δ2:=by
  unfold vW;positivity
 set ZJ:(ρ×Fin (T+1))⊕κ->St α T->ℝ:=λ k=>match k with
  | Sum.inl rj=>Zc (I rj.1) (c rj.1)
  | Sum.inr k=>ZW q' (S k) with hZJ
 set θJ:(ρ×Fin (T+1))⊕κ->ℝ:=λ k=>match k with
  | Sum.inl rj=>θ rj.1
  | Sum.inr _=>θw with hθJ
 set cJ:(ρ×Fin (T+1))⊕κ->ℝ:=λ k=>match k with
  | Sum.inl rj=>Δc rj.1-c rj.1*rj.2.val
  | Sum.inr k=> -(((S k).card:ℝ)*U q' T 0^2)+lw with hcJ
 set bJ:(ρ×Fin (T+1))⊕κ->ℝ:=λ k=>match k with
  | Sum.inl rj=>θ rj.1*h rj.1
  | Sum.inr _=>θw*(2*sD*q) with hbJ
 set vJ:(ρ×Fin (T+1))⊕κ->ℕ->ℝ:=λ k _=>match k with
  | Sum.inl rj=>(h rj.1:ℝ)*c rj.1+c rj.1^2
  | Sum.inr _=>vW q q' W T hw sD Δ2 with hvJ
 set HJ:(ρ×Fin (T+1))⊕κ->ℕ:=λ k=>match k with
  | Sum.inl rj=>rj.2.val
  | Sum.inr _=>T with hHJ
 have hgood: ∀x:St α T,Jp I Δc q' S lw x->ck x<T->
   (∀g∈x.1,q'<= ∑ev,QZ 𝒯 w q x ev*(if g∈ks ev then 1 else 0))/\
   (∀k,QA (S k) x.1<=Δ2):=by
  intro x hx _
  have hD:QdV N Δ x:=by
   intro v;have:=hx.1 (dv v);rw[hdv v,ZM] at this;exact this.trans (hΔdv v)
  refine⟨λ g hg=>hq'Δ.trans (Jn hS q hq Δ hD hg),λ k=> ?_⟩
  have:=hx.1 (wk k)
  rw[hwk k] at this
  exact this.trans (hΔwk k)
 refine le_trans (ZA hK (λ _=>True) (Jp I Δc q' S lw) ck T
  (Finset.univ:Finset ((ρ×Fin (T+1))⊕κ)) HJ ZJ θJ cJ bJ vJ
  (λ _ _ _ _=>trivial) ?hsize ?Qo ?hv ?QM ?QO ?hmean ?hvar ?hb ?hbad
  (λ y=> ¬Jp I Δc q' S lw y) T le_rfl (λ y _ h=>Or.inl h) T (x0 α T) trivial
  (by show 0+T=T;simp)) ?_
 case hsize=>
  intro x y _ _ hT hpos;obtain⟨ev,-,rfl⟩:=Ji q x y hpos;exact Q2 hT ev
 case Qo=>
  rintro(k | k) _
  ·exact Qo k.1
  ·exact hθw
 case hv=>
  rintro(k | k) _ _
  · show 0<=(h k.1:ℝ)*c k.1+c k.1^2
    have:=hc0 k.1;positivity
  ·exact hvW0
 case QM=>
  rintro(k | k) _
  ·exact mul_nonneg (Qo k.1) (Nat.cast_nonneg _)
  · show 0<=θw*(2*sD*q)
    positivity
 case QO=>
  rintro(k | k) _
  ·exact hθ1 k.1
  ·exact hθw1
 case hmean=>
  rintro(k | k) _ x _ hG hT _
  · rw[Ju]
    exact(W5 hS q hq hL (hH k.1) (hc k.1) x hT).1
  · rw[Ju]
    obtain⟨hhaz,-⟩:=hgood x hG hT
    exact(Z9 hS q hq hL hq1 x hT q' hq'0 hq'q (S k) (hne k) (hHw k) hhaz).1
 case hvar=>
  rintro(k | k) _ x _ hG hT _
  · rw[Ju]
    exact(W5 hS q hq hL (hH k.1) (hc k.1) x hT).2.1
  · rw[Ju]
    obtain⟨hhaz,h2⟩:=hgood x hG hT
    exact((Z9 hS q hq hL hq1 x hT q' hq'0 hq'q (S k) (hne k) (hHw k) hhaz).2.1
     Δ2 (h2 k)).trans (hvW k x hT (h2 k))
 case hb=>
  rintro(k | k) _ x y _ hG hT _ hpos
  · obtain⟨ev,hev,rfl⟩:=Ji q x y hpos
    have:=(W5 hS q hq hL (hH k.1) (hc k.1) x hT).2.2 ev hev
    exact mul_le_mul_of_nonneg_left this (Qo k.1)
  · obtain⟨ev,-,rfl⟩:=Ji q x y hpos
    obtain⟨hhaz,-⟩:=hgood x hG hT
    have h3:=(Z9 hS q hq hL hq1 x hT q' hq'0 hq'q (S k) (hne k) (hHw k) hhaz).2.2 ev
    show θw*(ZW q' (S k) (nx T x ev)-ZW q' (S k) x)<=θw*(2*sD*q)
    refine mul_le_mul_of_nonneg_left (h3.trans ?_) hθw
    have:=hsD k
    have:(0:ℝ)<=(S k).card:=Nat.cast_nonneg _
    have:=mul_le_mul (hsD k) hq'q hq'0 hsD0'
    nlinarith
 case hbad=>
  intro y _ hy hyT;unfold Jp at hy;rw[not_and_or] at hy;rcases hy with hy | hy
  · unfold Qbv at hy
    push Not at hy
    obtain⟨r,hr⟩:=hy
    refine⟨Sum.inl (r,⟨ck y,by unfold ck;exact y.2.2.2.isLt⟩),Finset.mem_univ _,rfl, ?_⟩
    show Δc r-c r*(ck y:ℝ)<=QA (I r) y.1-c r*(ck y:ℝ)
    linarith
  · rw[Classical.not_imp] at hy
    obtain⟨hyT',hk⟩:=hy
    push Not at hk
    obtain⟨k,hk⟩:=hk
    refine⟨Sum.inr k,Finset.mem_univ _,hyT'.symm, ?_⟩
    show-(((S k).card:ℝ)*U q' T 0^2)+lw<=ZW q' (S k) y
    unfold ZW
    rw[hyT']
    linarith
 have hZ0: ∀k,ZW q' (S k) (x0 α T)= -(((S k).card:ℝ)*U q' T 0^2):=by
  intro k;unfold ZW;rw[Qc1];simp[ck,x0]
 have hZc0: ∀r,Zc (I r) (c r) (x0 α T)=0:=by
  intro r;unfold Zc;rw[show (x0 α T).1=Finset.univ from rfl,QbK];simp[ck,x0]
 rw[Fintype.sum_sum_type]
 refine add_le_add ?_ ?_
 · calc ∑k:ρ×Fin (T+1),Real.exp (-θJ (Sum.inl k)*(cJ (Sum.inl k)-ZJ (Sum.inl k) (x0 α T))
         +bk (bJ (Sum.inl k))*θJ (Sum.inl k)^2
          * ∑i∈Finset.Ico (ck (x0 α T)) (HJ (Sum.inl k)),vJ (Sum.inl k) i)
      <= ∑k:ρ×Fin (T+1),Real.exp (-Xc T (h k.1) (c k.1) (Δc k.1) (θ k.1)):=by
         refine Finset.sum_le_sum λ k _=>Real.exp_le_exp.mpr ?_
         show-θ k.1*((Δc k.1-c k.1*k.2.val)-Zc (I k.1) (c k.1) (x0 α T))
          +bk (θ k.1*h k.1)*θ k.1^2
           * ∑i∈Finset.Ico (ck (x0 α T)) k.2.val,((h k.1:ℝ)*c k.1+c k.1^2)<=_
         rw[hZc0 k.1,show ck (x0 α T)=0 from rfl]
         exact Qbu T (h k.1) (c k.1) (Δc k.1) (θ k.1) (hc0 k.1) (Qo k.1) (hθ1 k.1)
          k.2.val (hjT k.2)
    _=((T:ℝ)+1)* ∑r,Real.exp (-Xc T (h r) (c r) (Δc r) (θ r)):=by
         rw[Fintype.sum_prod_type];simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul];rw[<-Finset.mul_sum];push_cast;ring
 · refine le_of_eq ?_
   calc ∑k:κ,Real.exp (-θJ (Sum.inr k)*(cJ (Sum.inr k)-ZJ (Sum.inr k) (x0 α T))
         +bk (bJ (Sum.inr k))*θJ (Sum.inr k)^2
          * ∑i∈Finset.Ico (ck (x0 α T)) (HJ (Sum.inr k)),vJ (Sum.inr k) i)
     = ∑k:κ,Real.exp (-XW q q' W T hw sD Δ2 θw lw):=by
         refine Finset.sum_congr rfl λ k _=>congrArg Real.exp ?_
         show-θw*((-(((S k).card:ℝ)*U q' T 0^2)+lw)-ZW q' (S k) (x0 α T))
          +bk (θw*(2*sD*q))*θw^2
           * ∑i∈Finset.Ico (ck (x0 α T)) T,vW q q' W T hw sD Δ2=_
         rw[hZ0 k,show ck (x0 α T)=0 from rfl,Finset.sum_const,Nat.card_Ico,
          nsmul_eq_mul,Nat.sub_zero]
         unfold XW;ring
    _=(Fintype.card κ:ℝ)*Real.exp (-XW q q' W T hw sD Δ2 θw lw):=by
         rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
theorem QaA (hS:Qu 𝒯 w N W) (q:ℝ) (hq:0<=q) (hq1:q<=1)
  (hL:q*Fintype.card α<=1) (T:ℕ)
  {ρ:Type} [Fintype ρ] (I:ρ->Finset (α×α)) (h:ρ->ℕ) (c Δc θ:ρ->ℝ)
  (hH: ∀r,Q9 𝒯 (I r) (h r)) (hc: ∀r,q* ∑ab∈I r,wt ab<=c r)
  (Qo: ∀r,0<=θ r) (hθ1: ∀r,θ r*h r<=1)
  (Δ:ℝ) (dv:ι->ρ) (hdv: ∀v,I (dv v)=diag (N v)) (hΔdv: ∀v,Δc (dv v)<=Δ)
  (q':ℝ) (hq'0:0<=q') (hq'q:q'<=q) (hq'Δ:q'<=q*(1-2*Δ*W))
  {κ:Type} [Fintype κ] (S:κ->Finset (α×α)) (hne: ∀k,∀ab∈S k,ab.1≠ab.2)
  (hw:ℕ) (hHw: ∀k,Q9 𝒯 (S k) hw) (sD:ℝ) (hsD0':0<=sD)
  (hsD: ∀k,((S k).card:ℝ)<=sD)
  (Δ2:ℝ) (wk:κ->ρ) (hwk: ∀k,I (wk k)=S k) (hΔwk: ∀k,Δc (wk k)<=Δ2)
  (hΔ2:0<=Δ2) (θw lw:ℝ) (hθw:0<=θw) (hθw1:θw*(2*sD*q)<=1)
  (hfail:((T:ℝ)+1)* ∑r,Real.exp (-Xc T (h r) (c r) (Δc r) (θ r))
    +(Fintype.card κ:ℝ)*Real.exp (-XW q q' W T hw sD Δ2 θw lw)<1):
  ∃y:St α T,Wa (KE 𝒯 w q T) T (x0 α T) y/\JA 𝒯 y/\ck y=T/\Qbv I Δc y/\
   ∀k,((S k).card:ℝ)*(U q' T 0^2-q'^2*T)-lw
     <=((S k).filter (λ ab=>ab.1∉y.1/\ab.2∉y.1)).card:=by
 have hK:=WS hS q hq T hL
 obtain⟨y,hr,hy⟩:=Wm hK _ T (x0 α T)
  (lt_of_le_of_lt (Qcp hS q hq hq1 hL T I h c Δc θ hH hc Qo hθ1 Δ dv hdv hΔdv q' hq'0
   hq'q hq'Δ S hne hw hHw sD hsD0' hsD Δ2 wk hwk hΔwk hΔ2 θw lw hθw hθw1) hfail)
 obtain⟨hI,hck⟩:=QcG q T (Qdd T) (by simp[ck,x0]) hr
 have hck':ck y=T:=by rw[hck];simp[ck,x0]
 have hG:=not_not.mp hy
 refine⟨y,hr,hI,hck',hG.1,λ k=> ?_⟩
 have:=hG.2 hck' k
 rw[QdB q' (S k) y hck'] at this
 linarith
end QeN
end Qa.Qb.T10H
end
section
namespace Qa.Qb.T10H
open Finset Qa.Qb.T9 Qa.Qb.T9Eq
 Qa.Qb.Freedman
theorem J2 (T h:ℕ) (c Δc θ lo V:ℝ) (hc:0<=c) (Qo:0<=θ) (hθ1:θ*h<=1)
  (hlo:lo<=Δc-c*T) (hV:(T:ℝ)*(h*c+c^2)<=V):
  θ*lo-θ^2*V<=Xc T h c Δc θ:=by
 unfold Xc
 have hbk:=JM hθ1
 have hbk0:=QQ (mul_nonneg Qo (Nat.cast_nonneg h))
 have hX:0<=(T:ℝ)*(h*c+c^2):=by positivity
 have e1:bk (θ*h)*θ^2*(T*(h*c+c^2))<=θ^2*V:=by
  have:=mul_le_mul hbk hV hX zero_le_one;have h2:=sq_nonneg θ;linarith[mul_le_mul_of_nonneg_left this h2]
 have e2:=mul_le_mul_of_nonneg_left hlo Qo
 linarith
theorem Qbc (T h:ℕ) (q m p cmax:ℝ) (hq:0<=q) (hm:0<=m) (hT:(T:ℝ)*q<=p)
  (hc:m*q<=cmax):(T:ℝ)*(h*(m*q)+(m*q)^2)<=p*m*(h+cmax):=by
 have e:(T:ℝ)*(h*(m*q)+(m*q)^2)=(T*q)*m*(h+m*q):=by ring
 rw[e]
 have h1:0<=(h:ℝ)+m*q:=by positivity
 have h2:(T:ℝ)*q*m<=p*m:=mul_le_mul_of_nonneg_right hT hm
 have h3:0<=p*m:=le_trans (by positivity) h2
 calc(T:ℝ)*q*m*(h+m*q)<=p*m*(h+m*q):=mul_le_mul_of_nonneg_right h2 h1
  _<=p*m*(h+cmax):=mul_le_mul_of_nonneg_left (by linarith) h3
set_option maxHeartbeats 2000000 in
theorem Qeo (p q:ℝ) (T:ℕ) (hp:0<p) (hp1:p<=1/1000) (hq0:0<q)
  (h2q:2*q<=p) (h3q:3*q<=p^2) (hT1:(T:ℝ)*q<=p) (hT2:p<=((T:ℝ)+1)*q):
  p^2*(1-34*p)<=U (q*(1-16*p)) T 0^2-(q*(1-16*p))^2*T:=by
 set q':=q*(1-16*p) with hq'd
 have h16:0<=1-16*p:=by linarith
 have hq'0:0<=q':=mul_nonneg hq0.le h16
 have hq'q:q'<=q:=by linarith[mul_pos hp hq0]
 have hq1:q<=1:=by linarith
 have hT0:(0:ℝ)<=T:=Nat.cast_nonneg T
 set x:=q'*T with hxd
 have hqT:p-q<=q*T:=by linarith
 have hx:x=(1-16*p)*(q*T):=by rw[hxd,hq'd];ring
 have hxle:x<=p:=by
  rw[hx];have:0<=q*T:=mul_nonneg hq0.le hT0;linarith[mul_nonneg hp.le this]
 have hx0:0<=x:=by rw[hx];exact mul_nonneg h16 (mul_nonneg hq0.le hT0)
 have hxge:(1-16*p)*(p-q)<=x:=by rw[hx];exact mul_le_mul_of_nonneg_left hqT h16
 have hU:=Qce (T:=T) hq'0 (hq'q.trans hq1)
 rw[<-hxd] at hU
 have hy0:0<=x-x^2/2:=by linarith[mul_le_mul_of_nonneg_left (hxle.trans hp1) hx0]
 have hU2:(x-x^2/2)^2<=U q' T 0^2:=pow_le_pow_left₀ hy0 hU 2
 have hA:x^2*(1-x)<=(x-x^2/2)^2:=by linarith[sq_nonneg (x^2)]
 have hB0:0<=(1-16*p)*(p-q):=mul_nonneg h16 (by linarith)
 have hB:((1-16*p)*(p-q))^2<=x^2:=pow_le_pow_left₀ hB0 hxge 2
 have hC:(1-32*p)*(p^2-2*p*q)<=((1-16*p)*(p-q))^2:=by
  have e:((1-16*p)*(p-q))^2=(1-16*p)^2*(p-q)^2:=by ring
  rw[e];have h1:1-32*p<=(1-16*p)^2:=by linarith[sq_nonneg p]
  have h2:p^2-2*p*q<=(p-q)^2:=by linarith[sq_nonneg q]
  have h3:0<=p^2-2*p*q:=by linarith[mul_le_mul_of_nonneg_left h2q hp.le]
  exact mul_le_mul h1 h2 h3 (sq_nonneg _)
 have h1x:1-p<=1-x:=by linarith
 have hE:(1-32*p)*(p^2-2*p*q)*(1-p)<=x^2*(1-x):=
  mul_le_mul (hC.trans hB) h1x (by linarith) (sq_nonneg _)
 have hq'2:q'^2*T<=q*p:=by
  have h1:q'^2<=q^2:=pow_le_pow_left₀ hq'0 hq'q 2;have h2:=mul_le_mul_of_nonneg_right h1 hT0;have h3:q^2*T=q*(T*q):=by ring
  have h4:=mul_le_mul_of_nonneg_left hT1 hq0.le;linarith
 have hpq:0<=p^2*q:=by positivity
 have hp3q:p^3*q<=p^2*q:=by
  have:p^3*q=p*(p^2*q):=by ring
  rw[this];linarith[mul_le_mul_of_nonneg_right hp1 hpq]
 have hp4:0<=p^4:=by positivity
 have hF:p^2*(1-33*p)-2*p*q<=(1-32*p)*(p^2-2*p*q)*(1-p):=by
  linarith
 have h3pq:3*p*q<=p^3:=by
  have:=mul_le_mul_of_nonneg_left h3q hp.le;linarith
 linarith
section Qez
variable {α ι ω κ : Type} [Fintype α] [DecidableEq α] [Fintype ι] [Fintype ω] [Fintype κ]
variable {𝒯 : Finset (Finset α)} {w : Finset α -> ℝ} {N : ι -> Finset α}
set_option maxHeartbeats 8000000 in
theorem QcA (D p ε:ℝ) (T:ℕ) (hS:Qu 𝒯 w N (2/D)) (hD:64<=D) (hp:0<p)
  (hp1:p<=1/1000) (hε:0<ε) (hε1:ε<=1)
  (hT1:(T:ℝ)*(1/(16*D^2))<=p) (hT2:p<=((T:ℝ)+1)*(1/(16*D^2)))
  (hα:(Fintype.card α:ℝ)<=8*D^2) (hι:(Fintype.card ι:ℝ)<=4*D)
  (hN: ∀v,((N v).card:ℝ)<=25/8*D)
  (M:ω->Finset α) (hM2: ∀j,∀f∈𝒯,(f∩M j).card<=2)
  (hM: ∀j,((M j).card:ℝ)<=D) (QF:(Fintype.card ω:ℝ)<=16*D^2)
  (S:κ->Finset (α×α)) (hne: ∀k,∀ab∈S k,ab.1≠ab.2)
  (hHw: ∀k,Q9 𝒯 (S k) 2) (hSD: ∀k,((S k).card:ℝ)<=D)
  (QG:(Fintype.card κ:ℝ)<=8*D^2)
  (hpD:10^6*Real.log (32*D^2)<=p*D)
  (hε2:17/2*Real.log (32*D^2)<=ε^2*p^2*D):
  ∃P⊆𝒯,(∀f∈P,∀f'∈P,f≠f'->Disjoint f f')/\
   (∀v,(((N v).filter (λ g=>g∈P.biUnion id)).card:ℝ)<=4*p*D)/\
   (∀j,(((M j).filter (λ g=>g∈P.biUnion id)).card:ℝ)<=201/200*p*D)/\
   (((P.biUnion id).card:ℝ)<=p*Fintype.card α+p*D^2/100)/\
   (∀k,((S k).card:ℝ)*p^2*(1-34*p)-ε*p^2*D
     <=(((S k).filter (λ ab=>ab.1∈P.biUnion id/\ab.2∈P.biUnion id)).card:ℝ)):=by
 classical
 set q:ℝ:=1/(16*D^2) with hqd
 have hD0:0<D:=by linarith
 have hq0:0<q:=by rw[hqd];positivity
 have hqD2:q*D^2=1/16:=by rw[hqd];field_simp
 have hDq:D*q=1/(16*D):=by rw[hqd];field_simp
 have hDq':D*q<=1/1000:=by
  rw[hDq,div_le_div_iff₀ (by positivity) (by norm_num)];linarith
 have hq1:q<=1:=by linarith[mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith:(1:ℝ)<=D):(1:ℝ)<=D^2) hq0.le]
 have hqα:q*Fintype.card α<=1/2:=by linarith[mul_le_mul_of_nonneg_left hα hq0.le]
 have hL:q*Fintype.card α<=1:=by linarith
 have hT1':(T:ℝ)*q<=p:=hT1
 have hT2':p<=((T:ℝ)+1)*q:=hT2
 have hlog1:1<=Real.log (32*D^2):=by
  rw[Real.le_log_iff_exp_le (by positivity)]
  have:=Real.exp_one_lt_d9;linarith[mul_le_mul hD hD (by norm_num) (by linarith)]
 have hpD1:990000<=p*D:=by linarith
 have hpD0:0<p*D:=by positivity
 have hpq:q<=p:=by
  have:q*D<=p*D:=by linarith
  exact le_of_mul_le_mul_right this hD0
 set q':=q*(1-16*p) with hq'd
 have hq'0:0<=q':=mul_nonneg hq0.le (by linarith)
 have hq'q:q'<=q:=by linarith[mul_pos hp hq0]
 have hq'Δ:q'<=q*(1-2*(4*p*D)*(2/D)):=by
  rw[show 2*(4*p*D)*(2/D)=16*p by field_simp;ring]
 let I:ι⊕(ω⊕(Unit⊕κ))->Finset (α×α):=
  Sum.elim (λ v=>diag (N v)) (Sum.elim (λ j=>diag (M j))
   (Sum.elim (λ _=>diag Finset.univ) S))
 let hh:ι⊕(ω⊕(Unit⊕κ))->ℕ:=
  Sum.elim (λ _=>2) (Sum.elim (λ _=>2) (Sum.elim (λ _=>3) (λ _=>2)))
 let c:ι⊕(ω⊕(Unit⊕κ))->ℝ:=
  Sum.elim (λ _=>(25/8*D)*q) (Sum.elim (λ _=>D*q)
   (Sum.elim (λ _=>(Fintype.card α:ℝ)*q) (λ _=>(2*D)*q)))
 let Δc:ι⊕(ω⊕(Unit⊕κ))->ℝ:=
  Sum.elim (λ _=>4*p*D) (Sum.elim (λ _=>201/200*p*D)
   (Sum.elim (λ _=>p*Fintype.card α+p*D^2/100) (λ _=>21/10*p*D)))
 let θ:ι⊕(ω⊕(Unit⊕κ))->ℝ:=
  Sum.elim (λ _=>7/100) (Sum.elim (λ _=>1/800)
   (Sum.elim (λ _=>1/5600) (λ _=>1/80)))
 have hH: ∀r,Q9 𝒯 (I r) (hh r):=by
  rintro(v | j | u | k)
  ·exact QbH hS v
  ·exact Wy 𝒯 (M j) 2 (hM2 j)
  ·exact QbE hS
  ·exact hHw k
 have hwtS: ∀k,∑ab∈S k,wt ab=2*(S k).card:=by
  intro k
  rw[Finset.sum_congr rfl λ ab hab=>(show wt ab=2 by unfold wt;rw[if_neg (hne k ab hab)]),
   Finset.sum_const,nsmul_eq_mul];ring
 have hc: ∀r,q* ∑ab∈I r,wt ab<=c r:=by
  rintro(v | j | u | k)
  · show q* ∑ab∈diag (N v),wt ab<=(25/8*D)*q
    rw[ZO];linarith[mul_le_mul_of_nonneg_left (hN v) hq0.le]
  · show q* ∑ab∈diag (M j),wt ab<=D*q
    rw[ZO];linarith[mul_le_mul_of_nonneg_left (hM j) hq0.le]
  · show q* ∑ab∈diag Finset.univ,wt ab<=(Fintype.card α:ℝ)*q
    rw[ZO,Finset.card_univ];linarith
  · show q* ∑ab∈S k,wt ab<=(2*D)*q
    rw[hwtS];linarith[mul_le_mul_of_nonneg_left (hSD k) hq0.le]
 have Qo: ∀r,0<=θ r:=by rintro(v | j | u | k)<;>norm_num[θ]
 have hθ1: ∀r,θ r*hh r<=1:=by rintro(v | j | u | k)<;>norm_num[θ,hh]
 have hX: ∀r,3/10^6*(p*D)<=Xc T (hh r) (c r) (Δc r) (θ r):=by
  rintro(v | j | u | k)
  · refine le_trans ?_ (J2 T 2 ((25/8*D)*q) (4*p*D) (7/100) (7/8*(p*D))
     (p*(25/8*D)*(2+1/100)) (by positivity) (by norm_num) (by norm_num) ?_
     (Qbc T 2 q (25/8*D) p (1/100) hq0.le (by positivity) hT1' (by linarith)))
    ·linarith
    ·linarith[mul_le_mul_of_nonneg_left hT1' hD0.le]
  · refine le_trans ?_ (J2 T 2 (D*q) (201/200*p*D) (1/800) (1/200*(p*D))
     (p*D*(2+1/1000)) (by positivity) (by norm_num) (by norm_num) ?_
     (Qbc T 2 q D p (1/1000) hq0.le hD0.le hT1' hDq'))
    ·linarith
    ·linarith[mul_le_mul_of_nonneg_left hT1' hD0.le]
  · have hα0:(0:ℝ)<=Fintype.card α:=Nat.cast_nonneg _
    refine le_trans ?_ (J2 T 3 ((Fintype.card α:ℝ)*q) (p*Fintype.card α+p*D^2/100)
     (1/5600) (p*D^2/100) (28*p*D^2) (by positivity) (by norm_num) (by norm_num) ?_
     ((Qbc T 3 q (Fintype.card α) p (1/2) hq0.le hα0 hT1' (by linarith)).trans ?_))
    · have:3/10^6*(p*D)<=p*D*D/1120000:=by linarith[mul_le_mul_of_nonneg_left hD hpD0.le]
      linarith
    · have:(Fintype.card α:ℝ)*q*T<=Fintype.card α*p:=by linarith[mul_le_mul_of_nonneg_left hT1' hα0]
      linarith
    ·push_cast;linarith[mul_le_mul_of_nonneg_left hα hp.le]
  · refine le_trans ?_ (J2 T 2 ((2*D)*q) (21/10*p*D) (1/80) (1/10*(p*D))
     (p*(2*D)*(2+1/500)) (by positivity) (by norm_num) (by norm_num) ?_
     (Qbc T 2 q (2*D) p (1/500) hq0.le (by positivity) hT1' (by linarith)))
    ·linarith
    ·linarith[mul_le_mul_of_nonneg_left hT1' hD0.le]
 have hlogpos:0<Real.log (32*D^2):=by linarith
 have hexpc: ∀r,Real.exp (-Xc T (hh r) (c r) (Δc r) (θ r))<=1/(1024*D^4):=by
  intro r
  have h1:Real.log ((32*D^2)^2)<=Xc T (hh r) (c r) (Δc r) (θ r):=by
   rw[Real.log_pow];push_cast;have:=hX r;linarith
  calc Real.exp (-Xc T (hh r) (c r) (Δc r) (θ r))
     <=Real.exp (-Real.log ((32*D^2)^2)):=Real.exp_le_exp.mpr (by linarith)
   _=1/(1024*D^4):=by
    rw[Real.exp_neg,Real.exp_log (by positivity)];field_simp;ring
 set θw:ℝ:=ε/(421/100) with hθwd
 have hθw0:0<=θw:=by positivity
 have hθw1:θw*(2*D*q)<=1/1000:=by
  have:θw<=1/2:=by rw[hθwd,div_le_iff₀ (by norm_num)];linarith
  have h2:2*D*q<=1/500:=by linarith
  have:=mul_le_mul this h2 (by positivity) (by norm_num)
  linarith
 have hU0:U q' T 0<=p:=by
  have:=Qb1 (T:=T) hq'0 (hq'q.trans hq1);have:q'*T<=q*T:=mul_le_mul_of_nonneg_right hq'q (Nat.cast_nonneg _);linarith
 have hU00:0<=U q' T 0:=Zf hq'0 (hq'q.trans hq1) 0
 have hTvW:(T:ℝ)*vW q q' (2/D) T 2 D (21/10*p*D)<=421/100*(p^2*D):=by
  unfold vW;have hU2:U q' T 0^2<=p^2:=pow_le_pow_left₀ hU00 hU0 2
  have e:(T:ℝ)*(21*D^2*q^2+(2:ℕ)*q*(2*D*U q' T 0^2+D*(2/D)
    +21/10*p*D))=(T*q)*(21*(q*D^2)+2*(2*D*U q' T 0^2+2
    +21/10*p*D)):=by
   field_simp;ring
  rw[e,hqD2]
  have hin:0<=21*(1/16:ℝ)+2*(2*D*U q' T 0^2+2+21/10*p*D):=by
   positivity
  have h1:=mul_le_mul_of_nonneg_right hT1' hin
  have h2:p*(21*(1/16:ℝ)+2*(2*D*U q' T 0^2+2+21/10*p*D))
     <=p*(21*(1/16:ℝ)+2*(2*D*p^2+2+21/10*p*D)):=by
   apply mul_le_mul_of_nonneg_left _ hp.le
   linarith[mul_le_mul_of_nonneg_left hU2 hD0.le]
  have h3:p*(2*(2*D*p^2))<=4/1000*(p^2*D):=by
   have:p*(2*(2*D*p^2))=4*p*(p^2*D):=by ring
   rw[this];exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h4:p*(21/16+4)<=6/1000*(p^2*D):=by
   have:6/1000*(p^2*D)=p*(6/1000*(p*D)):=by ring
   rw[this];exact mul_le_mul_of_nonneg_left (by linarith) hp.le
  linarith
 have hXW:Real.log (32*D^2)<=XW q q' (2/D) T 2 D (21/10*p*D) θw (ε*p^2*D):=by
  unfold XW;have hb:bk (θw*(2*D*q))<=1/2+1/1000:=by unfold bk;linarith
  have QM:0<=bk (θw*(2*D*q)):=QQ (by positivity)
  have hvW0:0<=(T:ℝ)*vW q q' (2/D) T 2 D (21/10*p*D):=by
   unfold vW;positivity
  have e1:bk (θw*(2*D*q))*θw^2*((T:ℝ)*vW q q' (2/D) T 2 D (21/10*p*D))
     <=(1/2+1/1000)*θw^2*(421/100*(p^2*D)):=by
   apply mul_le_mul (mul_le_mul_of_nonneg_right hb (sq_nonneg _)) hTvW hvW0 (by positivity)
  have e2:θw*(ε*p^2*D)-(1/2+1/1000)*θw^2*(421/100*(p^2*D))
    =(100/421)*(499/1000)*(ε^2*p^2*D):=by
   rw[hθwd];field_simp;ring
  linarith
 have hexpw:Real.exp (-XW q q' (2/D) T 2 D (21/10*p*D) θw (ε*p^2*D))
    <=1/(32*D^2):=by
  calc Real.exp (-XW q q' (2/D) T 2 D (21/10*p*D) θw (ε*p^2*D))
     <=Real.exp (-Real.log (32*D^2)):=Real.exp_le_exp.mpr (by linarith)
   _=1/(32*D^2):=by rw[Real.exp_neg,Real.exp_log (by positivity)];ring
 have hTD:(T:ℝ)+1<=D^2:=by
  have:(T:ℝ)*q*(16*D^2)=T:=by rw[hqd];field_simp
  have:(T:ℝ)<=16*p*D^2:=by linarith[mul_le_mul_of_nonneg_right hT1' (by positivity:(0:ℝ)<=16*D^2)]
  linarith[mul_le_mul_of_nonneg_left hp1 (sq_nonneg D),mul_le_mul hD hD (by norm_num) (by linarith)]
 have hcard:(Fintype.card (ι⊕(ω⊕(Unit⊕κ))):ℝ)<=25*D^2:=by
  simp only[Fintype.card_sum,Fintype.card_unit];push_cast;linarith[mul_le_mul_of_nonneg_right hD hD0.le]
 have hfail:((T:ℝ)+1)* ∑r,Real.exp (-Xc T (hh r) (c r) (Δc r) (θ r))
   +(Fintype.card κ:ℝ)*Real.exp (-XW q q' (2/D) T 2 D (21/10*p*D) θw
    (ε*p^2*D))<1:=by
  have h1: ∑r,Real.exp (-Xc T (hh r) (c r) (Δc r) (θ r))
     <=(Fintype.card (ι⊕(ω⊕(Unit⊕κ))):ℝ)*(1/(1024*D^4)):=by
   refine(Finset.sum_le_sum λ r _=>hexpc r).trans (le_of_eq ?_)
   rw[Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have h2:(Fintype.card (ι⊕(ω⊕(Unit⊕κ))):ℝ)*(1/(1024*D^4))
     <=25*D^2*(1/(1024*D^4)):=mul_le_mul_of_nonneg_right hcard (by positivity)
  have h3:((T:ℝ)+1)* ∑r,Real.exp (-Xc T (hh r) (c r) (Δc r) (θ r))
     <=D^2*(25*D^2*(1/(1024*D^4))):=
   mul_le_mul hTD (h1.trans h2) (Finset.sum_nonneg λ _ _=>(Real.exp_pos _).le)
    (by positivity)
  have e3:D^2*(25*D^2*(1/(1024*D^4)))=25/1024:=by field_simp
  have h4:(Fintype.card κ:ℝ)*Real.exp (-XW q q' (2/D) T 2 D (21/10*p*D) θw
    (ε*p^2*D))<=8*D^2*(1/(32*D^2)):=
   mul_le_mul QG hexpw (Real.exp_pos _).le (by positivity)
  have e4:8*D^2*(1/(32*D^2))=1/4:=by field_simp;ring
  linarith
 have h2q:2*q<=p:=by
  have:2*q*D<=p*D:=by linarith
  exact le_of_mul_le_mul_right this hD0
 have h3q:3*q<=p^2:=by
  have:3*q*D^2<=p^2*D^2:=by
   rw[show 3*q*D^2=3*(q*D^2) by ring,hqD2];linarith[mul_le_mul hpD1 hpD1 (by norm_num) hpD0.le]
  exact le_of_mul_le_mul_right this (by positivity)
 have hUlow:p^2*(1-34*p)<=U q' T 0^2-q'^2*T:=
  Qeo p q T hp hp1 hq0 h2q h3q hT1' hT2'
 obtain⟨y,-,hI,-,hG,hW⟩:=QaA hS q hq0.le hq1 hL T I hh c Δc θ hH hc Qo hθ1
  (4*p*D) Sum.inl (λ v=>rfl) (λ v=>le_rfl) q' hq'0 hq'q hq'Δ S hne 2 hHw D hD0.le
  hSD (21/10*p*D) (λ k=>Sum.inr (Sum.inr (Sum.inr k))) (λ k=>rfl)
  (λ k=>le_rfl) (by positivity) θw (ε*p^2*D) hθw0 (by linarith) hfail
 set P:=y.2.2.1 with hPd
 have hmem: ∀g,g∉y.1↔g∈P.biUnion id:=by
  intro g;rw[hI.2.2.1];simp[hPd]
 have hfil: ∀X:Finset α,X\y.1=X.filter (λ g=>g∈P.biUnion id):=by
  intro X;ext g;rw[Finset.mem_sdiff,Finset.mem_filter,hmem]
 refine⟨P,λ f hf=>hI.2.1 f hf,hI.2.2.2,λ v=> ?_,λ j=> ?_, ?_,λ k=> ?_⟩
 · have:=hG (Sum.inl v)
   change QA (diag (N v)) y.1<=4*p*D at this
   rwa[ZM,hfil] at this
 · have:=hG (Sum.inr (Sum.inl j))
   change QA (diag (M j)) y.1<=201/200*p*D at this
   rwa[ZM,hfil] at this
 · have:=hG (Sum.inr (Sum.inr (Sum.inl ())))
   change QA (diag Finset.univ) y.1<=p*Fintype.card α+p*D^2/100 at this
   rw[ZM,hfil,Finset.filter_univ_mem] at this
   exact this
 · have h1:=hW k
   have hf:(S k).filter (λ ab=>ab.1∉y.1/\ab.2∉y.1)
     =(S k).filter (λ ab=>ab.1∈P.biUnion id/\ab.2∈P.biUnion id):=
    Finset.filter_congr λ ab _=>by rw[hmem,hmem]
   rw[hf] at h1
   have h0:(0:ℝ)<=(S k).card:=Nat.cast_nonneg _
   have:=mul_le_mul_of_nonneg_left hUlow h0
   linarith
end Qez
end Qa.Qb.T10H
end
section
namespace Qa.Qb.ResH
open Finset Qa.Qb.T9 Qa.Qb.T9Eq Qa.Qb.T10H
section Graph
variable {X : Type} [Fintype X] [DecidableEq X] {D : SimpleGraph X} [DecidableRel D.Adj]
lemma Qa9 {t t':Finset X} (h3:t.card=3) (hcl: ∀x∈t,∀y∈t,x≠y->D.Adj x y)
  (h3':t'.card=3) (h:Qm D t=Qm D t'):t=t':=by
 refine Finset.eq_of_subset_of_card_le (T9Eq.hat_sub h3 hcl h.le) ?_
 rw[h3,h3']
lemma QcE {𝒯:Finset (Finset X)} (hT: ∀t∈𝒯,t.card=3) (e:D.edgeSet):
  ∃u v,∀f∈𝒯.image (Qm D),e∈f->f.erase e⊆Nx D u∪Nx D v:=by
 obtain⟨e,he⟩:=e
 induction e using Sym2.ind with
 | _ p r=>
 refine⟨p,r,λ f hf hef=> ?_⟩
 obtain⟨t,ht,rfl⟩:=Finset.mem_image.mp hf
 have hpr:p≠r:=D.ne_of_adj he
 have hpt:=((Qp he).mp hef)
 intro g hg
 obtain⟨hge,hg⟩:=Finset.mem_erase.mp hg
 obtain⟨g,hgE⟩:=g
 induction g using Sym2.ind with
 | _ a b=>
 have hab:a≠b:=D.ne_of_adj hgE
 have hgt:=(Qp hgE).mp hg
 rw[Finset.mem_union,Wk,Wk]
 by_contra hcon
 push Not at hcon
 obtain⟨⟨h1,h2⟩,h3,h4⟩:=hcon
 exact T9G.no_four (hT t ht) hpr h1 h2 h3 h4 hab
  hpt.1 hpt.2 hgt.1 hgt.2
noncomputable def QR (e0:D.edgeSet) (x z:X):D.edgeSet:=
 if h:s(x,z)∈D.edgeSet then⟨s(x,z),h⟩ else e0
omit [Fintype X] [DecidableEq X] in
lemma ZX {e0:D.edgeSet} {x z:X} (h:D.Adj x z):(QR e0 x z).1=s(x,z):=by
 unfold QR;rw[dif_pos (show s(x,z)∈D.edgeSet from h)]
noncomputable def ep (e:D.edgeSet):X×X:=Quot.out e.1
omit [Fintype X] [DecidableEq X] [DecidableRel D.Adj] in
lemma Qa7 (e:D.edgeSet):s((ep e).1,(ep e).2)=e.1:=Quot.out_eq e.1
lemma Zm {e0:D.edgeSet} {x z:X} (h:D.Adj x z) (t:Finset X):
  QR e0 x z∈Qm D t↔x∈t/\z∈t:=by
 simp only[Qm,Finset.mem_filter,Finset.mem_univ,true_and,ZX h,Finset.mk_mem_sym2_iff]
lemma QbF {x y:X} {e:D.edgeSet} (hx:x∈e.1) (h:e.1=s(x,y)):ZE D x e=y:=by
 have h1:=Qx hx;rw[h,Sym2.eq_iff] at h1;rcases h1 with⟨-,h2⟩ | ⟨h2,h3⟩
 ·exact h2
 ·rw[h3,h2]
lemma QaW {x y:X} {e:D.edgeSet} (hx:x∈e.1) (h:e.1=s(y,x)):ZE D x e=y:=
 QbF hx (h.trans Sym2.eq_swap)
set_option maxHeartbeats 4000000 in
theorem Qan (Δ:ℕ) (p ε:ℝ) (T:ℕ) (hΔ:(64:ℝ)<=Δ) (hp:0<p)
  (hp1:p<=1/1000) (hε:0<ε) (hε1:ε<=1)
  (hT1:(T:ℝ)*(1/(16*(Δ:ℝ)^2))<=p) (hT2:p<=((T:ℝ)+1)*(1/(16*(Δ:ℝ)^2)))
  {𝒯:Finset (Finset X)} {ω:Finset X->ℝ}
  (hT: ∀t∈𝒯,t.card=3/\ ∀x∈t,∀y∈t,x≠y->D.Adj x y)
  (QF: ∀t∈𝒯,0<=ω t/\ω t<=2/Δ)
  (hsum: ∀x y,D.Adj x y-> ∑t∈𝒯.filter (λ t=>x∈t/\y∈t),ω t=1)
  (hX:Fintype.card X<=4*Δ)
  (hE:(Fintype.card D.edgeSet:ℝ)<=8*(Δ:ℝ)^2)
  (hdeg: ∀x,((Nx D x).card:ℝ)<=25/8*Δ)
  (Wn:X->X->Finset X) (hWa: ∀a z b,b∈Wn a z->D.Adj b z)
  (hW: ∀a z,((Wn a z).card:ℝ)<=Δ)
  (Cw:X->X->Finset X) (hCa: ∀x y z,z∈Cw x y->D.Adj x z/\D.Adj y z)
  (hCs: ∀x y,Cw x y=Cw y x) (hC: ∀x y,((Cw x y).card:ℝ)<=Δ)
  (hpD:10^6*Real.log (32*(Δ:ℝ)^2)<=p*Δ)
  (hε2:17/2*Real.log (32*(Δ:ℝ)^2)<=ε^2*p^2*Δ):
  ∃𝒬⊆𝒯,(∀t∈𝒬,∀t'∈𝒬,t≠t'->(t∩t').card<=1)/\
   (∀x,((univ.filter λ y=>x≠y/\ ∃t∈𝒬,x∈t/\y∈t).card:ℝ)<=4*p*Δ)/\
   (∀a z,(((Wn a z).filter λ b=> ∃t∈𝒬,b∈t/\z∈t).card:ℝ)<=201/200*p*Δ)/\
   (3*(𝒬.card:ℝ)<=p*Fintype.card D.edgeSet+p*(Δ:ℝ)^2/100)/\
   (∀x y,D.Adj x y->((Cw x y).card:ℝ)*p^2*(1-34*p)-ε*p^2*Δ<=
    (((Cw x y).filter λ z=>(∃t∈𝒬,x∈t/\z∈t)/\ ∃t∈𝒬,y∈t/\z∈t).card:ℝ)):=by
 classical
 have hΔ0:(0:ℝ)<Δ:=by linarith
 have hω8: ∀t∈𝒯,0<=ω t/\ω t<=8/((4*Δ:ℕ):ℝ):=λ t ht=>by
  refine⟨(QF t ht).1,le_of_le_of_eq (QF t ht).2 ?_⟩;push_cast;field_simp;ring
 have hΔ1:1<=4*Δ:=by
  have:(1:ℝ)<=4*Δ:=by linarith
  exact_mod_cast this
 have hS:=T9G.sys_hat (D:=D) (4*Δ) hΔ1 (by omega) hT hω8 hsum
 have hP0:=Qt.Qd1 hS (QcE (λ t ht=>(hT t ht).1))
 have hP:Qu (𝒯.image (Qm D)) (W1 D 𝒯 ω) (Nx D) (2/(Δ:ℝ)):=by
  convert hP0 using 1;push_cast;field_simp;ring
 set M:X×X->Finset D.edgeSet:=λ j=>univ.filter (λ e=> ∃b∈Wn j.1 j.2,e.1=s(b,j.2))
  with hMdef
 have hM2: ∀j,∀f∈𝒯.image (Qm D),(f∩M j).card<=2:=by
  intro j f hf;refine le_trans (Finset.card_le_card ?_) (hP.J7 j.2 f hf);intro e he;rw[Finset.mem_inter] at he⊢;refine⟨he.1, ?_⟩;obtain⟨b,-,hb⟩:=(Finset.mem_filter.mp he.2).2;simp[Nx,hb]
 have hM: ∀j,((M j).card:ℝ)<=Δ:=by
  intro j;refine le_trans (Nat.cast_le.mpr ?_) (hW j.1 j.2);refine Finset.card_le_card_of_injOn (ZE D j.2) ?_ ?_
  · intro e he
    obtain⟨b,hb,hbe⟩:=(Finset.mem_filter.mp he).2
    have hz:j.2∈e.1:=by rw[hbe];exact Sym2.mem_mk_right _ _
    simp only[Finset.mem_coe]
    rw[QaW hz hbe];exact hb
  · intro e1 h1 e2 h2 h
    obtain⟨b1,-,QO⟩:=(Finset.mem_filter.mp h1).2
    obtain⟨b2,-,hb2⟩:=(Finset.mem_filter.mp h2).2
    have hz1:j.2∈e1.1:=by rw[QO];exact Sym2.mem_mk_right _ _
    have hz2:j.2∈e2.1:=by rw[hb2];exact Sym2.mem_mk_right _ _
    apply Subtype.ext
    rw[<-Qx hz1,<-Qx hz2,h]
 have hωc:(Fintype.card (X×X):ℝ)<=16*(Δ:ℝ)^2:=by
  rw[Fintype.card_prod];have:(Fintype.card X:ℝ)<=4*Δ:=by exact_mod_cast hX
  push_cast;nlinarith[Nat.cast_nonneg (α:=ℝ) (Fintype.card X)]
 set S:D.edgeSet->Finset (D.edgeSet×D.edgeSet):=λ e=>
  (Cw (ep e).1 (ep e).2).image (λ z=>(QR e (ep e).1 z,QR e (ep e).2 z)) with hSdef
 have hxy: ∀e:D.edgeSet,D.Adj (ep e).1 (ep e).2:=by
  intro e;have h:=e.2;rw[<-Qa7 e] at h;exact h
 have hne: ∀e,∀ab∈S e,ab.1≠ab.2:=by
  intro e ab hab heq;obtain⟨z,hz,rfl⟩:=Finset.mem_image.mp hab;obtain⟨h1,h2⟩:=hCa _ _ z hz;have:=congrArg Subtype.val heq;simp only[ZX h1,ZX h2,Sym2.eq_iff] at this;rcases this with⟨h,-⟩ | ⟨h,h'⟩
  ·exact(hxy e).ne h
  ·exact(hxy e).ne (h.trans h')
 have hHw: ∀e,Q9 (𝒯.image (Qm D)) (S e) 2:=by
  intro e f hf;obtain⟨t,ht,rfl⟩:=Finset.mem_image.mp hf;obtain⟨h3,-⟩:=hT t ht;rw[hSdef,Finset.filter_image];refine le_trans Finset.card_image_le ?_;set x:=(ep e).1;set y:=(ep e).2
  have key: ∀z∈Cw x y,((QR e x z,QR e y z).1∈Qm D t\/(QR e x z,QR e y z).2∈Qm D t)↔
    ((x∈t/\z∈t)\/(y∈t/\z∈t)):=by
   intro z hz
   obtain⟨h1,h2⟩:=hCa _ _ z hz
   rw[Zm h1,Zm h2]
  by_cases hx:x∈t
  · have hsub:(Cw x y).filter (λ z=>(QR e x z,QR e y z).1∈Qm D t\/
      (QR e x z,QR e y z).2∈Qm D t)⊆t.erase x:=by
     intro z hz
     obtain⟨hz1,hz2⟩:=Finset.mem_filter.mp hz
     rw[key z hz1] at hz2
     have hzt:z∈t:=by rcases hz2 with h | h<;>exact h.2
     exact Finset.mem_erase.mpr ⟨λ h=>(hCa _ _ z hz1).1.ne h.symm,hzt⟩
    refine(Finset.card_le_card hsub).trans ?_
    rw[Finset.card_erase_of_mem hx,h3]
  · by_cases hy:y∈t
    · have hsub:(Cw x y).filter (λ z=>(QR e x z,QR e y z).1∈Qm D t\/
        (QR e x z,QR e y z).2∈Qm D t)⊆t.erase y:=by
       intro z hz
       obtain⟨hz1,hz2⟩:=Finset.mem_filter.mp hz
       rw[key z hz1] at hz2
       have hzt:z∈t:=by rcases hz2 with h | h<;>exact h.2
       exact Finset.mem_erase.mpr ⟨λ h=>(hCa _ _ z hz1).2.ne h.symm,hzt⟩
      refine(Finset.card_le_card hsub).trans ?_
      rw[Finset.card_erase_of_mem hy,h3]
    · have hsub:(Cw x y).filter (λ z=>(QR e x z,QR e y z).1∈Qm D t\/
        (QR e x z,QR e y z).2∈Qm D t)=∅:=by
       rw[Finset.filter_eq_empty_iff]
       intro z hz hc
       rw[key z hz] at hc
       rcases hc with h | h
       ·exact hx h.1
       ·exact hy h.1
      rw[hsub];simp
 have hSD: ∀e,((S e).card:ℝ)<=Δ:=λ e=>
  le_trans (Nat.cast_le.mpr Finset.card_image_le) (hC _ _)
 have hι:(Fintype.card X:ℝ)<=4*Δ:=by exact_mod_cast hX
 obtain⟨P',hP'sub,hP'disj,hdegc,hwinc,hsizec,hwedc⟩:=
  QcA (Δ:ℝ) p ε T hP hΔ hp hp1 hε hε1 hT1 hT2 hE hι hdeg M hM2 hM hωc S hne hHw hSD hE
   hpD hε2
 set 𝒬:=𝒯.filter (λ t=>Qm D t∈P') with h𝒬
 have hmemU: ∀g:D.edgeSet,g∈P'.biUnion id↔ ∃t∈𝒬,g∈Qm D t:=by
  intro g;simp only[Finset.mem_biUnion,id,h𝒬,Finset.mem_filter];constructor
  · rintro⟨f,hf,hg⟩
    obtain⟨t,ht,rfl⟩:=Finset.mem_image.mp (hP'sub hf)
    exact⟨t,⟨ht,hf⟩,hg⟩
  · rintro⟨t,⟨-,hf⟩,hg⟩
    exact⟨_,hf,hg⟩
 have hpair: ∀x y,x≠y->(∃t∈𝒬,x∈t/\y∈t)->D.Adj x y:=by
  rintro x y hne ⟨t,ht,hx,hy⟩;exact(hT t (Finset.mem_filter.mp ht).1).2 x hx y hy hne
 have hedge: ∀x y (h:D.Adj x y),(⟨s(x,y),h⟩:D.edgeSet)∈P'.biUnion id↔
   ∃t∈𝒬,x∈t/\y∈t:=by
  intro x y h
  rw[hmemU]
  simp only[Qp h]
 refine⟨𝒬,Finset.filter_subset _ _, ?_, ?_, ?_, ?_, ?_⟩
 ·
  intro t ht t' ht' hne;have ht1:=Finset.mem_filter.mp ht;have ht1':=Finset.mem_filter.mp ht'
  have hhne:Qm D t≠Qm D t':=λ h=>
   hne (Qa9 (hT t ht1.1).1 (hT t ht1.1).2 (hT t' ht1'.1).1 h)
  have hdj:=hP'disj _ ht1.2 _ ht1'.2 hhne;by_contra hc;push Not at hc;obtain⟨x,hx,y,hy,hxy⟩:=Finset.one_lt_card.mp hc;have hx':=Finset.mem_inter.mp hx;have hy':=Finset.mem_inter.mp hy;have hadj:D.Adj x y:=(hT t ht1.1).2 x hx'.1 y hy'.1 hxy
  exact Finset.disjoint_left.mp hdj ((Qp hadj).mpr ⟨hx'.1,hy'.1⟩)
   ((Qp hadj).mpr ⟨hx'.2,hy'.2⟩)
 ·
  intro x;refine le_trans (Nat.cast_le.mpr ?_) (hdegc x);refine Finset.card_le_card_of_surjOn (ZE D x) ?_;intro y hy;simp only[Finset.coe_filter,Finset.mem_univ,true_and,Set.mem_setOf_eq] at hy;have hadj:=hpair x y hy.1 hy.2;refine⟨⟨s(x,y),hadj⟩, ?_,QbF (Sym2.mem_mk_left _ _) rfl⟩;simp only[Finset.coe_filter,Set.mem_setOf_eq,Nx,Finset.mem_filter,Finset.mem_univ,true_and];exact⟨Sym2.mem_mk_left _ _,(hedge x y hadj).mpr hy.2⟩
 ·
  intro a z;refine le_trans (Nat.cast_le.mpr ?_) (hwinc (a,z));refine Finset.card_le_card_of_surjOn (ZE D z) ?_;intro b hb;simp only[Finset.coe_filter,Set.mem_setOf_eq] at hb;have hadj:=hWa a z b hb.1;refine⟨⟨s(b,z),hadj⟩, ?_,QaW (Sym2.mem_mk_right _ _) rfl⟩
  simp only[Finset.coe_filter,Set.mem_setOf_eq,hMdef,Finset.mem_filter,Finset.mem_univ,
   true_and]
  exact⟨⟨b,hb.1,rfl⟩,(hedge b z hadj).mpr hb.2⟩
 ·
  have hcardU:(P'.biUnion id).card=3*P'.card:=by
   rw[Finset.card_biUnion]
   · rw[Finset.sum_congr rfl (λ f hf=>show (id f).card=3 from hP.ZN f (hP'sub hf)),
      Finset.sum_const,smul_eq_mul];ring
   · intro f hf f' hf' hne
     exact hP'disj f hf f' hf' hne
  have hcard𝒬:𝒬.card<=P'.card:=by
   refine Finset.card_le_card_of_injOn (Qm D) ?_ ?_
   ·intro t ht;exact(Finset.mem_filter.mp ht).2
   · intro t ht t' ht' h
     have h1:=(Finset.mem_filter.mp ht).1
     have h1':=(Finset.mem_filter.mp ht').1
     exact Qa9 (hT t h1).1 (hT t h1).2 (hT t' h1').1 h
  have:(3*𝒬.card:ℝ)<=((P'.biUnion id).card:ℝ):=by
   rw[hcardU];push_cast;have:(𝒬.card:ℝ)<=P'.card:=by exact_mod_cast hcard𝒬
   linarith
  linarith
 ·
  have hcnt: ∀e:D.edgeSet,
    ((Cw (ep e).1 (ep e).2).card:ℝ)*p^2*(1-34*p)-ε*p^2*Δ<=
    (((Cw (ep e).1 (ep e).2).filter λ z=>(∃t∈𝒬,(ep e).1∈t/\z∈t)/\
     ∃t∈𝒬,(ep e).2∈t/\z∈t).card:ℝ):=by
   intro e
   have h1:=hwedc e
   have hinj:Set.InjOn (λ z=>(QR e (ep e).1 z,QR e (ep e).2 z)) (Cw (ep e).1 (ep e).2):=by
    intro z hz z' hz' h;have hz1:=(hCa _ _ z hz).1;have hz1':=(hCa _ _ z' hz').1;have:=congrArg (λ q=>q.1.1) h;simp only[ZX hz1,ZX hz1',Sym2.eq_iff] at this;rcases this with⟨-,h2⟩ | ⟨h2,h3⟩
    ·exact h2
    ·exact h3.trans h2
   have hcS:(S e).card=(Cw (ep e).1 (ep e).2).card:=Finset.card_image_of_injOn hinj
   have hle:((S e).filter λ ab=>ab.1∈P'.biUnion id/\ab.2∈P'.biUnion id).card<=
     ((Cw (ep e).1 (ep e).2).filter λ z=>(∃t∈𝒬,(ep e).1∈t/\z∈t)/\
      ∃t∈𝒬,(ep e).2∈t/\z∈t).card:=by
    rw[hSdef,Finset.filter_image]
    refine Finset.card_image_le.trans (Finset.card_le_card ?_)
    intro z hz
    obtain⟨hz1,hz2⟩:=Finset.mem_filter.mp hz
    obtain⟨a1,a2⟩:=hCa _ _ z hz1
    refine Finset.mem_filter.mpr ⟨hz1, ?_, ?_⟩
    · have:=hz2.1
      rw[hmemU] at this
      obtain⟨t,ht,hg⟩:=this
      exact⟨t,ht,(Zm a1 t).mp hg⟩
    · have:=hz2.2
      rw[hmemU] at this
      obtain⟨t,ht,hg⟩:=this
      exact⟨t,ht,(Zm a2 t).mp hg⟩
   rw[hcS] at h1
   exact h1.trans (by exact_mod_cast hle)
  intro x y hadj;have h:=hcnt ⟨s(x,y),hadj⟩;have hep:=Qa7 (⟨s(x,y),hadj⟩:D.edgeSet);generalize ep (⟨s(x,y),hadj⟩:D.edgeSet)=q at h hep;obtain⟨a,b⟩:=q;simp only[Sym2.eq_iff] at hep;rcases hep with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  ·exact h
  · rw[hCs] at h
    refine h.trans (le_of_eq ?_)
    congr 2
    apply Finset.filter_congr
    intro z _
    exact and_comm
end Graph
section Qd5
open Classical
open Qa.Qb.T10 (Gp Wi Qz)
open Qa.Qb.Qe.Qj (Ze Wg Qw QT Z1 Wr Zn TE TC QH
 Qv PD gD Dg)
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ} (H : SimpleGraph V) (P : V -> Finset (Fin Δ))
lemma Jg {c d:Fin Δ}: ¬(Gp H P).Adj (Sum.inr c) (Sum.inr d):=λ h=>h
lemma Qcz (hPd: ∀v,(P v).card=H.degree v) (a z:V⊕Fin Δ):
  (univ.filter λ b=>Qz H P a b z).card<=Δ:=by
 have hdeg: ∀u,(H.neighborFinset u).card<=Δ:=by
  intro u;rw[SimpleGraph.card_neighborFinset_eq_degree,<-hPd];simpa using Finset.card_le_univ (P u)
 rcases a with u | c<;>rcases z with x | d
 · refine(Finset.card_le_card (t:=(univ:Finset (Fin Δ)).image Sum.inr) ?_).trans
    (Finset.card_image_le.trans (by simp))
   rintro(v | e) hb
   ·exact absurd (Finset.mem_filter.mp hb).2.2.2.2 (by simp)
   ·simp
 · refine(Finset.card_le_card (t:=(H.neighborFinset u).image Sum.inl) ?_).trans
    (Finset.card_image_le.trans (hdeg u))
   rintro(v | e) hb
   · have h:=(Finset.mem_filter.mp hb).2.1
     simp only[Finset.mem_image,SimpleGraph.mem_neighborFinset]
     exact⟨v,h,rfl⟩
   ·exact absurd (Finset.mem_filter.mp hb).2.2.2.1 (Jg H P)
 · refine(Finset.card_le_card (t:=(H.neighborFinset x).image Sum.inl) ?_).trans
    (Finset.card_image_le.trans (hdeg x))
   rintro(v | e) hb
   · have h:=(Finset.mem_filter.mp hb).2.2.2.1
     simp only[Finset.mem_image,SimpleGraph.mem_neighborFinset]
     exact⟨v,h.symm,rfl⟩
   ·exact absurd (Finset.mem_filter.mp hb).2.1 (Jg H P)
 · refine(Finset.card_le_card (t:=∅) ?_).trans (by simp)
   intro b hb
   exact absurd (Finset.mem_filter.mp hb).2.2.1 (Jg H P)
lemma alw_swap12 {a b z:V⊕Fin Δ}:Qz H P a b z↔Qz H P b a z:=by
 unfold Qz;constructor
 ·rintro⟨h1,h2,h3,h4⟩;exact⟨h1.symm,h3,h2,by tauto⟩
 ·rintro⟨h1,h2,h3,h4⟩;exact⟨h1.symm,h3,h2,by tauto⟩
lemma Qbe {a b z:V⊕Fin Δ}:Qz H P a b z↔Qz H P a z b:=by
 unfold Qz;constructor
 ·rintro⟨h1,h2,h3,h4⟩;exact⟨h2,h1,h3.symm,by tauto⟩
 ·rintro⟨h1,h2,h3,h4⟩;exact⟨h2,h1,h3.symm,by tauto⟩
lemma QdQ {𝒬:Finset (Finset (V⊕Fin Δ))} {b z:V⊕Fin Δ}
  (h:PD (TE 𝒬) (TC 𝒬) s(b,z)): ∃t∈𝒬,b∈t/\z∈t:=by
 rw[Qe.Qj.J0] at h
 rcases b with u | c<;>rcases z with v | d<;>simp only[gD] at h
 · rcases h with⟨-,t,ht,h1,h2⟩ | ⟨-,t,ht,h1,h2⟩
   ·exact⟨t,ht,h1,h2⟩
   ·exact⟨t,ht,h2,h1⟩
 · rcases h with⟨t,ht,h1,h2⟩ | h
   ·exact⟨t,ht,h1,h2⟩
   ·exact h.elim
 · rcases h with h | ⟨t,ht,h1,h2⟩
   ·exact h.elim
   ·exact⟨t,ht,h2,h1⟩
 ·rcases h with h | h<;>exact h.elim
lemma Qax {𝒬:Finset (Finset (V⊕Fin Δ))} (hT: ∀t∈𝒬,QH H P t):
  Cut.arcs (TE 𝒬) (TC 𝒬)<=4*𝒬.card:=by
 set S1:=(univ:Finset (V×V)).filter (λ q=>TE 𝒬 q.1 q.2)
 set S2:=(univ:Finset (V×Fin Δ)).filter (λ q=>TC 𝒬 q.1 q.2)
 let f1:V×V->Finset (V⊕Fin Δ):=λ q=>
  if h: ∃t∈𝒬,(Sum.inl q.1:V⊕Fin Δ)∈t/\(Sum.inl q.2:V⊕Fin Δ)∈t then h.choose else ∅
 let f2:V×Fin Δ->Finset (V⊕Fin Δ):=λ q=>
  if h: ∃t∈𝒬,(Sum.inl q.1:V⊕Fin Δ)∈t/\(Sum.inr q.2:V⊕Fin Δ)∈t then h.choose else ∅
 have hf1: ∀q∈S1,f1 q∈𝒬/\(Sum.inl q.1:V⊕Fin Δ)∈f1 q/\(Sum.inl q.2:V⊕Fin Δ)∈f1 q:=by
  intro q hq
  have h: ∃t∈𝒬,(Sum.inl q.1:V⊕Fin Δ)∈t/\(Sum.inl q.2:V⊕Fin Δ)∈t:=
   (Finset.mem_filter.mp hq).2.2
  simp only[f1,dif_pos h];exact h.choose_spec
 have hf2: ∀q∈S2,f2 q∈𝒬/\(Sum.inl q.1:V⊕Fin Δ)∈f2 q/\(Sum.inr q.2:V⊕Fin Δ)∈f2 q:=by
  intro q hq
  have h: ∃t∈𝒬,(Sum.inl q.1:V⊕Fin Δ)∈t/\(Sum.inr q.2:V⊕Fin Δ)∈t:=
   (Finset.mem_filter.mp hq).2
  simp only[f2,dif_pos h];exact h.choose_spec
 have c1:S1.card<=2*𝒬.card:=by
  refine(Finset.card_le_mul_card_image (f:=f1) S1 2 ?_).trans ?_
  · intro t ht
    obtain⟨q0,hq0,rfl⟩:=Finset.mem_image.mp ht
    obtain⟨ht𝒬,-,-⟩:=hf1 q0 hq0
    obtain⟨a,b,c,-,-,-,hteq⟩:=hT _ ht𝒬
    have hsub:S1.filter (λ q=>f1 q=f1 q0)⊆{(a,b),(b,a)}:=by
     intro q hq;obtain⟨hqS,hqe⟩:=Finset.mem_filter.mp hq;obtain⟨-,h1,h2⟩:=hf1 q hqS;have hne:q.1≠q.2:=(Finset.mem_filter.mp hqS).2.1;rw[hqe,hteq] at h1 h2
     simp only[Finset.mem_insert,Finset.mem_singleton,Sum.inl.injEq,reduceCtorEq,
      or_false] at h1 h2
     simp only[Finset.mem_insert,Finset.mem_singleton];rcases h1 with h1 | h1<;>rcases h2 with h2 | h2
     ·exact absurd (h1.trans h2.symm) hne
     ·left;exact Prod.ext h1 h2
     ·right;exact Prod.ext h1 h2
     ·exact absurd (h1.trans h2.symm) hne
    exact(Finset.card_le_card hsub).trans Finset.card_le_two
  · refine Nat.mul_le_mul_left 2 (Finset.card_le_card ?_)
    intro t ht
    obtain⟨q,hq,rfl⟩:=Finset.mem_image.mp ht
    exact(hf1 q hq).1
 have c2:S2.card<=2*𝒬.card:=by
  refine(Finset.card_le_mul_card_image (f:=f2) S2 2 ?_).trans ?_
  · intro t ht
    obtain⟨q0,hq0,rfl⟩:=Finset.mem_image.mp ht
    obtain⟨ht𝒬,-,-⟩:=hf2 q0 hq0
    obtain⟨a,b,c,-,-,-,hteq⟩:=hT _ ht𝒬
    have hsub:S2.filter (λ q=>f2 q=f2 q0)⊆{(a,c),(b,c)}:=by
     intro q hq;obtain⟨hqS,hqe⟩:=Finset.mem_filter.mp hq;obtain⟨-,h1,h2⟩:=hf2 q hqS;rw[hqe,hteq] at h1 h2
     simp only[Finset.mem_insert,Finset.mem_singleton,Sum.inl.injEq,Sum.inr.injEq,
      reduceCtorEq,or_false,false_or] at h1 h2
     simp only[Finset.mem_insert,Finset.mem_singleton];rcases h1 with h1 | h1
     ·left;exact Prod.ext h1 h2
     ·right;exact Prod.ext h1 h2
    exact(Finset.card_le_card hsub).trans Finset.card_le_two
  · refine Nat.mul_le_mul_left 2 (Finset.card_le_card ?_)
    intro t ht
    obtain⟨q,hq,rfl⟩:=Finset.mem_image.mp ht
    exact(hf2 q hq).1
 unfold Cut.arcs
 have:((S1.card+S2.card:ℕ):ℝ)<=4*𝒬.card:=by
  have:S1.card+S2.card<=4*𝒬.card:=by omega
  exact_mod_cast this
 push_cast at this
 convert this using 3<;>first | rfl | (congr 1;ext;simp)
set_option maxHeartbeats 4000000 in
theorem resH_Gp (δ γ:ℝ) (QD:0<=δ) (hγ:0<=γ) (hΔ:(64:ℝ)<=Δ)
  (hV3:(Fintype.card V:ℝ)<3*Δ)
  (hPd: ∀v,(P v).card=H.degree v) (hΔP: ∀v,(Δ:ℝ)<=(P v).card+δ*Δ)
  (hcol: ∀(c:Fin Δ) (v:V),((univ.filter λ u=>H.Adj v u/\c∉P u).card:ℝ)<=γ*Δ)
  (w:V->V->Fin Δ->ℝ)
  (hw: ∀u v c,0<=w u v c/\w u v c<=2/Δ/\w u v c=w v u c/\
   (w u v c≠0->H.Adj u v/\c∈P u/\c∈P v))
  (hsE: ∀u v,H.Adj u v-> ∑c,w u v c=1) (hsC: ∀v c,c∈P v-> ∑u,w u v c=1)
  (p ε:ℝ) (hp:0<p) (hp1:p<=1/1000) (hε:0<ε) (hε1:ε<=1)
  (hpD:10^6*Real.log (32*(Δ:ℝ)^2)<=p*Δ)
  (hε2:17/2*Real.log (32*(Δ:ℝ)^2)<=ε^2*p^2*Δ):
  ∃𝒬:Finset (Finset (V⊕Fin Δ)),(∀t∈𝒬,QH H P t)/\Qv 𝒬/\
   Dg (TE 𝒬) (TC 𝒬) (4*p*Δ)/\
   (∀a z,((univ.filter λ b=>PD (TE 𝒬) (TC 𝒬) s(b,z)/\Qz H P a b z).card:ℝ)<=
    201/200*p*Δ)/\
   (∀u v,H.Adj u v->(1-2*δ-γ)*Δ*p^2*(1-34*p)-ε*p^2*Δ<=
    ({c | TC 𝒬 u c/\TC 𝒬 v c}.ncard:ℝ))/\
   (∀v c,c∈P v->(1-2*δ-γ)*Δ*p^2*(1-34*p)-ε*p^2*Δ<=
    ({u | TE 𝒬 v u/\TC 𝒬 u c}.ncard:ℝ))/\
   Cut.arcs (TE 𝒬) (TC 𝒬)<=4/3*(p*(3/2*Fintype.card V*Δ)+p*(Δ:ℝ)^2/100):=by
 set G:=Gp H P with hG
 have hΔ0:(0:ℝ)<Δ:=by linarith
 have hsym: ∀u v c,w u v c=w v u c:=λ u v c=>(hw u v c).2.2.1
 have hirr: ∀u v c,w u v c≠0->u≠v:=λ u v c h=>((hw u v c).2.2.2 h).1.ne
 have hT: ∀t∈Ze w,t.card=3/\ ∀x∈t,∀y∈t,x≠y->G.Adj x y:=by
  intro t ht;obtain⟨⟨a,b,c⟩,hp,rfl⟩:=QT.mp ht;obtain⟨hab,hac,hbc⟩:=(hw a b c).2.2.2 hp;have hne:a≠b:=hirr _ _ _ hp;refine⟨?_, ?_⟩
  · simp only[Qw]
    rw[Finset.card_insert_of_notMem (by simp[hne]),Finset.card_pair (by simp)]
  · intro x hx y hy hxy
    simp only[Qw,Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl<;>rcases hy with rfl | rfl | rfl
    all_goals first | exact absurd rfl hxy | skip
    ·exact hab
    ·exact hac
    ·exact hab.symm
    ·exact hbc
    ·exact hac
    ·exact hbc
 have QF: ∀t∈Ze w,0<=Wg w t/\Wg w t<=2/Δ:=by
  intro t ht;obtain⟨⟨a,b,c⟩,hp,rfl⟩:=QT.mp ht;rw[Z1 hsym hirr _ hp];exact⟨(hw a b c).1,(hw a b c).2.1⟩
 have hsum: ∀x y,G.Adj x y-> ∑t∈(Ze w).filter (λ t=>x∈t/\y∈t),Wg w t=1:=by
  intro x y hxy;rcases x with u | c<;>rcases y with v | d
  · have h:H.Adj u v:=hxy
    rw[Wr hsym hirr h.ne];exact hsE u v h
  · have h:d∈P u:=hxy
    rw[Zn hsym hirr];exact hsC u d h
  · have h:c∈P v:=hxy
    have:(Ze w).filter (λ t=>(Sum.inr c:V⊕Fin Δ)∈t/\(Sum.inl v:V⊕Fin Δ)∈t)=
      (Ze w).filter (λ t=>(Sum.inl v:V⊕Fin Δ)∈t/\(Sum.inr c:V⊕Fin Δ)∈t):=by
     apply Finset.filter_congr;intro t _;exact and_comm
    rw[this,Zn hsym hirr];exact hsC v c h
  ·exact absurd hxy (Jg H P)
 set T:ℕ:= ⌊p*(16*(Δ:ℝ)^2)⌋₊ with hTdef
 have hq0:(0:ℝ)<16*(Δ:ℝ)^2:=by positivity
 have hT1:(T:ℝ)*(1/(16*(Δ:ℝ)^2))<=p:=by
  have:=Nat.floor_le (a:=p*(16*(Δ:ℝ)^2)) (by positivity)
  rw[<-hTdef] at this;rw[mul_one_div,div_le_iff₀ hq0];exact this
 have hT2:p<=((T:ℝ)+1)*(1/(16*(Δ:ℝ)^2)):=by
  have:=Nat.lt_floor_add_one (p*(16*(Δ:ℝ)^2));rw[<-hTdef] at this;rw[mul_one_div,le_div_iff₀ hq0];exact this.le
 have hX:Fintype.card (V⊕Fin Δ)<=4*Δ:=by
  rw[Fintype.card_sum,Fintype.card_fin];have:(Fintype.card V:ℝ)+Δ<=4*Δ:=by linarith
  exact_mod_cast this
 have hEle:(Fintype.card G.edgeSet:ℝ)<=3/2*Fintype.card V*Δ:=by
  have h:=JE.W6 H P hPd
  have e:G.edgeFinset.card=Fintype.card G.edgeSet:=by
   rw[SimpleGraph.edgeFinset_card]
  have e':((Gp H P).edgeFinset.card:ℝ)=Fintype.card G.edgeSet:=by
   rw[<-e]
  rw[e'] at h;linarith
 have hE8:(Fintype.card G.edgeSet:ℝ)<=8*(Δ:ℝ)^2:=by
  have:(Fintype.card V:ℝ)*Δ<=3*Δ*Δ:=mul_le_mul_of_nonneg_right hV3.le hΔ0.le;nlinarith
 have hdeg: ∀x,((Nx G x).card:ℝ)<=25/8*Δ:=by
  intro x
  have h1:(Nx G x).card<=(univ.filter λ y=>G.Adj x y).card:=by
   refine Finset.card_le_card_of_injOn (ZE G x) ?_ ?_
   · intro e he
     have hx:x∈e.1:=(Finset.mem_filter.mp he).2
     have h:=e.2
     rw[<-Qx hx] at h
     simp only[Finset.coe_filter,Finset.mem_univ,true_and,Set.mem_setOf_eq]
     exact h
   · intro e1 h1 e2 h2 h
     have m1:x∈e1.1:=(Finset.mem_filter.mp h1).2
     have m2:x∈e2.1:=(Finset.mem_filter.mp h2).2
     apply Subtype.ext
     rw[<-Qx m1,<-Qx m2,h]
  have h2:=JE.JV H P hPd x
  have h3:((max (2*Δ) (Fintype.card V):ℕ):ℝ)<=3*Δ:=by
   push_cast;exact max_le (by linarith) hV3.le
  have h4:((Nx G x).card:ℝ)<=((max (2*Δ) (Fintype.card V):ℕ):ℝ):=by
   exact_mod_cast h1.trans (le_of_eq_of_le (by rfl) h2)
  linarith
 set Wn:V⊕Fin Δ->V⊕Fin Δ->Finset (V⊕Fin Δ):=λ a z=>univ.filter λ b=>Qz H P a b z
  with hWn
 have hWa: ∀a z b,b∈Wn a z->G.Adj b z:=λ a z b hb=>(Finset.mem_filter.mp hb).2.2.2.1
 have hW: ∀a z,((Wn a z).card:ℝ)<=Δ:=λ a z=>by exact_mod_cast Qcz H P hPd a z
 set Cw:V⊕Fin Δ->V⊕Fin Δ->Finset (V⊕Fin Δ):=λ x y=>univ.filter λ z=>Qz H P x y z
  with hCw
 have hCa: ∀x y z,z∈Cw x y->G.Adj x z/\G.Adj y z:=λ x y z hz=>
  ⟨(Finset.mem_filter.mp hz).2.2.1,(Finset.mem_filter.mp hz).2.2.2.1⟩
 have hCs: ∀x y,Cw x y=Cw y x:=λ x y=>by
  simp only[hCw];apply Finset.filter_congr;intro z _;exact alw_swap12 H P
 have hCW: ∀x y,Cw x y=Wn x y:=λ x y=>by
  simp only[hCw,hWn];apply Finset.filter_congr;intro z _;exact Qbe H P
 have hC: ∀x y,((Cw x y).card:ℝ)<=Δ:=λ x y=>by rw[hCW];exact hW x y
 obtain⟨𝒬,hsub,hdisj,hdg,hwin,hsize,hwed⟩:=Qan (D:=G) Δ p ε T hΔ hp hp1 hε hε1
  hT1 hT2 hT QF hsum hX hE8 hdeg Wn hWa hW Cw hCa hCs hC hpD hε2
 have hTri: ∀t∈𝒬,QH H P t:=by
  intro t ht;obtain⟨⟨a,b,c⟩,hp,rfl⟩:=QT.mp (hsub ht);obtain⟨h1,h2,h3⟩:=(hw a b c).2.2.2 hp;exact⟨a,b,c,h1,h2,h3,rfl⟩
 have hθ0:0<=p^2*(1-34*p):=mul_nonneg (by positivity) (by linarith)
 refine⟨𝒬,hTri,hdisj,⟨λ u=> ?_,λ c=> ?_⟩,λ a z=> ?_,λ u v huv=> ?_,
  λ v c hc=> ?_, ?_⟩
 ·
  have h:=hdg (Sum.inl u);rw[Qa.Qb.Qe.Qe.ZI] at h
  have e1:(univ.filter λ y:V=>(Sum.inl u:V⊕Fin Δ)≠Sum.inl y/\
    ∃t∈𝒬,(Sum.inl u:V⊕Fin Δ)∈t/\Sum.inl y∈t)=univ.filter λ y=>TE 𝒬 u y:=by
   ext y
   rw[Finset.mem_filter,Finset.mem_filter]
   simp only[Finset.mem_univ,true_and,ne_eq,Sum.inl.injEq]
   rfl
  have e2:(univ.filter λ d:Fin Δ=>(Sum.inl u:V⊕Fin Δ)≠Sum.inr d/\
    ∃t∈𝒬,(Sum.inl u:V⊕Fin Δ)∈t/\Sum.inr d∈t)=univ.filter λ d=>TC 𝒬 u d:=by
   ext d
   rw[Finset.mem_filter,Finset.mem_filter]
   simp only[Finset.mem_univ,true_and,ne_eq,reduceCtorEq,not_false_eq_true]
   rfl
  rw[e1,e2] at h;rw[T2.Qf,T2.Qf];push_cast at h⊢;exact h
 ·
  have h:=hdg (Sum.inr c);rw[Qa.Qb.Qe.Qe.ZI] at h;rw[T2.Qf];push_cast at h
  have h0:(0:ℝ)<=((univ.filter λ d:Fin Δ=>(Sum.inr c:V⊕Fin Δ)≠Sum.inr d/\
    ∃t∈𝒬,(Sum.inr c:V⊕Fin Δ)∈t/\Sum.inr d∈t).card:ℝ):=Nat.cast_nonneg _
  have e:(univ.filter λ v:V=>TC 𝒬 v c)=(univ.filter λ v:V=>
    (Sum.inr c:V⊕Fin Δ)≠Sum.inl v/\ ∃t∈𝒬,(Sum.inr c:V⊕Fin Δ)∈t/\Sum.inl v∈t):=by
   ext v
   rw[Finset.mem_filter,Finset.mem_filter]
   simp only[Finset.mem_univ,true_and]
   unfold TC
   constructor
   ·rintro⟨t,ht,h1,h2⟩;exact⟨by simp,t,ht,h2,h1⟩
   ·rintro⟨-,t,ht,h1,h2⟩;exact⟨t,ht,h2,h1⟩
  rw[e];linarith
 ·
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (hwin a z);intro b hb;obtain⟨h1,h2⟩:=(Finset.mem_filter.mp hb).2 |>λ h=>h;exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2⟩,QdQ h1⟩
 ·
  have hadj:G.Adj (Sum.inl u) (Sum.inl v):=huv;have h1:=hwed _ _ hadj;have hr:=JE.QbX H P δ γ hγ QD hPd hΔP hcol _ _ hadj
  have hsub:((Cw (Sum.inl u) (Sum.inl v)).filter λ z=>
    (∃t∈𝒬,(Sum.inl u:V⊕Fin Δ)∈t/\z∈t)/\ ∃t∈𝒬,(Sum.inl v:V⊕Fin Δ)∈t/\z∈t)⊆
    (univ.filter λ c:Fin Δ=>TC 𝒬 u c/\TC 𝒬 v c).image Sum.inr:=by
   intro z hz
   obtain⟨hz1,⟨t,ht,a1,a2⟩,⟨t',ht',b1,b2⟩⟩:=Finset.mem_filter.mp hz
   rcases z with y | c
   ·exact absurd (Finset.mem_filter.mp hz1).2.2.2.2 (by simp)
   · exact Finset.mem_image.mpr ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨t,ht,a1,a2⟩,⟨t',ht',b1,b2⟩⟩,rfl⟩
  have hc:=(Finset.card_le_card hsub).trans Finset.card_image_le
  have hc':((((Cw (Sum.inl u) (Sum.inl v)).filter λ z=>
    (∃t∈𝒬,(Sum.inl u:V⊕Fin Δ)∈t/\z∈t)/\ ∃t∈𝒬,(Sum.inl v:V⊕Fin Δ)∈t/\z∈t).card
    :ℕ):ℝ)<=((univ.filter λ c:Fin Δ=>TC 𝒬 u c/\TC 𝒬 v c).card:ℕ):=by
   exact_mod_cast hc
  rw[T2.Qf];have hm:=mul_le_mul_of_nonneg_right hr hθ0;nlinarith
 ·
  have hadj:G.Adj (Sum.inl v) (Sum.inr c):=hc;have h1:=hwed _ _ hadj;have hr:=JE.QbX H P δ γ hγ QD hPd hΔP hcol _ _ hadj
  have hsub:((Cw (Sum.inl v) (Sum.inr c)).filter λ z=>
    (∃t∈𝒬,(Sum.inl v:V⊕Fin Δ)∈t/\z∈t)/\ ∃t∈𝒬,(Sum.inr c:V⊕Fin Δ)∈t/\z∈t)⊆
    (univ.filter λ u:V=>TE 𝒬 v u/\TC 𝒬 u c).image Sum.inl:=by
   intro z hz
   obtain⟨hz1,⟨t,ht,a1,a2⟩,⟨t',ht',b1,b2⟩⟩:=Finset.mem_filter.mp hz
   rcases z with y | d
   · have hvy:H.Adj v y:=(Finset.mem_filter.mp hz1).2.2.1
     exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨hvy.ne,t,ht,a1,a2⟩,⟨t',ht',b2,b1⟩⟩,rfl⟩
   ·exact absurd (Finset.mem_filter.mp hz1).2.2.2.1 (Jg H P)
  have hc:=(Finset.card_le_card hsub).trans Finset.card_image_le
  have hc':((((Cw (Sum.inl v) (Sum.inr c)).filter λ z=>
    (∃t∈𝒬,(Sum.inl v:V⊕Fin Δ)∈t/\z∈t)/\ ∃t∈𝒬,(Sum.inr c:V⊕Fin Δ)∈t/\z∈t).card
    :ℕ):ℝ)<=((univ.filter λ u:V=>TE 𝒬 v u/\TC 𝒬 u c).card:ℕ):=by
   exact_mod_cast hc
  rw[T2.Qf];have hm:=mul_le_mul_of_nonneg_right hr hθ0;nlinarith
 ·
  have h4:=Qax H P hTri
  have hpE:p*Fintype.card G.edgeSet<=p*(3/2*Fintype.card V*Δ):=
   mul_le_mul_of_nonneg_left hEle hp.le
  linarith
end Qd5
end Qa.Qb.ResH
end
section
namespace Qa.Qb.Qe
open Finset
namespace Qj
section QeL
open Cut
open scoped Classical
open Qa.Qb.T10 (Gp Wi Qz)
open Qa.Qb.Greedy
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}
noncomputable def Wd (H:SimpleGraph V) (P:V->Finset (Fin Δ)) (De:V->V->Prop)
  (Dc:V->Fin Δ->Prop) (J:Finset (Sym2 (V⊕Fin Δ))) (a z:V⊕Fin Δ):
  Finset (Sym2 (V⊕Fin Δ)):=
 J.filter λ e'=> ∃b,e'=s(a,b)/\PD De Dc s(b,z)/\Qz H P a b z
lemma QcH (H:SimpleGraph V) (P:V->Finset (Fin Δ)) (Je:V->V->Prop) (Jc:V->Fin Δ->Prop)
  (hJe: ∀u v,Je u v->Je v u/\H.Adj u v) (hJc: ∀v c,Jc v c->c∈P v)
  {e:Sym2 (V⊕Fin Δ)} (he:e∈ZB Je Jc) {x y:V⊕Fin Δ} (hxy:e=s(x,y)):
  (Gp H P).Adj x y:=by
 rw[QC] at he
 rcases he with⟨u,v,h,rfl⟩ | ⟨v,c,h,rfl⟩
 · rw[Sym2.eq_iff] at hxy
   rcases hxy with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   ·exact(hJe u v h).2
   ·exact(hJe u v h).2.symm
 · rw[Sym2.eq_iff] at hxy
   rcases hxy with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
   ·exact(hJc v c h)
   ·exact(hJc v c h)
lemma QdU (H:SimpleGraph V) (P:V->Finset (Fin Δ)) (De:V->V->Prop) (Dc:V->Fin Δ->Prop)
  (hDe: ∀u v,De u v->De v u/\H.Adj u v) (hDc: ∀v c,Dc v c->c∈P v)
  {a b z:V⊕Fin Δ} (hab:(Gp H P).Adj a b) (h:AT De Dc a b z):Qz H P a b z:=by
 rcases a with u | c<;>rcases b with v | d<;>rcases z with x | f<;>simp only[AT] at h
 ·exact⟨hab,hDc u f h.1,hDc v f h.2,by simp⟩
 ·exact⟨hab,(hDe u x h.1).2,hDc x d h.2,by simp⟩
 ·exact⟨hab,hDc x c h.2,(hDe v x h.1).2,by simp⟩
lemma Qb7 (H:SimpleGraph V) (P:V->Finset (Fin Δ)) (De:V->V->Prop) (Dc:V->Fin Δ->Prop)
  (Je:V->V->Prop) (Jc:V->Fin Δ->Prop)
  (hDe: ∀u v,De u v->De v u/\H.Adj u v) (hDc: ∀v c,Dc v c->c∈P v)
  (hJe: ∀u v,Je u v->Je v u/\H.Adj u v) (hJc: ∀v c,Jc v c->c∈P v)
  (e':Sym2 (V⊕Fin Δ)) (he':e'∈ZB Je Jc) (a z:V⊕Fin Δ)
  (ha:a∈e') (hz:z∈Qg De Dc e'):
  ∃b,e'=s(a,b)/\PD De Dc s(b,z)/\Qz H P a b z:=by
 simp only[Qg,mem_filter,mem_univ,true_and] at hz
 obtain⟨a',b',hab,hAT⟩:=hz
 have hadj:=QcH H P Je Jc hJe hJc he' hab
 have hAl:=QdU H P De Dc hDe hDc hadj hAT
 obtain⟨h1,h2⟩:=QcV De Dc a' b' z hAT
 rw[hab,Sym2.mem_iff] at ha
 rcases ha with rfl | rfl
 ·exact⟨b',hab,h2,hAl⟩
 ·exact⟨a',by rw[hab,Sym2.eq_swap],h1,(ResH.alw_swap12 H P).mp hAl⟩
lemma QcB (H:SimpleGraph V) (P:V->Finset (Fin Δ)) (E0:V->V->Prop) (C0:V->Fin Δ->Prop) (hE: ∀u v,E0 u v->E0 v u/\u≠v)
  (De:V->V->Prop) (Dc:V->Fin Δ->Prop) (𝒮:Finset (Finset (V⊕Fin Δ))) (a z:V⊕Fin Δ):
  ((Wd H P De Dc (ZB (λ u v=>E0 u v/\ ¬TE 𝒮 u v) (λ v c=>C0 v c/\ ¬TC 𝒮 v c)) a z).card:ℝ)<=
   ({y | y∈(univ.filter λ b=>PD De Dc s(b,z)/\Qz H P a b z:Finset (V⊕Fin Δ))/\(Z3 E0 C0 hE).Adj a y/\
    ∀s∈𝒮,¬(a∈s/\y∈s)}.ncard:ℝ):=by
 classical
 set Y:Finset (V⊕Fin Δ):=univ.filter λ y=>y∈(univ.filter λ b=>PD De Dc s(b,z)/\Qz H P a b z:
  Finset (V⊕Fin Δ))/\(Z3 E0 C0 hE).Adj a y/\ ∀s∈𝒮,¬(a∈s/\y∈s) with hY
 have hYc:({y | y∈(univ.filter λ b=>PD De Dc s(b,z)/\Qz H P a b z:Finset (V⊕Fin Δ))/\
   (Z3 E0 C0 hE).Adj a y/\ ∀s∈𝒮,¬(a∈s/\y∈s)}.ncard)=Y.card:=by
  rw[hY,<-Set.ncard_coe_finset];congr 1;ext y;simp
 rw[hYc]
 have hsub:Wd H P De Dc (ZB (λ u v=>E0 u v/\ ¬TE 𝒮 u v) (λ v c=>C0 v c/\ ¬TC 𝒮 v c)) a z⊆
   Y.image (λ y=>s(a,y)):=by
  intro e he
  simp only[Wd,mem_filter] at he
  obtain⟨hJ,b,rfl,hPD,hAl⟩:=he
  rw[mem_image]
  refine⟨b, ?_,rfl⟩
  rw[hY,mem_filter]
  refine⟨mem_univ _,by simp[hPD,hAl], ?_⟩
  rw[QC] at hJ
  rcases hJ with⟨u,v,⟨h1,h2⟩,he⟩ | ⟨v,c,⟨h1,h2⟩,he⟩
  · rw[Sym2.eq_iff] at he
    have huv:=(hE u v h1).2
    rcases he with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    ·refine⟨h1,λ s hs hh=>h2 ⟨huv,s,hs,hh.1,hh.2⟩⟩
    ·refine⟨(hE u v h1).1,λ s hs hh=>h2 ⟨huv,s,hs,hh.2,hh.1⟩⟩
  · rw[Sym2.eq_iff] at he
    rcases he with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    ·refine⟨h1,λ s hs hh=>h2 ⟨s,hs,hh.1,hh.2⟩⟩
    ·refine⟨h1,λ s hs hh=>h2 ⟨s,hs,hh.2,hh.1⟩⟩
 exact_mod_cast(card_le_card hsub).trans card_image_le
theorem W4 (H:SimpleGraph V) (P:V->Finset (Fin Δ))
  (De:V->V->Prop) (Dc:V->Fin Δ->Prop) (Je:V->V->Prop) (Jc:V->Fin Δ->Prop)
  (hDe: ∀u v,De u v->De v u/\H.Adj u v) (hDc: ∀v c,Dc v c->c∈P v)
  (hJe: ∀u v,Je u v->Je v u/\H.Adj u v) (hJc: ∀v c,Jc v c->c∈P v)
  (hJDe: ∀u v,¬(Je u v/\De u v)) (hJDc: ∀v c,¬(Jc v c/\Dc v c))
  (θ Wb:ℝ) (hθ0:0<θ)
  (hwin: ∀a z:V⊕Fin Δ,((Wd H P De Dc (ZB Je Jc) a z).card:ℝ)<=Wb)
  (hcov1: ∀u v,Je u v->θ<={c | Dc u c/\Dc v c}.ncard)
  (hcov2: ∀v c,Jc v c->θ<={u | De v u/\Dc u c}.ncard)
  (hnum:16*Wb<=θ):
  ∃𝒦:Finset (Finset (V⊕Fin Δ)),(∀t∈𝒦,QH H P t)/\Qv 𝒦/\
   (∀u v,Je u v->TE 𝒦 u v)/\(∀v c,Jc v c->TC 𝒦 v c)/\
   (∀u v,TE 𝒦 u v->Je u v\/De u v)/\(∀v c,TC 𝒦 v c->Jc v c\/Dc v c):=by
 classical
 rcases isEmpty_or_nonempty (V⊕Fin Δ) with hX | ⟨⟨x0⟩⟩
 · refine⟨∅,by simp,by simp[Qv],λ u=> ?_,λ v=> ?_,λ u=> ?_,λ v=> ?_⟩
   all_goals exact(hX.false (Sum.inl ‹V›)).elim
 have sJ: ∀u v,Je u v->Je v u:=λ u v h=>(hJe u v h).1
 have sD: ∀u v,De u v->De v u:=λ u v h=>(hDe u v h).1
 set JS:=ZB Je Jc with hJS
 have hCand: ∀e∈JS,θ<=((Qg De Dc e).card:ℝ):=by
  intro e he;rw[hJS,QC] at he;rcases he with⟨u,v,h,rfl⟩ | ⟨v,c,h,rfl⟩
  · have h1:=hcov1 u v h
    rw[T2.Qf] at h1
    have:=Finset.card_le_card (QbA (De:=De) (Dc:=Dc) u v)
    rw[Finset.card_image_of_injective _ Sum.inr_injective] at this
    have:(((univ.filter (λ c=>Dc u c/\Dc v c)).card:ℕ):ℝ)<=(Qg De Dc s(Sum.inl u,Sum.inl v)).card:=by
     exact_mod_cast this
    linarith
  · have h1:=hcov2 v c h
    rw[T2.Qf] at h1
    have:=Finset.card_le_card (Qcy (De:=De) (Dc:=Dc) v c)
    rw[Finset.card_image_of_injective _ Sum.inl_injective] at this
    have:(((univ.filter (λ u=>De v u/\Dc u c)).card:ℕ):ℝ)<=(Qg De Dc s(Sum.inl v,Sum.inr c)).card:=by
     exact_mod_cast this
    linarith
 have hPart: ∀e∈JS,∀z∈Qg De Dc e,
   (((Greedy.Partners JS e z).filter (λ q=>q.2∈Qg De Dc q.1)).card:ℝ)<=4*Wb:=by
  intro e _ z _
  refine Greedy.card_Partners_win JS (Qg De Dc)
   (λ a z=>univ.filter λ e'=>(∃b,e'=s(a,b)/\PD De Dc s(b,z)/\Qz H P a b z)\/
    e'∉JS) Wb ?_ ?_ e z
  · intro e' a z ha hz
    rw[mem_filter];refine⟨mem_univ _, ?_⟩
    by_cases hJ:e'∈JS
    ·left;exact Qb7 H P De Dc Je Jc hDe hDc hJe hJc e' hJ a z ha hz
    ·right;exact hJ
  · intro a z
    have h:=hwin a z
    have:(JS.filter λ e'=>e'∈(univ.filter λ e'=>
      (∃b,e'=s(a,b)/\PD De Dc s(b,z)/\Qz H P a b z)\/e'∉JS))=
      Wd H P De Dc JS a z:=by
     ext e'
     simp only[Wd,mem_filter,mem_univ,true_and]
     constructor
     · rintro⟨h1,h2 | h2⟩
       ·exact⟨h1,h2⟩
       ·exact absurd h1 h2
     ·rintro⟨h1,h2⟩;exact⟨h1,Or.inl h2⟩
    rw[this];exact h
 obtain⟨ψ,hψ1,hψ2⟩:=Greedy.count_cover_P x0 JS (Qg De Dc) θ (4*Wb) hθ0 hPart hCand
  (by linarith)
 have hPD: ∀e'∈JS,∀a'∈e',PD De Dc s(a',ψ e'):=by
  intro e' he' a' ha';have hz:=hψ1 e' he';simp only[Qg,mem_filter,mem_univ,true_and] at hz;obtain⟨a,b,hab,hAT⟩:=hz;obtain⟨h1,h2⟩:=QcV De Dc a b _ hAT;rw[hab,Sym2.mem_iff] at ha';rcases ha' with rfl | rfl
  ·exact h1
  ·exact h2
 have hO: ∀u v,Je u v-> ∃c,ψ s(Sum.inl u,Sum.inl v)=Sum.inr c/\Dc u c/\Dc v c/\
   insert (ψ s(Sum.inl u,Sum.inl v)) (vs s(Sum.inl u,Sum.inl v))={Sum.inl u,Sum.inl v,Sum.inr c}:=by
  intro u v h
  have he:s(Sum.inl u,Sum.inl v)∈JS:=by rw[hJS,QC];exact Or.inl ⟨u,v,h,rfl⟩
  rcases JR _ he _ (hψ1 _ he) with⟨u',v',c,h',he',hz,d1,d2⟩ | ⟨v',c',u',h',he',hz,d1,d2⟩
  · rw[Sym2.eq_iff] at he'
    simp only[Sum.inl.injEq] at he'
    refine⟨c,hz, ?_, ?_, ?_⟩
    · rcases he' with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      ·exact d1
      ·exact d2
    · rcases he' with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      ·exact d2
      ·exact d1
    ·rw[hz,QcU];ext x;simp;tauto
  · rw[Sym2.eq_iff] at he'
    rcases he' with⟨h1,h2⟩ | ⟨h1,h2⟩
    ·exact absurd h2 (by simp)
    ·exact absurd h1 (by simp)
 have hK: ∀v c,Jc v c-> ∃u,ψ s(Sum.inl v,Sum.inr c)=Sum.inl u/\De v u/\Dc u c/\
   insert (ψ s(Sum.inl v,Sum.inr c)) (vs s(Sum.inl v,Sum.inr c))={Sum.inl v,Sum.inl u,Sum.inr c}:=by
  intro v c h
  have he:s(Sum.inl v,Sum.inr c)∈JS:=by rw[hJS,QC];exact Or.inr ⟨v,c,h,rfl⟩
  rcases JR _ he _ (hψ1 _ he) with⟨u',v',c',h',he',hz,d1,d2⟩ | ⟨v',c',u',h',he',hz,d1,d2⟩
  · rw[Sym2.eq_iff] at he'
    rcases he' with⟨h1,h2⟩ | ⟨h1,h2⟩<;>exact absurd h2 (by simp)
  · rw[Sym2.eq_iff] at he'
    have hh:v=v'/\c=c':=by
     rcases he' with⟨h1,h2⟩ | ⟨h1,h2⟩
     ·exact⟨Sum.inl.inj h1,Sum.inr.inj h2⟩
     ·exact absurd h1 (by simp)
    obtain⟨rfl,rfl⟩:=hh
    refine⟨u',hz,d1,d2, ?_⟩
    rw[hz,QcU];ext x;simp;tauto
 have hshape: ∀t∈JS.image (λ e=>insert (ψ e) (vs e)),
   (∃a b c,Je a b/\Dc a c/\Dc b c/\t={Sum.inl a,Sum.inl b,Sum.inr c})\/
   (∃v u c,Jc v c/\De v u/\Dc u c/\t={Sum.inl v,Sum.inl u,Sum.inr c}):=by
  intro t ht
  obtain⟨e,he,rfl⟩:=mem_image.mp ht
  rw[hJS,QC] at he
  rcases he with⟨u,v,h,rfl⟩ | ⟨v,c,h,rfl⟩
  · obtain⟨c,_,d1,d2,ht⟩:=hO u v h
    exact Or.inl ⟨u,v,c,h,d1,d2,ht⟩
  · obtain⟨u,_,d1,d2,ht⟩:=hK v c h
    exact Or.inr ⟨v,u,c,h,d1,d2,ht⟩
 refine⟨JS.image (λ e=>insert (ψ e) (vs e)), ?_, ?_, ?_, ?_, ?_, ?_⟩
 · intro t ht
   rcases hshape t ht with⟨a,b,c,h,d1,d2,rfl⟩ | ⟨v,u,c,h,d1,d2,rfl⟩
   ·exact⟨a,b,c,(hJe a b h).2,hDc _ _ d1,hDc _ _ d2,rfl⟩
   ·exact⟨v,u,c,(hDe v u d1).2,hJc _ _ h,hDc _ _ d2,rfl⟩
 · intro s hs t ht hst
   by_contra hcon
   push Not at hcon
   obtain⟨x,hx,y,hy,hxy⟩:=Finset.one_lt_card.mp hcon
   obtain⟨e,he,rfl⟩:=mem_image.mp hs
   obtain⟨e',he',rfl⟩:=mem_image.mp ht
   have hne:e≠e':=λ h=>hst (by rw[h])
   have A:=Qak e (ψ e) x y (mem_inter.mp hx).1 (mem_inter.mp hy).1 hxy
   have B:=Qak e' (ψ e') x y (mem_inter.mp hx).2 (mem_inter.mp hy).2 hxy
   have hnoJD: ∀e∈JS,∀e'∈JS,∀a'∈e',e≠s(a',ψ e'):=by
    intro e he e' he' a' ha' h;apply QaP hJDe hJDc sJ sD e he;rw[h];exact hPD e' he' a' ha'
   rcases A with A | ⟨a,ha,A⟩<;>rcases B with B | ⟨a',ha',B⟩
   ·exact hne (A.symm.trans B)
   ·exact hnoJD e he e' he' a' ha' (A.symm.trans B)
   ·exact hnoJD e' he' e he a ha (B.symm.trans A)
   ·exact hψ2 e he e' he' hne a ha a' ha' (A.symm.trans B)
 · intro u v h
   obtain⟨c,_,_,_,ht⟩:=hO u v h
   have he:s(Sum.inl u,Sum.inl v)∈JS:=by rw[hJS,QC];exact Or.inl ⟨u,v,h,rfl⟩
   refine⟨(hJe u v h).2.ne,_,mem_image_of_mem _ he, ?_, ?_⟩<;>rw[ht]<;>simp
 · intro v c h
   obtain⟨u,_,_,_,ht⟩:=hK v c h
   have he:s(Sum.inl v,Sum.inr c)∈JS:=by rw[hJS,QC];exact Or.inr ⟨v,c,h,rfl⟩
   refine⟨_,mem_image_of_mem _ he, ?_, ?_⟩<;>rw[ht]<;>simp
 · rintro u v ⟨hne,t,ht,hu,hv⟩
   rcases hshape t ht with⟨a,b,c,h,d1,d2,rfl⟩ | ⟨v',u',c,h,d1,d2,rfl⟩
   · left
     simp only[mem_insert,mem_singleton,Sum.inl.injEq,reduceCtorEq,or_false] at hu hv
     rcases hu with rfl | rfl<;>rcases hv with rfl | rfl
     ·exact absurd rfl hne
     ·exact h
     ·exact sJ _ _ h
     ·exact absurd rfl hne
   · right
     simp only[mem_insert,mem_singleton,Sum.inl.injEq,reduceCtorEq,or_false] at hu hv
     rcases hu with rfl | rfl<;>rcases hv with rfl | rfl
     ·exact absurd rfl hne
     ·exact d1
     ·exact sD _ _ d1
     ·exact absurd rfl hne
 · rintro v c ⟨t,ht,hv,hc⟩
   rcases hshape t ht with⟨a,b,c',h,d1,d2,rfl⟩ | ⟨v',u',c',h,d1,d2,rfl⟩
   · right
     simp only[mem_insert,mem_singleton,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,or_false,false_or] at hv hc
     subst hc
     rcases hv with rfl | rfl
     ·exact d1
     ·exact d2
   · simp only[mem_insert,mem_singleton,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,or_false,false_or] at hv hc
     subst hc
     rcases hv with rfl | rfl
     ·left;exact h
     ·right;exact d2
theorem Qc9 (m:ℕ) (hm:2^80<=m)
  (E0:V->V->Prop) (C0:V->Fin Δ->Prop) (hE: ∀u v,E0 u v->E0 v u/\u≠v)
  (w:V->V->Fin Δ->ℝ)
  (hw: ∀u v c,0<=w u v c/\w u v c<=2/m/\w u v c=w v u c/\
   (w u v c≠0->E0 u v/\C0 u c/\C0 v c))
  (hsE: ∀u v,E0 u v-> ∑c,w u v c=1) (hsC: ∀v c,C0 v c-> ∑u,w u v c=1)
  (hcard:Fintype.card V+Δ<=4*m)
  (Wn:V⊕Fin Δ->V⊕Fin Δ->Finset (V⊕Fin Δ)) (Dw:ℝ) (hDw:0<=Dw)
  (hWn: ∀a z,((Wn a z).card:ℝ)<=Dw):
  ∃𝒮:Finset (Finset (V⊕Fin Δ)),
   (∀s∈𝒮,∃u v c,E0 u v/\C0 u c/\C0 v c/\
    s={Sum.inl u,Sum.inl v,Sum.inr c})/\Qv 𝒮/\
   (∀v,(({y | E0 v y/\ ¬TE 𝒮 v y}.ncard+{c | C0 v c/\ ¬TC 𝒮 v c}.ncard:ℕ):ℝ)<=
    T9G.δG (m:ℝ))/\
   (∀c,(({v | C0 v c/\ ¬TC 𝒮 v c}.ncard:ℕ):ℝ)<=T9G.δG (m:ℝ))/\
   ∀a z,({y | y∈Wn a z/\(Z3 E0 C0 hE).Adj a y/\ ∀s∈𝒮,¬(a∈s/\y∈s)}.ncard:ℝ)<=
    T9G.WbG (m:ℝ) Dw (Fintype.card ((V⊕Fin Δ)×(V⊕Fin Δ))):=by
 have hsym: ∀u v c,w u v c=w v u c:=λ u v c=>(hw u v c).2.2.1
 have hirr: ∀u v c,w u v c≠0->u≠v:=λ u v c h=>(hE u v ((hw u v c).2.2.2 h).1).2
 set D:=Z3 E0 C0 hE with hD
 have hcard':Fintype.card (V⊕Fin Δ)<=4*m:=by simpa using hcard
 have htri: ∀t∈Ze w,t.card=3/\ ∀x∈t,∀y∈t,x≠y->D.Adj x y:=by
  intro t ht;obtain⟨⟨a,b,c⟩,hp,rfl⟩:=QT.mp ht;obtain⟨hab,hac,hbc⟩:=(hw a b c).2.2.2 hp;have hne:a≠b:=hirr _ _ _ hp;refine⟨?_, ?_⟩
  · simp only[Qw]
    rw[Finset.card_insert_of_notMem (by simp[hne]),Finset.card_pair (by simp)]
  · intro x hx y hy hxy
    simp only[Qw,mem_insert,mem_singleton] at hx hy
    have hba:E0 b a:=(hE a b hab).1
    rcases hx with rfl | rfl | rfl<;>rcases hy with rfl | rfl | rfl
    all_goals first | exact absurd rfl hxy | skip
    ·exact hab
    ·exact hac
    ·exact hba
    ·exact hbc
    ·exact hac
    ·exact hbc
 have QF: ∀t∈Ze w,0<=Wg w t/\Wg w t<=2/m:=by
  intro t ht;obtain⟨⟨a,b,c⟩,hp,rfl⟩:=QT.mp ht;rw[Z1 hsym hirr _ hp];exact⟨(hw a b c).1,(hw a b c).2.1⟩
 have hsum: ∀x y,D.Adj x y-> ∑t∈(Ze w).filter (λ t=>x∈t/\y∈t),Wg w t=1:=by
  intro x y hxy;rcases x with u | c<;>rcases y with v | d
  · have h:E0 u v:=hxy
    rw[Wr hsym hirr (hE u v h).2];exact hsE u v h
  · have h:C0 u d:=hxy
    rw[Zn hsym hirr];exact hsC u d h
  · have h:C0 v c:=hxy
    have:(Ze w).filter (λ t=>(Sum.inr c:V⊕Fin Δ)∈t/\(Sum.inl v:V⊕Fin Δ)∈t)=
      (Ze w).filter (λ t=>(Sum.inl v:V⊕Fin Δ)∈t/\(Sum.inr c:V⊕Fin Δ)∈t):=by
     apply Finset.filter_congr;intro t _;exact and_comm
    rw[this,Zn hsym hirr];exact hsC v c h
  ·exact absurd hxy (by simp[hD,Z3])
 obtain⟨𝒮,hsub,hdisj,hleft,hwin⟩:=T9G.t9_windowG (D:=D) m ((V⊕Fin Δ)×(V⊕Fin Δ))
  Prod.fst (λ j=>Wn j.1 j.2) Dw (Ze w) (Wg w) hm hcard' hDw (λ j=>hWn j.1 j.2) htri QF hsum
 refine⟨𝒮, ?_,hdisj, ?_, ?_,λ a z=>hwin (a,z)⟩
 · intro s hs
   obtain⟨⟨a,b,c⟩,hp,rfl⟩:=QT.mp (hsub hs)
   obtain⟨h1,h2,h3⟩:=(hw a b c).2.2.2 hp
   exact⟨a,b,c,h1,h2,h3,rfl⟩
 · intro v
   have h:=hleft (Sum.inl v)
   have heq:{y:V⊕Fin Δ | D.Adj (Sum.inl v) y/\ ∀s∈𝒮,¬((Sum.inl v:V⊕Fin Δ)∈s/\y∈s)}=
     (Sum.inl '' {y | E0 v y/\ ¬TE 𝒮 v y})∪(Sum.inr '' {c | C0 v c/\ ¬TC 𝒮 v c}):=by
    ext y
    rcases y with y | c
    · constructor
      · rintro⟨hadj,hno⟩
        left
        refine⟨y,⟨hadj, ?_⟩,rfl⟩
        rintro⟨_,t,ht,h1,h2⟩
        exact hno t ht ⟨h1,h2⟩
      · rintro(⟨y',⟨h1,h2⟩,h3⟩ | ⟨c,_,h⟩)
        · cases Sum.inl.inj h3
          exact⟨h1,λ s hs hh=>h2 ⟨(hE v _ h1).2,s,hs,hh.1,hh.2⟩⟩
        ·exact absurd h (by simp)
    · constructor
      · rintro⟨hadj,hno⟩
        right
        refine⟨c,⟨hadj, ?_⟩,rfl⟩
        rintro⟨t,ht,h1,h2⟩
        exact hno t ht ⟨h1,h2⟩
      · rintro(⟨y',_,h⟩ | ⟨c',⟨h1,h2⟩,h3⟩)
        ·exact absurd h (by simp)
        · cases Sum.inr.inj h3
          exact⟨h1,λ s hs hh=>h2 ⟨s,hs,hh.1,hh.2⟩⟩
   rw[heq,Set.ncard_union_eq,Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective] at h
   ·exact_mod_cast h
   · rw[Set.disjoint_left]
     rintro x ⟨y,_,rfl⟩ ⟨c,_,h⟩
     exact absurd h (by simp)
 · intro c
   have h:=hleft (Sum.inr c)
   have heq:{y:V⊕Fin Δ | D.Adj (Sum.inr c) y/\ ∀s∈𝒮,¬((Sum.inr c:V⊕Fin Δ)∈s/\y∈s)}=
     Sum.inl '' {v | C0 v c/\ ¬TC 𝒮 v c}:=by
    ext y
    rcases y with v | d
    · constructor
      · rintro⟨hadj,hno⟩
        refine⟨v,⟨hadj, ?_⟩,rfl⟩
        rintro⟨t,ht,h1,h2⟩
        exact hno t ht ⟨h2,h1⟩
      · rintro⟨v',⟨h1,h2⟩,h3⟩
        cases Sum.inl.inj h3
        exact⟨h1,λ s hs hh=>h2 ⟨s,hs,hh.2,hh.1⟩⟩
    · constructor
      ·rintro⟨hadj,_⟩;exact absurd hadj (by simp[hD,Z3])
      ·rintro⟨v',_,h⟩;exact absurd h (by simp)
   rw[heq,Set.ncard_image_of_injective _ Sum.inl_injective] at h
   exact_mod_cast h
end QeL
end Qj
end Qa.Qb.Qe
end
section
namespace Qa.Qb.Qe
open Finset
namespace Qj
section Qd8
open Cut
noncomputable def pH (K:ℝ) (Δ:ℕ):ℝ:=K/640*pE Δ
noncomputable def Zr (K:ℝ) (Δ:ℕ):ℝ:=4*pH K Δ*Δ
noncomputable def WV (K:ℝ) (Δ:ℕ):ℝ:=201/200*pH K Δ*Δ
noncomputable def JK (K δ γ:ℝ) (Δ:ℕ):ℝ:=
 (1-2*δ-γ)*Δ*pH K Δ^2*(1-34*pH K Δ)-1/1000*pH K Δ^2*Δ
lemma WG {K:ℝ} {Δ:ℕ} (hx:0<=Real.log Δ) (hΔ:0<Δ):
  pH K Δ^2*Δ=K^2*Real.log Δ^3:=by
 have e:=JT hx hΔ
 unfold pH
 have:(K/640*pE Δ)^2*Δ=K^2/409600*(pE Δ^2*Δ):=by ring
 rw[this,e];ring
end Qd8
end Qj
end Qa.Qb.Qe
end
section
namespace Qa.Qb.Cut
open Finset
open Qe.Qj (Q4 Wo Dg)
def PalCD (N:ℕ) (δ τ γ s:ℝ) (V:Type) [Fintype V] [DecidableEq V] (H:SimpleGraph V)
  [DecidableRel H.Adj] (Δ:ℕ) (P:V->Finset (Fin Δ)) (Qc:Bool) (side:V->Bool):Prop:=
  2^N<=Δ->(Fintype.card V:ℝ)<3*Δ->(Fintype.card V:ℝ)<=2*Δ+2->
  (Qc-> ∀u v,H.Adj u v->side u≠side v)->
  Q5 H Qc side Δ τ->
  ((Ql Qc side).card:ℝ)<=s*Δ->
  (∀v,(P v).card=H.degree v/\(Δ:ℝ)<=(P v).card+δ*Δ)->
  (∀c,if Qc then{v | side v/\c∈P v}.ncard={v | side v=false/\c∈P v}.ncard/\
    ({v | side v/\c∉P v}.ncard:ℝ)<=γ*Δ/\
    ({v | side v=false/\c∉P v}.ncard:ℝ)<=γ*Δ
   else Even {v | c∈P v}.ncard/\({v | c∉P v}.ncard:ℝ)<=γ*Δ)->
  ∃f:V->V->Fin Δ,(∀u v,H.Adj u v->f u v=f v u)/\
   (∀u v w,H.Adj u v->H.Adj u w->f u v=f u w->v=w)/\
   ∀v c,c∈P v↔ ∃w,H.Adj v w/\f v w=c
open Classical in
def QaX (N:ℕ) (δ τ γ s:ℝ) (gD g0 θ gW nA:ℕ->ℝ):Prop:=
 ∀(V:Type) [Fintype V] [DecidableEq V] (H:SimpleGraph V) [DecidableRel H.Adj] (Δ:ℕ)
  (P:V->Finset (Fin Δ)) (Qc:Bool) (side:V->Bool),
  2^N<=Δ->(Fintype.card V:ℝ)<3*Δ->(Fintype.card V:ℝ)<=2*Δ+2->
  (Qc-> ∀u v,H.Adj u v->side u≠side v)->
  Q5 H Qc side Δ τ->((Ql Qc side).card:ℝ)<=s*Δ->
  Q4 Qc side H.Adj (λ v c=>c∈P v)->
  (∀v,(P v).card=H.degree v/\(Δ:ℝ)<=(P v).card+δ*Δ)->
  (∀c,(({v | (Qc->side v)/\c∉P v}.ncard:ℕ):ℝ)<=γ*Δ/\
   (({v | (Qc->side v=false)/\c∉P v}.ncard:ℕ):ℝ)<=γ*Δ)->
  ∀κ:ℝ,0<κ->
  ((κ*(s*Δ/2)<=τ*(Δ:ℝ)^2/\κ+Δ/4<=(1-δ)*Δ)\/κ+s*Δ/4<=(1-δ)*Δ)->
  0<=δ->δ<=4/25->3*(γ*Δ)<κ->2*(γ*Δ)<=(1-2*δ)*(κ-3*(γ*Δ))->
  κ-γ*Δ<=2*(1-2*δ)*(κ-3*(γ*Δ))->
  ∃(De:V->V->Prop) (Dc:V->Fin Δ->Prop) (De0:V->V->Prop) (Dc0:V->Fin Δ->Prop),
  (∀u v,De u v->De v u/\H.Adj u v)/\(∀v c,Dc v c->c∈P v)/\Wo De Dc/\
  Dg De Dc (gD Δ)/\
  (∀u v,De0 u v->De0 v u/\De u v)/\(∀v c,Dc0 v c->Dc v c)/\Dg De0 Dc0 (g0 Δ)/\
  (∀u v,H.Adj u v->θ Δ<={c | Dc0 u c/\Dc0 v c}.ncard)/\
  (∀v c,c∈P v->θ Δ<={u | De0 v u/\Dc0 u c}.ncard)/\
  arcs De Dc<=nA Δ/\
  ∀a z,(((univ.filter λ b=>Qe.Qj.PD De0 Dc0 s(b,z)/\T10.Qz H P a b z):
   Finset (V⊕Fin Δ)).card:ℝ)<=gW Δ
end Qa.Qb.Cut
namespace Qa.Qb.Qe
open Finset
namespace Qj
section Qdl
open Cut
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V] {Δ : ℕ}
set_option maxHeartbeats 0 in
theorem QaN (N:ℕ) (δ τ γ s:ℝ) (gD g0 θ gW nA rV rC rT:ℕ->ℝ)
  (hR:QaX N δ τ γ s gD g0 θ gW nA) (hT:Qai)
  (QD:0<=δ) (hrC: ∀Δ:ℕ,2^N<=Δ->0<=rC Δ) (hrT: ∀Δ:ℕ,2^N<=Δ->0<=rT Δ)
  (hnum: ∀Δ:ℕ,2^N<=Δ-> ∃κ,QdZ Δ δ τ γ s (gD Δ) (gW Δ) (θ Δ) (rV Δ) (rC Δ) (rT Δ) κ)
  (V:Type) [Fintype V] [DecidableEq V] (H:SimpleGraph V) [DecidableRel H.Adj] (Δ:ℕ)
  (P:V->Finset (Fin Δ)) (Qc:Bool) (side:V->Bool)
  (hA:AbsC N δ τ γ s gD nA rV rC rT V H Δ P Qc side):
  PalCD N δ τ γ s V H Δ P Qc side:=by
 intro hN hV3 hV2 hbip hcut hW hprop hcol
 classical
 obtain⟨κ,hK⟩:=hnum Δ hN
 have hΔ80:(2:ℝ)^80<=Δ:=by exact_mod_cast hK.QcJ
 have hΔR:(0:ℝ)<Δ:=lt_of_lt_of_le (by positivity) hΔ80
 have hΔpos:0<Δ:=by exact_mod_cast hΔR
 set gd:=gD Δ with hgd
 set rv:=rV Δ with hrv
 set rc:=rC Δ with hrc
 set rt:=rT Δ with hrt
 obtain⟨hBal,hmiss⟩:=Qab H P Qc side (γ*Δ) (λ v=>(hprop v).1) hcol
 have hrc0:=hrC Δ hN
 have hrt0:=hrT Δ hN
 have hΔR':(0:ℝ)<Δ:=lt_of_lt_of_le (by positivity) (show (2:ℝ)^80<=Δ by exact_mod_cast hK.QcJ)
 have hgr:0<=(gd+rv)/2/Δ:=div_nonneg (by linarith[hK.gD0,hK.rV0]) hΔR'.le
 have hδδ1:δ<=δ+(gd+rv)/2/Δ:=by linarith
 have hγr:γ*Δ<=γ*Δ+gd+rc:=by linarith[hK.gD0]
 have ht1:17/25<=1-2*(δ+(gd+rv)/2/Δ):=by linarith[hK.ZF]
 have hk3:0<=κ-3*(γ*Δ+gd+rc):=by linarith[hK.h3r]
 have hexpR:(κ*(s*Δ/2)<=τ*(Δ:ℝ)^2/\κ+Δ/4<=(1-δ)*Δ)\/
   κ+s*Δ/4<=(1-δ)*Δ:=by
  rcases hK.ZS with⟨h1,h2⟩ | h
  · left;constructor
    ·nlinarith[hK.gD0]
    ·linarith[hK.gD0,hK.rV0]
  ·right;linarith[hK.gD0,hK.rV0]
 have hmvR:2*(γ*Δ)<=(1-2*δ)*(κ-3*(γ*Δ)):=by
  have:=hK.Q7
  have e1:(1-2*(δ+(gd+rv)/2/Δ))*(κ-3*(γ*Δ+gd+rc))<=
    (1-2*δ)*(κ-3*(γ*Δ)):=
   mul_le_mul (by linarith) (by linarith) hk3 (by linarith)
  linarith
 have hupR:κ-γ*Δ<=2*(1-2*δ)*(κ-3*(γ*Δ)):=by
  have:=hK.Zo
  have e1:2*(1-2*(δ+(gd+rv)/2/Δ))*(κ-3*(γ*Δ))<=
    2*(1-2*δ)*(κ-3*(γ*Δ)):=
   mul_le_mul_of_nonneg_right (by linarith) (by linarith[hK.h3r])
  have e2:2*(1-2*(δ+(gd+rv)/2/Δ))*(κ-3*(γ*Δ+gd+rc))-(κ-(γ*Δ+gd+rc))
     <=2*(1-2*(δ+(gd+rv)/2/Δ))*(κ-3*(γ*Δ))-(κ-γ*Δ):=by
   nlinarith
  linarith
 obtain⟨De,Dc,De0,Dc0,hDe,hDc,hDec,hDg,hDe0,hDc0,hDg0,hcov1,hcov2,hArc,hWR⟩:=
  hR V H Δ P Qc side hN hV3 hV2 hbip hcut hW hBal hprop hmiss κ hK.QJ hexpR QD
   (by linarith[hK.ZF]) (by linarith[hK.h3r]) hmvR hupR
 obtain⟨Re,Rc,hRe,hRc,hBalR,hRdV,hRdC,hRtot,habs⟩:=
  hA hN hV3 hbip hcut hW hBal hprop hmiss De Dc hDe hDc hDg
   (WH H hDec hDe hbip) hArc
 set E0:V->V->Prop:=λ u v=>H.Adj u v/\ ¬De u v/\ ¬Re u v with hE0def
 have hE0s: ∀u v,E0 u v->E0 v u:=by
  intro u v h;exact⟨h.1.symm,λ h'=>h.2.1 (hDe v u h').1,λ h'=>h.2.2 (hRe v u h').1⟩
 have hE0i: ∀u,¬E0 u u:=λ u h=>H.loopless.irrefl _ h.1
 set H0:SimpleGraph V:=SimpleGraph.fromRel E0 with hH0def
 have hH0: ∀u v,H0.Adj u v↔E0 u v:=QbQ E0 hE0s hE0i
 set P0:V->Finset (Fin Δ):=λ v=>(P v).filter (λ c=> ¬Dc v c/\ ¬Rc v c) with hP0def
 have hsub: ∀u v,H0.Adj u v->H.Adj u v:=λ u v h=>((hH0 u v).mp h).1
 set δ0:ℝ:=(gd+rv)/2 with hδ0def
 have hBalD':Q4 Qc side De Dc:=WH H hDec hDe hbip
 have hDh: ∀v,((univ.filter λ y=>De v y).card:ℝ)<=gd/2/\
   ((univ.filter λ c=>Dc v c).card:ℝ)<=gd/2:=by
  intro v
  have d1:=hDg.1 v
  have e:=hBalD'.1 v
  rw[T2.Qf,T2.Qf] at d1 e
  have e':((univ.filter λ y=>De v y).card:ℝ)=(univ.filter λ c=>Dc v c).card:=by
   exact_mod_cast e
  constructor<;>linarith
 have hRh: ∀v,((univ.filter λ y=>Re v y).card:ℝ)<=rv/2/\
   ((univ.filter λ c=>Rc v c).card:ℝ)<=rv/2:=by
  intro v
  have d1:=hRdV v
  have e:=hBalR.1 v
  rw[T2.Qf,T2.Qf] at d1 e
  have e':((univ.filter λ y=>Re v y).card:ℝ)=(univ.filter λ c=>Rc v c).card:=by
   exact_mod_cast e
  constructor<;>linarith
 have hDdel: ∀x,((univ.filter λ y=>H.Adj x y/\ ¬H0.Adj x y).card:ℝ)<=δ0:=by
  intro x
  have hsubset:(univ.filter λ y=>H.Adj x y/\ ¬H0.Adj x y)⊆
    (univ.filter λ y=>De x y)∪(univ.filter λ y=>Re x y):=by
   intro y hy
   simp only[mem_filter,mem_univ,true_and,mem_union] at hy⊢
   obtain⟨h1,h2⟩:=hy
   rw[hH0] at h2
   by_contra hcon
   push Not at hcon
   exact h2 ⟨h1,hcon.1,hcon.2⟩
  have c1:=(Finset.card_le_card hsubset).trans (Finset.card_union_le _ _);have d1:=(hDh x).1;have d2:=(hRh x).1
  have e1:(((univ.filter λ y=>H.Adj x y/\ ¬H0.Adj x y).card:ℕ):ℝ)<=
    (univ.filter λ y=>De x y).card+(univ.filter λ y=>Re x y).card:=by exact_mod_cast c1
  rw[hδ0def];linarith
 have hDtot:(((univ.filter λ p:V×V=>De p.1 p.2).card:ℕ):ℝ)<=3*Δ*gd:=by
  have h1:(univ.filter λ p:V×V=>De p.1 p.2).card= ∑v,(univ.filter λ w=>De v w).card:=by
   rw[Finset.card_filter,Fintype.sum_prod_type];refine sum_congr rfl λ v _=> ?_;rw[Finset.card_filter]
  have h2: ∀v,((univ.filter λ w=>De v w).card:ℝ)<=gd:=by
   intro v;have d1:=hDg.1 v;rw[T2.Qf,T2.Qf] at d1;have:(0:ℝ)<=(univ.filter λ c=>Dc v c).card:=Nat.cast_nonneg _;linarith
  rw[h1];push_cast
  calc∑v,((univ.filter λ w=>De v w).card:ℝ)<= ∑_v:V,gd:=sum_le_sum λ v _=>h2 v
   _=Fintype.card V*gd:=by simp
   _<=3*Δ*gd:=mul_le_mul_of_nonneg_right hV3.le hK.gD0
 have hRtot':(((univ.filter λ p:V×V=>Re p.1 p.2).card:ℕ):ℝ)<=rt:=by
  have:=hRtot;rw[T2.Qf] at this;exact this
 have hdtot:(((univ.filter λ p:V×V=>H.Adj p.1 p.2/\ ¬H0.Adj p.1 p.2).card:ℕ):ℝ)<=
   3*Δ*gd+rt:=by
  have hs:(univ.filter λ p:V×V=>H.Adj p.1 p.2/\ ¬H0.Adj p.1 p.2)⊆
    (univ.filter λ p:V×V=>De p.1 p.2)∪(univ.filter λ p:V×V=>Re p.1 p.2):=by
   intro p hp
   simp only[mem_filter,mem_univ,true_and,mem_union] at hp⊢
   obtain⟨h1,h2⟩:=hp
   rw[hH0] at h2
   by_contra hcon
   push Not at hcon
   exact h2 ⟨h1,hcon.1,hcon.2⟩
  have c1:=(Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have c2:(((univ.filter λ p:V×V=>H.Adj p.1 p.2/\ ¬H0.Adj p.1 p.2).card:ℕ):ℝ)<=
    ((univ.filter λ p:V×V=>De p.1 p.2).card:ℕ)+
    ((univ.filter λ p:V×V=>Re p.1 p.2).card:ℕ):=by exact_mod_cast c1
  linarith
 have hmin0: ∀v,(1-δ)*Δ-δ0<=H0.degree v:=by
  intro v
  have h1:(1-δ)*Δ<=H.degree v:=by
   have:=(hprop v).2;have e:((P v).card:ℝ)=H.degree v:=by exact_mod_cast(hprop v).1
   linarith
  have h2:=hDdel v
  have hs:univ.filter (H.Adj v)⊆univ.filter (H0.Adj v)∪
    univ.filter (λ y=>H.Adj v y/\ ¬H0.Adj v y):=by
   intro y hy
   simp only[mem_filter,mem_univ,true_and,mem_union] at hy⊢
   by_cases h:H0.Adj v y
   ·exact Or.inl h
   ·exact Or.inr ⟨hy,h⟩
  have c1:=(card_le_card hs).trans (card_union_le _ _)
  have e1: #(univ.filter (H.Adj v))=H.degree v:=by
   rw[<-SimpleGraph.card_neighborFinset_eq_degree];congr 1;ext;simp
  have e2: #(univ.filter (H0.Adj v))=H0.degree v:=by
   rw[<-SimpleGraph.card_neighborFinset_eq_degree];congr 1;ext;simp
  rw[e1,e2] at c1
  have c2:(H.degree v:ℝ)<=H0.degree v+ #{y | H.Adj v y/\ ¬H0.Adj v y}:=by
   exact_mod_cast c1
  linarith
 have hbip0':Qc=true-> ∀u v,H0.Adj u v->side u≠side v:=
  λ hb u v h=>hbip hb u v (hsub u v h)
 have hExp0:Zs H0 Qc side κ:=by
  rcases hK.ZS with⟨QO,hb2⟩ | ha
  · exact Qae H H0 Qc side hbip hsub (Δ:ℝ) τ s κ ((1-δ)*Δ-δ0) (3*Δ*gd+rt)
     hK.QJ.le hW hcut hmin0 hdtot QO (by rw[hδ0def];linarith)
  · exact JL H0 Qc side hbip0' (Δ:ℝ) s κ ((1-δ)*Δ-δ0) hK.QJ.le hW hmin0
     (by rw[hδ0def];linarith)
 have hmemP0: ∀v c,c∈P0 v↔c∈P v/\ ¬Dc v c/\ ¬Rc v c:=by
  intro v c;simp only[hP0def,mem_filter]
 have hDcard: ∀v,((univ.filter λ c=>Dc v c).card:ℝ)<=gd/2:=λ v=>(hDh v).2
 have hRcard: ∀v,((univ.filter λ c=>Rc v c).card:ℝ)<=rv/2:=λ v=>(hRh v).2
 have hP0card: ∀v,((P v).card:ℝ)<=(P0 v).card+δ0:=by
  intro v
  have hs:P v⊆(P0 v∪univ.filter (λ c=>Dc v c))∪univ.filter (λ c=>Rc v c):=by
   intro c hc;simp only[mem_union,mem_filter,mem_univ,true_and,hmemP0];by_cases h1:Dc v c
   ·exact Or.inl (Or.inr h1)
   · by_cases h2:Rc v c
     ·exact Or.inr h2
     ·exact Or.inl (Or.inl ⟨hc,h1,h2⟩)
  have c1:=(Finset.card_le_card hs).trans ((Finset.card_union_le _ _).trans
   (add_le_add (Finset.card_union_le _ _) le_rfl))
  have c2:((P v).card:ℝ)<=(P0 v).card+(univ.filter λ c=>Dc v c).card+
    (univ.filter λ c=>Rc v c).card:=by exact_mod_cast c1
  have:=hDcard v;have:=hRcard v;rw[hδ0def];linarith
 set δ1:ℝ:=δ+(gd+rv)/2/Δ with hδ1def
 have hΔ0: ∀v,(Δ:ℝ)<=(P0 v).card+δ1*Δ:=by
  intro v;have h1:=(hprop v).2;have h2:=hP0card v;have e:δ1*Δ=δ*Δ+δ0:=by rw[hδ1def,hδ0def];field_simp
  linarith
 set r:ℝ:=γ*Δ+gd+rc with hrdef
 have hmissgen: ∀(q:V->Prop) (c:Fin Δ),(({v | q v/\c∉P v}.ncard:ℕ):ℝ)<=γ*Δ->
   (({v | q v/\c∉P0 v}.ncard:ℕ):ℝ)<=r:=by
  intro q c hq
  have hs:{v | q v/\c∉P0 v}⊆({v | q v/\c∉P v}∪{v | Dc v c})∪{v | Rc v c}:=by
   intro v hv;simp only[Set.mem_setOf_eq,Set.mem_union] at hv⊢;obtain⟨h1,h2⟩:=hv;rw[hmemP0] at h2;by_cases hd:Dc v c
   ·exact Or.inl (Or.inr hd)
   · by_cases hr:Rc v c
     ·exact Or.inr hr
     ·exact Or.inl (Or.inl ⟨h1,λ hc=>h2 ⟨hc,hd,hr⟩⟩)
  have c1:=(Set.ncard_le_ncard hs (Set.toFinite _)).trans
   ((Set.ncard_union_le _ _).trans (add_le_add (Set.ncard_union_le _ _) le_rfl))
  have c2:(({v | q v/\c∉P0 v}.ncard:ℕ):ℝ)<=({v | q v/\c∉P v}.ncard:ℕ)+
    ({v | Dc v c}.ncard:ℕ)+({v | Rc v c}.ncard:ℕ):=by exact_mod_cast c1
  have d1:=hDg.2 c
  have d2:=hRdC c
  rw[hrdef]
  linarith only[c2,hq,d1,d2]
 have hmiss0: ∀c,(({v | (Qc->side v)/\c∉P0 v}.ncard:ℕ):ℝ)<=r/\
   (({v | (Qc->side v=false)/\c∉P0 v}.ncard:ℕ):ℝ)<=r:=
  λ c=>⟨hmissgen _ c (hmiss c).1,hmissgen _ c (hmiss c).2⟩
 have hBalD:Q4 Qc side De Dc:=WH H hDec hDe hbip
 have hBal0:Q4 Qc side H0.Adj (λ v c=>c∈P0 v):=by
  have e1:H.Adj=λ u v=>De u v\/(λ u v=>Re u v\/H0.Adj u v) u v:=by
   funext u v;apply propext;constructor
   · intro h
     by_cases hd:De u v
     ·exact Or.inl hd
     by_cases hr:Re u v
     ·exact Or.inr (Or.inl hr)
     ·exact Or.inr (Or.inr ((hH0 u v).mpr ⟨h,hd,hr⟩))
   · rintro(h | h | h)
     ·exact(hDe u v h).2
     ·exact(hRe u v h).2.1
     ·exact hsub u v h
  have e2:(λ v c=>c∈P v)=λ v c=>Dc v c\/(λ v c=>Rc v c\/c∈P0 v) v c:=by
   funext v c;apply propext;constructor
   · intro h
     by_cases hd:Dc v c
     ·exact Or.inl hd
     by_cases hr:Rc v c
     ·exact Or.inr (Or.inl hr)
     ·exact Or.inr (Or.inr ((hmemP0 v c).mpr ⟨h,hd,hr⟩))
   · rintro(h | h | h)
     ·exact hDc _ _ h
     ·exact(hRc _ _ h).1
     ·exact((hmemP0 v c).mp h).1
  have hB:=hBal;rw[e1,e2] at hB
  have hB1:=WL hB hBalD
   (λ u v hh=>by
    rcases hh.2 with h | h
    ·exact(hRe u v h).2.2 hh.1
    ·exact((hH0 u v).mp h).2.1 hh.1)
   (λ v c hh=>by
    rcases hh.2 with h | h
    ·exact(hRc v c h).2 hh.1
    ·exact((hmemP0 v c).mp h).2.1 hh.1)
  exact WL hB1 hBalR
   (λ u v hh=>((hH0 u v).mp hh.2).2.2 hh.1)
   (λ v c hh=>((hmemP0 v c).mp hh.2).2.2 hh.1)
 have hbip0:Qc=true-> ∀u v,H0.Adj u v->side u≠side v:=
  λ hb u v h=>hbip hb u v (hsub u v h)
 obtain⟨w,hw1,hw2,hw3⟩:=hT δ1 κ r hK.Zh hK.ZF hK.QJ hK.h3r hK.Q7 hK.Zo V H0 Δ P0 Qc side
  hbip0 hExp0 hBal0 hΔ0 hmiss0
 have hcardN:Fintype.card V+Δ<=4*Δ:=by
  have:(Fintype.card V:ℝ)+Δ<=4*Δ:=by linarith
  exact_mod_cast this
 obtain⟨𝒮,hS,hSd,hlef,hlefc,hwin⟩:=Qc9 Δ hK.QcJ H0.Adj (λ v c=>c∈P0 v)
  (λ u v h=>⟨h.symm,h.ne⟩) w hw1 hw2 hw3 hcardN
  (λ a z=>univ.filter λ b=>PD De0 Dc0 s(b,z)/\T10.Qz H P a b z)
  (gW Δ) hK.g00 hWR
 let Je:V->V->Prop:=λ u v=>H0.Adj u v/\ ¬TE 𝒮 u v
 let Jc:V->Fin Δ->Prop:=λ v c=>c∈P0 v/\ ¬TC 𝒮 v c
 have hmemJ: ∀s∈𝒮,∃a b c,H0.Adj a b/\c∈P0 a/\c∈P0 b/\s={Sum.inl a,Sum.inl b,Sum.inr c}:=hS
 have hTE: ∀u v,TE 𝒮 u v->H0.Adj u v:=
  λ u v h=>Qay (R:=H0.Adj) (λ a b hab=>hab.symm)
   (λ s hs=>by obtain⟨a,b,c,h1,-,-,h4⟩:=hmemJ s hs;exact⟨a,b,c,h1,h4⟩) h
 have hTC: ∀v c,TC 𝒮 v c->c∈P0 v:=
  λ v c h=>J9 (C:=λ v c=>c∈P0 v)
   (λ s hs=>by obtain⟨a,b,c,-,h2,h3,h4⟩:=hmemJ s hs;exact⟨a,b,c,h2,h3,h4⟩) h
 have hcov1': ∀u v,Je u v->θ Δ<=({c | Dc0 u c/\Dc0 v c}.ncard:ℕ):=
  λ u v h=>hcov1 u v (hsub u v h.1)
 have hcov2': ∀v c,Jc v c->θ Δ<=({u | De0 v u/\Dc0 u c}.ncard:ℕ):=
  λ v c h=>hcov2 v c ((hmemP0 v c).mp h.1).1
 have hJe: ∀u v,Je u v->Je v u/\H.Adj u v:=
  λ u v h=>⟨⟨h.1.symm,λ h'=>h.2 (Zw h')⟩,hsub u v h.1⟩
 have hJc: ∀v c,Jc v c->c∈P v:=λ v c h=>((hmemP0 v c).mp h.1).1
 have hJDe0: ∀u v,¬(Je u v/\De0 u v):=
  λ u v h=>((hH0 u v).mp h.1.1).2.1 (hDe0 u v h.2).2
 have hJDc0: ∀v c,¬(Jc v c/\Dc0 v c):=
  λ v c h=>((hmemP0 v c).mp h.1.1).2.1 (hDc0 v c h.2)
 have hDe0H: ∀u v,De0 u v->De0 v u/\H.Adj u v:=
  λ u v h=>⟨(hDe0 u v h).1,(hDe u v (hDe0 u v h).2).2⟩
 have hDc0P: ∀v c,Dc0 v c->c∈P v:=λ v c h=>hDc v c (hDc0 v c h)
 have hκw:(Fintype.card ((V⊕Fin Δ)×(V⊕Fin Δ)):ℝ)<=16*(Δ:ℝ)^2:=by
  rw[Fintype.card_prod,Fintype.card_sum,Fintype.card_fin];have:((Fintype.card V+Δ:ℕ):ℝ)<=4*Δ:=by exact_mod_cast hcardN
  push_cast at this⊢;nlinarith[Nat.cast_nonneg (α:=ℝ) (Fintype.card V+Δ)]
 have hwin': ∀a z:V⊕Fin Δ,((Wd H P De0 Dc0 (ZB Je Jc) a z).card:ℝ)<=
   T9G.WbG (Δ:ℝ) (gW Δ) (16*(Δ:ℝ)^2):=
  λ a z=>(QcB H P H0.Adj (λ v c=>c∈P0 v) (λ u v h=>⟨h.symm,h.ne⟩) De0 Dc0 𝒮 a z).trans
   ((hwin a z).trans (Qbh _ _ (Nat.cast_nonneg _) hκw))
 obtain⟨𝒦,hK𝒦,hKd,hKJe,hKJc,hKE,hKC⟩:=W4 H P De0 Dc0 Je Jc hDe0H hDc0P hJe hJc
  hJDe0 hJDc0 (θ Δ) (T9G.WbG (Δ:ℝ) (gW Δ) (16*(Δ:ℝ)^2)) hK.Qo hwin' hcov1' hcov2' hK.QcN
 have hSt: ∀s∈𝒮,QH H P s:=by
  intro s hs;obtain⟨a,b,c,h1,h2,h3,h4⟩:=hmemJ s hs;exact⟨a,b,c,hsub a b h1,((hmemP0 a c).mp h2).1,((hmemP0 b c).mp h3).1,h4⟩
 obtain⟨f,hf1,hf2,hf3⟩:=glue H P Qc side hbip hΔpos hBal De Dc Re Rc hDe hDc hRe hRc hBalR habs
  𝒮 𝒦 hSt hSd hK𝒦 hKd
  (λ u v h=>((hH0 u v).mp (hTE u v h)).elim (λ h1 h2=>⟨h1,h2.1,h2.2⟩))
  (λ v c h=>((hmemP0 v c).mp (hTC v c h)).elim (λ h1 h2=>⟨h1,h2.1,h2.2⟩))
  (λ u v h1 h2 h3 h4=>hKJe u v ⟨(hH0 u v).mpr ⟨h1,h2,h3⟩,h4⟩)
  (λ v c h1 h2 h3 h4=>hKJc v c ⟨(hmemP0 v c).mpr ⟨h1,h2,h3⟩,h4⟩)
  (λ u v h=>(hKE u v h).elim
   (λ hj=>Or.inl ⟨((hH0 u v).mp hj.1).1,((hH0 u v).mp hj.1).2.1,((hH0 u v).mp hj.1).2.2,hj.2⟩)
   (λ h0=>Or.inr (hDe0 u v h0).2))
  (λ v c h=>(hKC v c h).elim
   (λ hj=>Or.inl ⟨((hmemP0 v c).mp hj.1).1,((hmemP0 v c).mp hj.1).2.1,((hmemP0 v c).mp hj.1).2.2,hj.2⟩)
   (λ h0=>Or.inr (hDc0 v c h0)))
 exact⟨f,hf1,hf2,hf3⟩
def Qao (Δ:ℕ) (δ γ gD θ gW nA:ℝ):Prop:=
 ∃p ε:ℝ,0<p/\p<=1/1000/\0<ε/\ε<=1/\(64:ℝ)<=Δ/\0<=γ/\
  10^6*Real.log (32*(Δ:ℝ)^2)<=p*Δ/\
  17/2*Real.log (32*(Δ:ℝ)^2)<=ε^2*p^2*Δ/\
  4*p*Δ<=gD/\201/200*p*Δ<=gW/\
  θ<=(1-2*δ-γ)*Δ*p^2*(1-34*p)-ε*p^2*Δ/\
  4/3*(p*(3/2*(2*Δ+2)*Δ)+p*(Δ:ℝ)^2/100)<=nA
set_option maxHeartbeats 4000000 in
theorem Qbg (N:ℕ) (δ τ γ s:ℝ) (gD θ gW nA:ℕ->ℝ) (hT:Qai)
  (hnum: ∀Δ:ℕ,2^N<=Δ->Qao Δ δ γ (gD Δ) (θ Δ) (gW Δ) (nA Δ)):
  QaX N δ τ γ s gD gD θ gW nA:=by
 intro V _ _ H _ Δ P Qc side hN hV3 hV2 hbip hcut hW hBal hprop hmiss κ QG ZS QD hδ4 h3 Q7 Zo
 obtain⟨p,ε,hp,hp1,hε,hε1,hΔ64,hγ,hpD,hε2,hgD,hgW,Qo,hnA⟩:=hnum Δ hN
 have hΔpos:0<Δ:=by
  have:(0:ℝ)<Δ:=by linarith
  exact_mod_cast this
 have hΔR:(0:ℝ)<=Δ:=Nat.cast_nonneg _
 have hPd: ∀v,(P v).card=H.degree v:=λ v=>(hprop v).1
 have hmin: ∀v,(1-δ)*Δ<=H.degree v:=by
  intro v;have h1:=(hprop v).2;have e:((P v).card:ℝ)=H.degree v:=by exact_mod_cast(hprop v).1
  linarith
 have hExp:Zs H Qc side κ:=by
  rcases ZS with⟨QO,hb2⟩ | ha
  · refine Qae H H Qc side hbip (λ u v h=>h) (Δ:ℝ) τ s κ ((1-δ)*Δ) 0 QG.le hW hcut
     hmin ?_ (by linarith) hb2
    have:(univ.filter λ p:V×V=>H.Adj p.1 p.2/\ ¬H.Adj p.1 p.2)=∅:=by
     rw[Finset.filter_eq_empty_iff];intro q _ hq;exact hq.2 hq.1
    rw[this];simp
  ·exact JL H Qc side hbip (Δ:ℝ) s κ ((1-δ)*Δ) QG.le hW hmin ha
 obtain⟨w,hw1,hw2,hw3⟩:=hT δ κ (γ*Δ) QD hδ4 QG h3 Q7 Zo V H Δ P Qc side hbip hExp hBal
  (λ v=>(hprop v).2) hmiss
 have hcolT: ∀c:Fin Δ,((univ.filter λ v=>(Qc=true->side v=true)/\c∉P v).card:ℝ)
    <=γ*Δ:=by
  intro c;have:=(hmiss c).1;rw[T2.Qf] at this;exact this
 have hcolF: ∀c:Fin Δ,((univ.filter λ v=>(Qc=true->side v=false)/\c∉P v).card:ℝ)
    <=γ*Δ:=by
  intro c;have:=(hmiss c).2;rw[T2.Qf] at this;exact this
 have hcol:=JE.JX H P Qc side (γ*Δ) hbip hcolT hcolF
 obtain⟨𝒬,hTri,hdisj,hDg,hwin,hc1,hc2,harc⟩:=ResH.resH_Gp H P δ γ QD hγ hΔ64 hV3
  (λ v=>by convert hPd v) (λ v=>(hprop v).2) hcol w (λ u v c=>(hw1 u v c)) hw2 hw3
  p ε hp hp1 hε hε1 hpD hε2
 have hshapeE: ∀s∈𝒬,∃a b c,H.Adj a b/\s={Sum.inl a,Sum.inl b,Sum.inr c}:=by
  intro s hs;obtain⟨a,b,c,h1,-,-,h4⟩:=hTri s hs;exact⟨a,b,c,h1,h4⟩
 have hshapeC: ∀s∈𝒬,∃a b c,c∈P a/\c∈P b/\s={Sum.inl a,Sum.inl b,Sum.inr c}:=by
  intro s hs;obtain⟨a,b,c,-,h2,h3,h4⟩:=hTri s hs;exact⟨a,b,c,h2,h3,h4⟩
 have hDgg:Dg (TE 𝒬) (TC 𝒬) (gD Δ):=
  ⟨λ v=>(hDg.1 v).trans hgD,λ c=>(hDg.2 c).trans hgD⟩
 refine⟨TE 𝒬,TC 𝒬,TE 𝒬,TC 𝒬,λ u v h=>⟨Zw h,Qay (R:=H.Adj)
  (λ a b hab=>hab.symm) hshapeE h⟩,λ v c h=>J9 (C:=λ v c=>c∈P v) hshapeC h,
  W9 H P hΔpos hTri hdisj,hDgg,λ u v h=>⟨Zw h,h⟩,λ v c h=>h,hDgg,
  λ u v huv=>(Qo.trans (hc1 u v huv)),λ v c hc=>(Qo.trans (hc2 v c hc)), ?_,
  λ a z=>(hwin a z).trans hgW⟩
 have hV:3/2*(Fintype.card V:ℝ)*Δ<=3/2*(2*Δ+2)*Δ:=by nlinarith
 have:p*(3/2*Fintype.card V*Δ)<=p*(3/2*(2*Δ+2)*Δ):=
  mul_le_mul_of_nonneg_left hV hp.le
 linarith
end Qdl
end Qj
end Qa.Qb.Qe
end
section
namespace Qa.Qb.Qe
open Finset
namespace Qj
section QdS
open Cut
noncomputable def Z5 (K:ℝ) (Δ:ℕ):ℝ:=
 4/3*(pH K Δ*(3/2*(2*Δ+2)*Δ)+pH K Δ*(Δ:ℝ)^2/100)
lemma Zi {Δ:ℕ} (hΔ:2^80<=Δ) {x₀:ℝ} (hx:x₀<=Real.log Δ) (hx1:1<=x₀):0<pE Δ:=by
 have hΔ0:0<Δ:=lt_of_lt_of_le (by positivity) hΔ
 have hΔr:(0:ℝ)<Δ:=by exact_mod_cast hΔ0
 have hx0:0<Real.log Δ:=by linarith
 unfold pE;have:0<Real.sqrt (Real.log Δ/Δ):=Real.sqrt_pos.mpr (div_pos hx0 hΔr);positivity
lemma Qah {K:ℝ} {Δ:ℕ} (hΔ:2^80<=Δ) {x₀:ℝ} (hx:x₀<=Real.log Δ) (hx1:1<=x₀)
  (hp:pE Δ<=1/2^26) (hK0:0<=K) (hK:K<=640):pH K Δ<=1/2^26:=by
 have h0:=(Zi hΔ hx hx1).le
 unfold pH
 have:K/640*pE Δ<=1*pE Δ:=mul_le_mul_of_nonneg_right (by rw[div_le_one (by norm_num)];exact hK) h0
 linarith
lemma Qa8 {Δ:ℕ} (hΔ:2^80<=Δ) {x₀:ℝ} (hx:x₀<=Real.log Δ) (hx1:1<=x₀)
  (hp:pE Δ<=1/2^26) {K κm δ γ:ℝ} (hK0:0<K) (hK640:K<=640)
  (QG:κm<=1-2*δ-γ) (hκm1:κm<=1):
  K^2*Real.log Δ^3*(κm-1/1000-34/2^26)<=JK K δ γ Δ:=by
 have hΔ0:0<Δ:=lt_of_lt_of_le (by positivity) hΔ
 set x:=Real.log (Δ:ℝ) with hxdef
 have hx0:0<=x:=by linarith
 have hp0:0<=pH K Δ:=by unfold pH;have:=(Zi hΔ hx hx1).le;positivity
 have hp1:=Qah hΔ hx hx1 hp hK0.le hK640
 have hsq:=WG (K:=K) hx0 hΔ0
 rw[<-hxdef] at hsq
 unfold JK
 have e:(1-2*δ-γ)*Δ*pH K Δ^2*(1-34*pH K Δ)-1/1000*pH K Δ^2*Δ=
   (pH K Δ^2*Δ)*((1-2*δ-γ)*(1-34*pH K Δ)-1/1000):=by ring
 rw[e,hsq]
 have h34:0<=1-34*pH K Δ:=by
  have:(34:ℝ)*(1/2^26)<=1:=by norm_num
  linarith
 have k1:κm*(1-34*pH K Δ)<=(1-2*δ-γ)*(1-34*pH K Δ):=
  mul_le_mul_of_nonneg_right QG h34
 have k2:κm-34/2^26<=κm*(1-34*pH K Δ):=by
  have:κm*(34*pH K Δ)<=34/2^26:=by
   have:κm*(34*pH K Δ)<=1*(34*(1/2^26)):=
    mul_le_mul hκm1 (by linarith) (by positivity) (by norm_num)
   linarith
  linarith
 have hK2:0<=K^2*x^3:=by positivity
 exact mul_le_mul_of_nonneg_left (by linarith) hK2
set_option maxHeartbeats 4000000 in
theorem Qdb {Δ:ℕ} (hΔ:2^80<=Δ) {x₀:ℝ} (hx:x₀<=Real.log Δ) (hx1:1<=x₀)
  (hp:pE Δ<=1/2^26) {K κm δ γ:ℝ} (hK0:0<K) (hK640:K<=640)
  (QG:κm<=1-2*δ-γ) (hκm0:0<=κm) (hκm1:κm<=1)
  (hnum:16*50*(1407/200*K)*(501/100*(1/49))+4800/x₀+16/x₀^2<=
   x₀*(K^2*(κm-1/1000-34/2^26)-
    16*50*(1407/200*K)*(4*(100/99)*(1/99)/2))):
  16*T9G.WbG (Δ:ℝ) (WV K Δ) (16*(Δ:ℝ)^2)<=JK K δ γ Δ:=by
 have hΔ0:0<Δ:=lt_of_lt_of_le (by positivity) hΔ
 have hΔr:(0:ℝ)<Δ:=by exact_mod_cast hΔ0
 have hΔbig:(2:ℝ)^80<=Δ:=by exact_mod_cast hΔ
 set x:=Real.log (Δ:ℝ) with hxdef
 have hx66:x₀<=x:=hx
 have hx0:0<=x:=by linarith
 have hx0p:0<x₀:=by linarith
 set s:=Real.sqrt (x/Δ) with hsdef
 have hs0:0<=s:=Real.sqrt_nonneg _
 have hs2:s^2=x/Δ:=Qdz hx0 hΔ0
 have hs2':s^2*Δ=x:=by rw[hs2];field_simp
 have haG:T9G.aG (Δ:ℝ)=7*s:=rfl
 have hDa:WV K Δ*T9G.aG (Δ:ℝ)=1407/200*K*x^2:=by
  rw[haG];unfold WV pH pE;rw[<-hxdef,<-hsdef]
  have:201/200*(K/640*(640*x*s))*Δ*(7*s)=1407/200*K*x*(s^2*Δ):=by
   ring
  rw[this,hs2'];ring
 have hΛ:T9G.ΛG (Δ:ℝ)<=x/2:=by
  unfold T9G.ΛG;rw[haG]
  have hspos:0<s:=by
   rw[hsdef];apply Real.sqrt_pos.mpr;exact div_pos (by linarith) hΔr
  have h1:1/(5*(7*s))<=Real.sqrt Δ:=by
   rw[div_le_iff₀ (by positivity)]
   have hsq:s*Real.sqrt Δ=Real.sqrt x:=by
    rw[hsdef,<-Real.sqrt_mul (by positivity)];congr 1;field_simp
   have hx1':(1:ℝ)<=Real.sqrt x:=by rw[Real.le_sqrt (by norm_num) hx0];linarith
   linarith
  have h2:=Real.log_le_log (by positivity) h1
  rw[Real.log_sqrt hΔr.le] at h2;exact h2
 have hA:Real.exp (1/50)-1<=1/49:=by
  have:=W7 (y:=1/50) (by norm_num);norm_num at this⊢;linarith
 have hB1:Real.exp (1/100)<=100/99:=by
  have:=W7 (y:=1/100) (by norm_num);norm_num at this⊢;linarith
 have hB2:Real.exp (1/100)-1<=1/99:=by linarith
 have hB0:0<=Real.exp (1/100)-1:=by
  have:=Real.add_one_le_exp (1/100:ℝ);linarith
 have hL:Real.log (4*(16*(Δ:ℝ)^2+1))<=3*x:=by
  have h1:4*(16*(Δ:ℝ)^2+1)<=(Δ:ℝ)^3:=by
   have:(65:ℝ)<=Δ:=le_trans (by norm_num) hΔbig
   linarith[mul_le_mul_of_nonneg_right this (sq_nonneg (Δ:ℝ)),mul_le_mul this this (by norm_num) (by linarith)]
  have h2:=Real.log_le_log (by positivity) h1
  rw[Real.log_pow] at h2;push_cast at h2;linarith
 set C:=50*(1407/200*K) with hC
 have hC0:0<=C:=by rw[hC];positivity
 have hW:T9G.WbG (Δ:ℝ) (WV K Δ) (16*(Δ:ℝ)^2)<=
   C*x^2*(501/100*(1/49)+4*(100/99)*(1/99)*(x/2))+100*(3*x)+1:=by
  unfold T9G.WbG
  have e:50*WV K Δ*T9G.aG (Δ:ℝ)=C*x^2:=by rw[mul_assoc,hDa,hC];ring
  rw[e]
  have hΛ0:0<=x/2:=by linarith
  have hpos:0<=C*x^2:=by positivity
  have k1:501/100*(Real.exp (1/50)-1)<=501/100*(1/49):=by linarith
  have k2:4*Real.exp (1/100)*(Real.exp (1/100)-1)*T9G.ΛG (Δ:ℝ)<=
    4*(100/99)*(1/99)*(x/2):=by
   have hE0:0<=4*Real.exp (1/100)*(Real.exp (1/100)-1):=by positivity
   have hE1:4*Real.exp (1/100)*(Real.exp (1/100)-1)<=4*(100/99)*(1/99):=by
    have:=mul_le_mul hB1 hB2 hB0 (by norm_num)
    linarith
   calc 4*Real.exp (1/100)*(Real.exp (1/100)-1)*T9G.ΛG (Δ:ℝ)
      <=4*Real.exp (1/100)*(Real.exp (1/100)-1)*(x/2):=
         mul_le_mul_of_nonneg_left hΛ hE0
    _<=4*(100/99)*(1/99)*(x/2):=mul_le_mul_of_nonneg_right hE1 hΛ0
  have:=mul_le_mul_of_nonneg_left (add_le_add k1 k2) hpos
  linarith
 have hp0:0<=pH K Δ:=by unfold pH;have:=(Zi hΔ hx hx1).le;positivity
 have hp1:=Qah hΔ hx hx1 hp hK0.le hK640
 have hsq:=WG (K:=K) hx0 hΔ0
 rw[<-hxdef] at hsq
 have Qo:=Qa8 hΔ hx hx1 hp hK0 hK640 QG hκm1
 rw[<-hxdef] at Qo
 set C3:ℝ:=K^2*(κm-1/1000-34/2^26)-16*C*(4*(100/99)*(1/99)/2) with hC3
 set C2:ℝ:=16*C*(501/100*(1/49)) with hC2
 have hnum':C2+4800/x₀+16/x₀^2<=x₀*C3:=by
  rw[hC2,hC3,hC];linarith
 have hC20:0<=C2:=by rw[hC2];positivity
 have hC30:0<=C3:=by
  have:0<=C2+4800/x₀+16/x₀^2:=by positivity
  have h2:0<=x₀*C3:=by linarith
  by_contra hneg;push Not at hneg;have:x₀*C3<0:=mul_neg_of_pos_of_neg hx0p hneg;linarith
 have hx2:x₀^2<=x^2:=pow_le_pow_left₀ hx0p.le hx66 2
 have q1:x₀*C3*x^2<=C3*x^3:=by
  have:x₀*x^2<=x*x^2:=mul_le_mul_of_nonneg_right hx66 (by positivity)
  have h:=mul_le_mul_of_nonneg_left this hC30;linarith
 have q2:(C2+4800/x₀+16/x₀^2)*x^2<=x₀*C3*x^2:=
  mul_le_mul_of_nonneg_right hnum' (by positivity)
 have q3:4800*x<=4800/x₀*x^2:=by
  rw[div_mul_eq_mul_div,le_div_iff₀ hx0p];linarith[mul_le_mul_of_nonneg_left hx66 hx0]
 have q4:(16:ℝ)<=16/x₀^2*x^2:=by
  rw[div_mul_eq_mul_div,le_div_iff₀ (by positivity)];linarith
 have hfin:16*(C*x^2*(501/100*(1/49)+4*(100/99)*(1/99)*(x/2))+
   100*(3*x)+1)<=K^2*x^3*(κm-1/1000-34/2^26):=by
  have e1:16*(C*x^2*(501/100*(1/49)+4*(100/99)*(1/99)*(x/2))+
    100*(3*x)+1)=C2*x^2+(K^2*(κm-1/1000-34/2^26)-C3)*x^3+
    4800*x+16:=by
   rw[hC2,hC3];ring
  rw[e1]
  have e2:K^2*x^3*(κm-1/1000-34/2^26)=
    (K^2*(κm-1/1000-34/2^26)-C3)*x^3+C3*x^3:=by ring
  rw[e2]
  linarith
 linarith
set_option maxHeartbeats 4000000 in
theorem Qbz {Δ:ℕ} (hΔ:2^80<=Δ) {x₀:ℝ} (hx:x₀<=Real.log Δ) (hx51:51<=x₀)
  (hp:pE Δ<=1/2^26) {K δ γ:ℝ} (hK:100<=K) (hK640:K<=640)
  (hγ:0<=γ):Qao Δ δ γ (Zr K Δ) (JK K δ γ Δ) (WV K Δ) (Z5 K Δ):=by
 have hΔ0:0<Δ:=lt_of_lt_of_le (by positivity) hΔ
 have hΔr:(0:ℝ)<Δ:=by exact_mod_cast hΔ0
 have hΔbig:(2:ℝ)^80<=Δ:=by exact_mod_cast hΔ
 set x:=Real.log (Δ:ℝ) with hxdef
 have hx66:x₀<=x:=hx
 have hx0:0<=x:=by linarith
 have hpE:=Zi hΔ hx (by linarith)
 have hp0:0<pH K Δ:=by unfold pH;positivity
 have hp1:=Qah hΔ hx (by linarith) hp (by linarith) hK640
 have hsq:=WG (K:=K) hx0 hΔ0
 rw[<-hxdef] at hsq
 have hL:Real.log (32*(Δ:ℝ)^2)<=3*x:=by
  have h1:32*(Δ:ℝ)^2<=(Δ:ℝ)^3:=by
   have:(32:ℝ)<=Δ:=le_trans (by norm_num) hΔbig
   linarith[mul_le_mul_of_nonneg_right this (sq_nonneg (Δ:ℝ))]
  have h2:=Real.log_le_log (by positivity) h1
  rw[Real.log_pow] at h2;push_cast at h2;linarith
 refine⟨pH K Δ,1/1000,hp0,hp1.trans (by norm_num),by norm_num,by norm_num,
  le_trans (by norm_num) hΔbig,hγ, ?_, ?_,le_rfl,le_rfl,le_rfl,le_rfl⟩
 ·
  have hs:(30000:ℝ)<=Real.sqrt (x/Δ)*Δ:=by
   have h1:(Real.sqrt (x/Δ)*Δ)^2=x*Δ:=by
    rw[mul_pow,Real.sq_sqrt (div_nonneg hx0 hΔr.le)];field_simp
   have h2:(30000:ℝ)^2<=(Real.sqrt (x/Δ)*Δ)^2:=by
    rw[h1];have:(30000:ℝ)^2<=2^80:=by norm_num
    linarith[mul_le_mul (by linarith:(1:ℝ)<=x) hΔbig (by positivity) hx0]
   exact(pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num)).mp h2
  have e:pH K Δ*Δ=K*x*(Real.sqrt (x/Δ)*Δ):=by
   unfold pH pE;rw[<-hxdef];ring
  rw[e]
  have:100*x*30000<=K*x*(Real.sqrt (x/Δ)*Δ):=by
   have a1:100*x<=K*x:=mul_le_mul_of_nonneg_right hK hx0;exact mul_le_mul a1 hs (by norm_num) (by positivity)
  linarith
 ·
  have e:(1/1000:ℝ)^2*pH K Δ^2*Δ=K^2*x^3/10^6:=by
   have:(1/1000:ℝ)^2*pH K Δ^2*Δ=(pH K Δ^2*Δ)/10^6:=by ring
   rw[this,hsq]
  rw[e];have hK2:(10000:ℝ)<=K^2:=by linarith[mul_le_mul hK hK (by norm_num) (by linarith)]
  have hx2:(2601:ℝ)<=x^2:=by linarith[mul_le_mul (hx51.trans hx66) (hx51.trans hx66) (by norm_num) hx0]
  have h3:10000*2601*x<=K^2*x^3:=by
   have:(10000:ℝ)*2601<=K^2*x^2:=mul_le_mul hK2 hx2 (by norm_num) (by positivity)
   have:=mul_le_mul_of_nonneg_right this hx0;linarith
  rw[le_div_iff₀ (by norm_num)]
  linarith
set_option maxHeartbeats 4000000 in
theorem JC {Δ:ℕ} (hΔ:2^80<=Δ) {x₀:ℝ} (hx:x₀<=Real.log Δ) (hx1:1<=x₀)
  (hp:pE Δ<=1/2^26) {K κm δ τ γ s g ρV ρC ρT k rV rC rT:ℝ}
  (hK0:0<K) (hK640:K<=640) (hκm0:0<=κm) (hκm1:κm<=1)
  (hKn:16*50*(1407/200*K)*(501/100*(1/49))+4800/x₀+16/x₀^2<=
   x₀*(K^2*(κm-1/1000-34/2^26)-
    16*50*(1407/200*K)*(4*(100/99)*(1/99)/2)))
  (hg:Zr K Δ<=g*Δ) (hrV0:0<=rV) (hrV:rV<=ρV*Δ) (hrC0:0<=rC) (hrC:rC<=ρC*Δ)
  (hrT:rT<=ρT*(Δ:ℝ)^2)
  (QD:0<=δ) (hγ:0<=γ) (hK:κm<=1-2*δ-γ) (hk:0<k)
  (ZS:(k*(s/2)+(3*g+ρT)<=τ/\k+1/4<=(1-δ)-(g+ρV)/2)\/
   k+s/4<=(1-δ)-(g+ρV)/2)
  (hs:0<=s)
  (hD1:δ+(g+ρV)/2<=4/25)
  (h3:3*(γ+g+ρC)<k)
  (Q7:2*(γ+g+ρC)<=(1-2*(δ+(g+ρV)/2))*(k-3*(γ+g+ρC)))
  (Zo:k-(γ+g+ρC)<=2*(1-2*(δ+(g+ρV)/2))*(k-3*(γ+g+ρC))):
  QdZ Δ δ τ γ s (Zr K Δ) (WV K Δ) (JK K δ γ Δ) rV rC rT (k*Δ):=by
 have hΔ0:0<Δ:=lt_of_lt_of_le (by positivity) hΔ
 have hΔr:(0:ℝ)<Δ:=by exact_mod_cast hΔ0
 have hpE:=Zi hΔ hx hx1
 have hp0:0<pH K Δ:=by unfold pH;positivity
 have hgD0:0<=Zr K Δ:=by unfold Zr;positivity
 have QcN:=Qdb hΔ hx hx1 hp hK0 hK640 hK hκm0 hκm1 hKn
 set gd:=Zr K Δ with hgd
 set Dr:ℝ:=(Δ:ℝ) with hDr
 set R:ℝ:=γ+g+ρC with hR
 set D1:ℝ:=δ+(g+ρV)/2 with hD1def
 set r:ℝ:=γ*Dr+gd+rC with hr
 set δ1:ℝ:=δ+(gd+rV)/2/Dr with ZF
 have hr_le:r<=R*Dr:=by rw[hr,hR];linarith
 have hδ1_le:δ1<=D1:=by
  rw[ZF,hD1def]
  have:(gd+rV)/2/Dr<=(g+ρV)/2:=by
   rw[div_div,div_le_iff₀ (by positivity)];linarith
  linarith
 have hδ1_0:0<=δ1:=by rw[ZF];positivity
 have ht:0<1-2*D1:=by linarith
 have hΔ80:2^80<=Δ:=hΔ
 have hθ0:0<JK K δ γ Δ:=by
  refine lt_of_lt_of_le ?_ (Qa8 hΔ hx hx1 hp hK0 hK640 hK hκm1);have hx0:0<Real.log Δ:=by linarith
  have hx0p:0<x₀:=by linarith
  have hpos:0<16*50*(1407/200*K)*(501/100*(1/49))+4800/x₀+16/x₀^2:=by
   positivity
  have hneg:0<=16*50*(1407/200*K)*(4*(100/99)*(1/99)/2):=by positivity
  have hY:0<K^2*(κm-1/1000-34/2^26)-
    16*50*(1407/200*K)*(4*(100/99)*(1/99)/2):=by
   by_contra hc;push Not at hc
   have:=mul_nonpos_of_nonneg_of_nonpos hx0p.le hc
   linarith
  have:0<K^2*(κm-1/1000-34/2^26):=by linarith
  have h3:0<Real.log Δ^3:=by positivity
  have:=mul_pos this h3;linarith
 refine⟨hΔ80,hgD0,by unfold WV;positivity,hrV0,by positivity, ?_, ?_, ?_, ?_, ?_, ?_,hθ0,QcN⟩
 · rcases ZS with⟨h1,h2⟩ | h1
   · left
     refine⟨?_, ?_⟩
     · have e1:k*Dr*(s*Dr/2)=k*(s/2)*Dr^2:=by ring
       have e2:3*Dr*gd<=3*Dr*(g*Dr):=mul_le_mul_of_nonneg_left hg (by positivity)
       have e3:=mul_le_mul_of_nonneg_right h1 (sq_nonneg Dr)
       have e4:3*Dr*(g*Dr)=3*g*Dr^2:=by ring
       linarith
     · have e:=mul_le_mul_of_nonneg_right h2 hΔr.le
       linarith
   · right
     have e:=mul_le_mul_of_nonneg_right h1 hΔr.le
     linarith
 ·exact hδ1_0
 ·linarith
 · have e:=mul_lt_mul_of_pos_right h3 hΔr
   have e2:3*R*Dr=3*(R*Dr):=by ring
   linarith
 · have hkR:0<=k-3*R:=by
    have:0<=R:=by
     have:0<=g*Dr:=le_trans hgD0 hg
     have hg0:0<=g:=by
      by_contra h;push Not at h;linarith[mul_neg_of_neg_of_pos h hΔr]
     have:0<=ρC*Dr:=le_trans hrC0 hrC
     have hρC:0<=ρC:=by
      by_contra h;push Not at h;linarith[mul_neg_of_neg_of_pos h hΔr]
     rw[hR];linarith
    linarith
   have e':=mul_le_mul_of_nonneg_right hkR hΔr.le
   have hk3:0<=k*Dr-3*r:=by
    have e2:(k-3*R)*Dr=k*Dr-3*(R*Dr):=by ring
    linarith
   have hA'A:k*Dr-3*(R*Dr)<=k*Dr-3*r:=by linarith
   have p1:=mul_le_mul_of_nonneg_left hA'A ht.le;have ht1:1-2*D1<=1-2*δ1:=by linarith
   have p2:=mul_le_mul_of_nonneg_right ht1 hk3
   have a1:(1-2*D1)*(k*Dr-3*(R*Dr))<=(1-2*δ1)*(k*Dr-3*r):=by
    linarith
   have a2:2*(R*Dr)<=(1-2*D1)*(k*Dr-3*(R*Dr)):=by
    have:=mul_le_mul_of_nonneg_right Q7 hΔr.le;have e:(1-2*D1)*(k*Dr-3*(R*Dr))=(1-2*D1)*(k-3*R)*Dr:=by ring
    linarith
   linarith
 · have hkR:3*R<=k:=by linarith
   have hup':R*(6*(1-2*D1)-1)<=k*(2*(1-2*D1)-1):=by linarith
   have ht1:1-2*D1<=1-2*δ1:=by linarith
   have h16:1/6<1-2*D1:=by linarith
   have b1:r*(6*(1-2*δ1)-1)<=R*Dr*(6*(1-2*δ1)-1):=
    mul_le_mul_of_nonneg_right hr_le (by linarith)
   have b2:0<=(2*k-6*R)*Dr*((1-2*δ1)-(1-2*D1)):=
    mul_nonneg (mul_nonneg (by linarith) hΔr.le) (by linarith)
   have b3:=mul_le_mul_of_nonneg_right hup' hΔr.le
   have goal:r*(6*(1-2*δ1)-1)<=k*Dr*(2*(1-2*δ1)-1):=by
    linarith[b1,b2,b3]
   linarith[goal]
lemma QaG {N:ℕ} (hN80:80<=N) {x₀:ℝ} (hxN:x₀<=(N:ℝ)*0.6931471803)
  (hpN:409600*((N:ℝ)*0.6931471808)^3/2^N<=(1/2^26)^2) {Δ:ℕ} (hΔ:2^N<=Δ):
  2^80<=Δ/\x₀<=Real.log Δ/\pE Δ<=1/2^26:=
 ⟨le_trans (Nat.pow_le_pow_right (by norm_num) hN80) hΔ,hxN.trans (Jm hΔ),
  ZP (by omega) hΔ (by positivity) hpN⟩
theorem Za {N:ℕ} (hN80:80<=N) {x₀:ℝ} (hxN:x₀<=(N:ℝ)*0.6931471803)
  (hx51:51<=x₀) (hpN:409600*((N:ℝ)*0.6931471808)^3/2^N<=(1/2^26)^2)
  {K κm δ τ γ s g ρV ρC ρT k:ℝ} {rV rC rT:ℕ->ℝ}
  (hK:100<=K) (hK640:K<=640) (hκm0:0<=κm) (hκm1:κm<=1)
  (hKn:16*50*(1407/200*K)*(501/100*(1/49))+4800/x₀+16/x₀^2<=
   x₀*(K^2*(κm-1/1000-34/2^26)-
    16*50*(1407/200*K)*(4*(100/99)*(1/99)/2)))
  (hg: ∀Δ:ℕ,2^N<=Δ->Zr K Δ<=g*Δ)
  (hb: ∀Δ:ℕ,2^N<=Δ->0<=rV Δ/\rV Δ<=ρV*Δ/\0<=rC Δ/\rC Δ<=ρC*Δ/\
   rT Δ<=ρT*(Δ:ℝ)^2)
  (hrT: ∀Δ:ℕ,2^N<=Δ->0<=rT Δ)
  (QD:0<=δ) (hγ:0<=γ) (QG:κm<=1-2*δ-γ) (hk:0<k) (hs:0<=s)
  (ZS:(k*(s/2)+(3*g+ρT)<=τ/\k+1/4<=(1-δ)-(g+ρV)/2)\/
   k+s/4<=(1-δ)-(g+ρV)/2)
  (hD1:δ+(g+ρV)/2<=4/25)
  (h3:3*(γ+g+ρC)<k)
  (Q7:2*(γ+g+ρC)<=(1-2*(δ+(g+ρV)/2))*(k-3*(γ+g+ρC)))
  (Zo:k-(γ+g+ρC)<=2*(1-2*(δ+(g+ρV)/2))*(k-3*(γ+g+ρC)))
  (V:Type) [Fintype V] [DecidableEq V] (H:SimpleGraph V) [DecidableRel H.Adj] (Δ:ℕ)
  (P:V->Finset (Fin Δ)) (Qc:Bool) (side:V->Bool)
  (hA:Cut.AbsC N δ τ γ s (Zr K) (Z5 K) rV rC rT V H Δ P Qc side):
  Cut.PalCD N δ τ γ s V H Δ P Qc side:=by
 have hF:=λ Δ (h:2^N<=Δ)=>QaG hN80 hxN hpN h
 refine QaN N δ τ γ s (Zr K) (Zr K) (JK K δ γ) (WV K) (Z5 K) rV rC rT
  (Qbg N δ τ γ s (Zr K) (JK K δ γ) (WV K) (Z5 K) Jx.QaC
   (λ Δ hΔ=>Qbz (hF Δ hΔ).1 (hF Δ hΔ).2.1 hx51 (hF Δ hΔ).2.2 hK hK640 hγ))
  Jx.QaC QD (λ Δ hΔ=>(hb Δ hΔ).2.2.1) hrT (λ Δ hΔ=>⟨k*Δ, ?_⟩) V H Δ P Qc side hA
 obtain⟨b1,b2,b3,b4,b5⟩:=hb Δ hΔ
 exact JC (hF Δ hΔ).1 (hF Δ hΔ).2.1 (by linarith) (hF Δ hΔ).2.2 (by linarith) hK640
  hκm0 hκm1 hKn (hg Δ hΔ) b1 b2 b3 b4 b5 QD hγ QG hk ZS hs hD1 h3 Q7 Zo
end QdS
end Qj
end Qa.Qb.Qe
end
section
namespace Qa.Qb.AbsGlue.DN
open Qa.Qb.Qe.Qj (pE ZP pH Zr Z5 Zi)
noncomputable section
lemma Qa1 {K b g:ℝ} (hK0:0<=K) (hbg:4*(K/640*b)<=g) {Δ:ℕ} (hp0:0<=pE Δ)
  (hp:pE Δ<=b):Zr K Δ<=g*Δ:=by
 have hΔ0:(0:ℝ)<=Δ:=Nat.cast_nonneg _
 unfold Zr pH
 have h1:K/640*pE Δ<=K/640*b:=mul_le_mul_of_nonneg_left hp (by positivity)
 have:4*(K/640*pE Δ)<=g:=le_trans (by linarith) hbg
 have:=mul_le_mul_of_nonneg_right this hΔ0
 linarith
lemma J3 {K b a:ℝ} (hK0:0<=K)
  (hba:4/3*(3+3/400+1/100)*(K/640*b)<=a) {Δ:ℕ} (hΔ:400<=Δ)
  (hp0:0<=pE Δ) (hp:pE Δ<=b):Z5 K Δ<=a*(Δ:ℝ)^2:=by
 have hΔr:(400:ℝ)<=Δ:=by exact_mod_cast hΔ
 have hΔ2:(0:ℝ)<=(Δ:ℝ)^2:=sq_nonneg _
 have hq0:0<=K/640*pE Δ:=by positivity
 have h1:K/640*pE Δ<=K/640*b:=mul_le_mul_of_nonneg_left hp (by positivity)
 unfold Z5 pH
 have hV:3/2*(2*(Δ:ℝ)+2)*Δ<=(3+3/400)*(Δ:ℝ)^2:=by nlinarith
 have k1:K/640*pE Δ*(3/2*(2*(Δ:ℝ)+2)*Δ)<=
   K/640*pE Δ*((3+3/400)*(Δ:ℝ)^2):=mul_le_mul_of_nonneg_left hV hq0
 have e:4/3*(K/640*pE Δ*((3+3/400)*(Δ:ℝ)^2)+K/640*pE Δ*(Δ:ℝ)^2/100)=
   (4/3*(3+3/400+1/100)*(K/640*pE Δ))*(Δ:ℝ)^2:=by ring
 have k2:(4/3*(3+3/400+1/100)*(K/640*pE Δ))*(Δ:ℝ)^2<=a*(Δ:ℝ)^2:=
  mul_le_mul_of_nonneg_right (le_trans (by nlinarith) hba) hΔ2
 nlinarith
lemma Wc {N:ℕ} (hN:80<=N) {Δ:ℕ} (hΔ:2^N<=Δ):0<=pE Δ:=by
 have h80:2^80<=Δ:=le_trans (Nat.pow_le_pow_right (by norm_num) hN) hΔ
 have hx:=Qa.Qb.Qe.Qj.Jm h80;exact(Zi h80 (x₀:=1) (by push_cast at hx;linarith) le_rfl).le
lemma Ws {Δ:ℕ} (hΔ:2^92<=Δ):pE Δ<=4636/10^12:=
 ZP (by norm_num) hΔ (by norm_num) (by norm_num)
end
end Qa.Qb.AbsGlue.DN
end
namespace WK
open Qa.Qb Qa.Qb.Cut
open Qa.Qb.Qe.Qj (Za pE Zr Z5)
open Qa.Qb.AbsGlue.DN (Qa1 J3 Ws Wc)
lemma JO {α:Type} [Fintype α] (p:α->Prop) [DecidablePred p]:
  {x | p x}.ncard=(Finset.univ.filter p).card:=by
 rw[<-Set.ncard_coe_finset];congr 1;ext x;simp
set_option maxHeartbeats 1000000 in
theorem ZQ {δ τ γ s a cv cc tm K κm k:ℝ} (hK:100<=K) (hK640:K<=640) (hκm0:0<=κm)
  (hκm1:κm<=1)
  (hKn:16*50*(1407/200*K)*(501/100*(1/49))+4800/63+16/63^2<=
   63*(K^2*(κm-1/1000-34/2^26)-16*50*(1407/200*K)*(4*(100/99)*(1/99)/2)))
  (hbg:4*(K/640*(4636/10^12))<=1/2^27)
  (hba:4/3*(3+3/400+1/100)*(K/640*(4636/10^12))<=a)
  (hcv:0<=cv) (hcc:0<=cc) (htm:0<=tm)
  (QD:0<=δ) (hγ:0<=γ) (QG:κm<=1-2*δ-γ) (hk:0<k) (hs:0<=s)
  (ZS:(k*(s/2)+(3*(1/2^27)+tm)<=τ/\k+1/4<=(1-δ)-(1/2^27+cv)/2)\/
   k+s/4<=(1-δ)-(1/2^27+cv)/2)
  (hD1:δ+(1/2^27+cv)/2<=4/25)
  (h3:3*(γ+1/2^27+cc)<k)
  (Q7:2*(γ+1/2^27+cc)<=(1-2*(δ+(1/2^27+cv)/2))*(k-3*(γ+1/2^27+cc)))
  (Zo:k-(γ+1/2^27+cc)<=
   2*(1-2*(δ+(1/2^27+cv)/2))*(k-3*(γ+1/2^27+cc)))
  (V:Type) [Fintype V] [DecidableEq V] (H:SimpleGraph V) [DecidableRel H.Adj] (D:ℕ)
  (P:V->Finset (Fin D)) (b:Bool) (t:V->Bool):
  let C:=Finset.univ.filter λ p:V×Bool=>b->p.2=t p.1
  let x:ℝ:=D
  let B:=λ (E:V->V->Prop) (K:V->Fin D->Prop)=>(∀v,{w | E v w}.ncard={c | K v c}.ncard)/\
   ∀c,if b then{v | t v/\K v c}.ncard={v | t v=false/\K v c}.ncard else Even {v | K v c}.ncard
  2^92<=D->Fintype.card V<=2*x+2->(b-> ∀u v,H.Adj u v->t u≠t v)->
  (∀X⊆C,x/4<=X.card->x/4<=(C\X).card->
   τ*x^2<=((X×ˢ (C\X)).filter λ r=>H.Adj r.1.1 r.2.1/\r.1.2≠r.2.2).card)->
  C.card<=s*x->(∀v,(P v).card=H.degree v/\x<=(P v).card+δ*x)->
  (∀c,if b then{v | t v/\c∈P v}.ncard={v | t v=false/\c∈P v}.ncard/\
    ∀s,({v | t v=s/\c∉P v}.ncard:ℝ)<=γ*x
   else Even {v | c∈P v}.ncard/\({v | c∉P v}.ncard:ℝ)<=γ*x)->
  (∀(E:V->V->Prop) (K:V->Fin D->Prop),(∀u v,E u v->E v u/\H.Adj u v)->
   (∀v c,K v c->c∈P v)->
   (∀v,({w | E v w}.ncard+{c | K v c}.ncard:ℝ)<=x/2^27)->
   (∀c,({v | K v c}.ncard:ℝ)<=x/2^27)->B E K->
   ({p:V×V | E p.1 p.2}.ncard+{p:V×Fin D | K p.1 p.2}.ncard:ℝ)<=a*x^2->
   ∃(R:V->V->Prop) (L:V->Fin D->Prop),(∀u v,R u v->R v u/\H.Adj u v/\ ¬E u v)/\
    (∀v c,L v c->c∈P v/\ ¬K v c)/\B R L/\
    (∀v,({w | R v w}.ncard+{c | L v c}.ncard:ℝ)<=cv*x)/\
    (∀c,({v | L v c}.ncard:ℝ)<=cc*x)/\({p:V×V | R p.1 p.2}.ncard:ℝ)<=tm*x^2/\
    ∀(J:V->V->Prop) (M:V->Fin D->Prop),(∀u v,J u v->J v u/\E u v)->
     (∀v c,M v c->K v c)->B J M->
     ∃f:V->V->Fin D,(∀u v,R u v\/J u v->f u v=f v u)/\
      (∀u v w,R u v\/J u v->R u w\/J u w->f u v=f u w->v=w)/\
      ∀v c,L v c\/M v c↔ ∃w,(R v w\/J v w)/\f v w=c)->
  ∃f:V->V->Fin D,((∀v w,H.Adj v w->f v w=f w v)/\
   ∀v w u,H.Adj v w->H.Adj v u->f v w=f v u->w=u)/\ ∀v c,c∈P v↔ ∃w,H.Adj v w/\f v w=c:=by
 intro C x B hD hV hb hcut hC hP hcol hA
 classical
 have hK0:(0:ℝ)<=K:=by linarith
 have hg: ∀Δ:ℕ,2^92<=Δ->Zr K Δ<=1/2^27*Δ:=λ Δ h=>
  Qa1 hK0 hbg (Wc (N:=92) (by norm_num) h) (Ws h)
 have hV3:(Fintype.card V:ℝ)<3*D:=by
  have:(2:ℝ)^92<=D:=by exact_mod_cast hD
  have:(2:ℝ)<D:=lt_of_lt_of_le (by norm_num) this
  linarith
 have hAC:AbsC 92 δ τ γ s (Zr K) (Z5 K) (λ Δ=>cv*Δ) (λ Δ=>cc*Δ)
   (λ Δ=>tm*(Δ:ℝ)^2) V H D P b t:=by
  intro hN _ _ _ _ _ _ _ De Dc hDe hDc hDg hDbal hArc
  have hgD:=hg D hN
  have hx:1/2^27*(D:ℝ)=x/2^27:=by ring
  obtain⟨R,L,h1,h2,h3,h4,h5,h6,h7⟩:=hA De Dc hDe hDc
   (λ v=>(hDg.1 v).trans (hgD.trans hx.le)) (λ c=>(hDg.2 c).trans (hgD.trans hx.le)) hDbal
   (by
    have h:=hArc.trans (J3 hK0 hba (le_trans (by norm_num) hN) (Wc (N:=92) (by norm_num) hN)
     (Ws hN))
    unfold arcs at h;rw[JO (λ p:V×V=>De p.1 p.2),JO (λ p:V×Fin D=>Dc p.1 p.2)];exact h)
  exact⟨R,L,h1,h2,h3,h4,h5,h6,h7⟩
 have hpal:=Za (N:=92) (x₀:=63) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (K:=K) (κm:=κm) (k:=k) (g:=1/2^27)
  (ρV:=cv) (ρC:=cc) (ρT:=tm) hK hK640 hκm0 hκm1 hKn hg
  (λ Δ _=>⟨by positivity,le_rfl,by positivity,le_rfl,le_rfl⟩) (λ Δ _=>by positivity)
  QD hγ QG hk hs ZS hD1 h3 Q7 Zo V H D P b t hAC
 have hCW:Ql b t=C:=by ext p;simp[Ql,C]
 obtain⟨f,h1,h2,h3⟩:=hpal hD hV3 hV hb (λ X hX k1 k2=>by
   have:=hcut X (by rw[<-hCW];exact hX) k1 (by convert k2 using 3;ext p;simp[Ql,C])
   unfold eC Qn
   convert this using 3
   ext p;simp[Ql,C]) (by rw[hCW];exact hC) hP (λ c=>by
   have:=hcol c
   cases b
   ·exact this
   · simp only[if_true] at this⊢
     exact⟨this.1,this.2 true,this.2 false⟩)
 exact⟨f,⟨h1,h2⟩,h3⟩
end WK
set_option maxHeartbeats 4000000 in
theorem OMA.solution:OMA.R_wp_1_factorization_conjecture_R2_H2_R2_H2_R1_H2_R1.H2:=by
 intro i;fin_cases i
 · exact WK.ZQ (K:=126) (κm:=99/100) (k:=93/10^5) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨by norm_num,by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
 · exact WK.ZQ (K:=172) (κm:=73/100) (k:=33/100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
 · exact WK.ZQ (K:=172) (κm:=73/100) (k:=32/100) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
