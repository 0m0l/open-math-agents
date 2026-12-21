import OMAStatements.S_mo_130469
import Mathlib
namespace MO130469
open OMA.S_mo_130469
open Function (update update_of_ne update_self)
open Computability (encodeNat)
open List (length_nil append_assoc length_append length_reverse)
private lemma d0 {p : Prop} [Decidable p] (h : decide p = true := by decide) : p := of_decide_eq_true h
private abbrev uNe := @Function.update_of_ne
private abbrev uSf := @Function.update_self
private abbrev nMR := @Nat.mul_le_mul_right
section MatroidCore
variable {n m : ℕ}
def sGr (n : ℕ) (U V : Fin m→ ℕ) (inI : Fin m→ Bool) : SimpleGraph (Fin n) where
 Adj x y :=
  x≠y∧∃ i : Fin m,inI i=true ∧((U i=x.val∧V i=y.val)∨(U i=y.val∧V i=x.val))
 symm:=⟨fun _ _ ⟨hne,i,hi,h⟩=>⟨hne.symm,i,hi,h.symm⟩⟩
 loopless:=⟨fun _ ⟨hne,_⟩=>hne rfl⟩
def relaxEdge (n : ℕ) (U V : Fin m→ ℕ) (inI : Fin m→ Bool) (i : Fin m)
 (comp : Fin n→ ℕ) : Fin n→ ℕ :=
 if inI i then
  if hU : U i < n then
   if hV : V i < n then
    let mn:=min (comp ⟨U i,hU⟩) (comp ⟨V i,hV⟩)
    fun w=>if w.val=U i∨w.val=V i then mn else comp w
   else comp
  else comp
 else comp
def relaxPass (n : ℕ) (U V : Fin m→ ℕ) (inI : Fin m→ Bool) (comp : Fin n→ ℕ) : Fin n→ ℕ :=
 (List.finRange m).foldl (fun c i=>relaxEdge n U V inI i c) comp
def cId (n : ℕ) (U V : Fin m→ ℕ) (inI : Fin m→ Bool) : Fin n→ ℕ :=
 (relaxPass n U V inI)^[n] (fun w : Fin n=>w.val)
lemma relaxEdge_le (U V : Fin m→ ℕ) (inI : Fin m→ Bool) (i : Fin m)
 (comp : Fin n→ ℕ) (w : Fin n) :
 relaxEdge n U V inI i comp w≤ comp w:=by
 unfold relaxEdge
 by_cases h1 : inI i=true
 · simp only [h1,↓reduceIte]
   by_cases hU : U i < n
   · simp only [hU,↓reduceDIte]
     by_cases hV : V i < n
     · simp only [hV,↓reduceDIte]
       split_ifs with h2
       · rcases h2 with hw | hw
         · have : w=⟨U i,hU⟩:=Fin.ext hw
           rw [this]; exact min_le_left _ _
         · have : w=⟨V i,hV⟩:=Fin.ext hw
           rw [this]; exact min_le_right _ _
       · exact le_rfl
     · simp only [hV,↓reduceDIte]; exact le_rfl
   · simp only [hU,↓reduceDIte]; exact le_rfl
 · simp only [h1]; exact le_rfl
lemma relaxEdge_adj_le (U V : Fin m→ ℕ) (inI : Fin m→ Bool) (i : Fin m)
 (hi : inI i=true) (hU : U i < n) (hV : V i < n) (comp : Fin n→ ℕ) :
 relaxEdge n U V inI i comp ⟨U i,hU⟩≤ comp ⟨V i,hV⟩ ∧relaxEdge n U V inI i comp ⟨V i,hV⟩≤ comp ⟨U i,hU⟩:=by
 unfold relaxEdge
 simp only [hi,hU,hV,↓reduceIte,↓reduceDIte,true_or,or_true]
 exact ⟨min_le_right _ _,min_le_left _ _⟩
lemma foldl_relaxEdge_le (U V : Fin m→ ℕ) (inI : Fin m→ Bool) :
 ∀ (L : List (Fin m)) (comp : Fin n→ ℕ) (w : Fin n),L.foldl (fun c i=>relaxEdge n U V inI i c) comp w≤ comp w
 | [],_,_=>le_rfl
 | i :: rest,comp,w =>
  (foldl_relaxEdge_le U V inI rest (relaxEdge n U V inI i comp) w).trans
   (relaxEdge_le U V inI i comp w)
lemma relaxPass_le (U V : Fin m→ ℕ) (inI : Fin m→ Bool) (comp : Fin n→ ℕ) (w : Fin n) :
 relaxPass n U V inI comp w≤ comp w :=
 foldl_relaxEdge_le U V inI (List.finRange m) comp w
lemma relaxPass_iter_le (U V : Fin m→ ℕ) (inI : Fin m→ Bool) :
 ∀ (r : ℕ) (comp : Fin n→ ℕ) (w : Fin n),(relaxPass n U V inI)^[r] comp w≤ comp w
 | 0,_,_=>le_rfl
 | r+1,comp,w=>by
  rw [Function.iterate_succ_apply']
  exact (relaxPass_le U V inI _ w).trans (relaxPass_iter_le U V inI r comp w)
lemma relaxEdge_reachable (U V : Fin m→ ℕ) (inI : Fin m→ Bool) (i : Fin m)
 (comp : Fin n→ ℕ)
 (hreach : ∀ w : Fin n,∃ z : Fin n,(sGr n U V inI).Reachable w z∧comp w=z.val) :
 ∀ w : Fin n,∃ z : Fin n,(sGr n U V inI).Reachable w z ∧relaxEdge n U V inI i comp w=z.val:=by
 intro w
 unfold relaxEdge
 by_cases h1 : inI i=true
 · simp only [h1,↓reduceIte]
   by_cases hU : U i < n
   · simp only [hU,↓reduceDIte]
     by_cases hV : V i < n
     · simp only [hV,↓reduceDIte]
       split_ifs with h2
       · by_cases hle : comp ⟨U i,hU⟩≤ comp ⟨V i,hV⟩
         · rw [min_eq_left hle]
           rcases hreach ⟨U i,hU⟩ with ⟨z,hz,heq⟩
           refine ⟨z,?_,heq⟩
           rcases h2 with hw | hw
           · have : w=⟨U i,hU⟩:=Fin.ext hw
             rwa [this]
           · have : w=⟨V i,hV⟩:=Fin.ext hw
             rw [this]
             by_cases hUV : (⟨V i,hV⟩ : Fin n)=⟨U i,hU⟩
             · rwa [hUV]
             · have hadj : (sGr n U V inI).Adj ⟨V i,hV⟩ ⟨U i,hU⟩ :=
                ⟨hUV,i,h1,Or.inr ⟨rfl,rfl⟩⟩
               exact hadj.reachable.trans hz
         · rw [min_eq_right (le_of_not_ge hle)]
           rcases hreach ⟨V i,hV⟩ with ⟨z,hz,heq⟩
           refine ⟨z,?_,heq⟩
           rcases h2 with hw | hw
           · have : w=⟨U i,hU⟩:=Fin.ext hw
             rw [this]
             by_cases hUV : (⟨U i,hU⟩ : Fin n)=⟨V i,hV⟩
             · rwa [hUV]
             · have hadj : (sGr n U V inI).Adj ⟨U i,hU⟩ ⟨V i,hV⟩ :=
                ⟨hUV,i,h1,Or.inl ⟨rfl,rfl⟩⟩
               exact hadj.reachable.trans hz
           · have : w=⟨V i,hV⟩:=Fin.ext hw
             rwa [this]
       · exact hreach w
     · simp only [hV,↓reduceDIte]; exact hreach w
   · simp only [hU,↓reduceDIte]; exact hreach w
 · simp only [h1]; exact hreach w
lemma foldl_relaxEdge_reachable (U V : Fin m→ ℕ) (inI : Fin m→ Bool) :
 ∀ (L : List (Fin m)) (comp : Fin n→ ℕ),(∀ w : Fin n,∃ z : Fin n,(sGr n U V inI).Reachable w z∧comp w=z.val) → ∀ w : Fin n,∃ z : Fin n,(sGr n U V inI).Reachable w z ∧L.foldl (fun c i=>relaxEdge n U V inI i c) comp w=z.val
 | [],_,h=>h
 | i :: rest,comp,h =>
  foldl_relaxEdge_reachable U V inI rest _ (relaxEdge_reachable U V inI i comp h)
lemma compId_reachable (U V : Fin m→ ℕ) (inI : Fin m→ Bool) (w : Fin n) :
 ∃ z : Fin n,(sGr n U V inI).Reachable w z∧cId n U V inI w=z.val:=by
 have hiter : ∀ r : ℕ,∀ w : Fin n,∃ z : Fin n,(sGr n U V inI).Reachable w z ∧(relaxPass n U V inI)^[r] (fun x : Fin n=>x.val) w=z.val:=by
  intro r
  induction r with
  | zero=>intro w; exact ⟨w,SimpleGraph.Reachable.refl w,rfl⟩
  | succ r ih =>
   rw [Function.iterate_succ_apply']
   exact foldl_relaxEdge_reachable U V inI (List.finRange m) _ ih
 exact hiter n w
lemma relaxPass_adj_le (U V : Fin m→ ℕ) (inI : Fin m→ Bool) (comp : Fin n→ ℕ)
 {x y : Fin n} (hadj : (sGr n U V inI).Adj x y) :
 relaxPass n U V inI comp x≤ comp y:=by
 rcases hadj with ⟨_,i,hi,hor⟩
 have hmem : i ∈ List.finRange m:=List.mem_finRange i
 rcases List.append_of_mem hmem with ⟨L₁,L₂,hEq⟩
 unfold relaxPass
 rw [hEq,List.foldl_append,List.foldl_cons]
 let c₁:=L₁.foldl (fun c j=>relaxEdge n U V inI j c) comp
 have h1 : L₂.foldl (fun c j=>relaxEdge n U V inI j c) (relaxEdge n U V inI i c₁) x ≤
  relaxEdge n U V inI i c₁ x :=
  foldl_relaxEdge_le U V inI L₂ _ x
 have h3 : c₁ y≤ comp y:=foldl_relaxEdge_le U V inI L₁ comp y
 rcases hor with ⟨hUx,hVy⟩ | ⟨hUy,hVx⟩
 · have hU : U i < n:=hUx ▸ x.isLt
   have hV : V i < n:=hVy ▸ y.isLt
   have h2:=(relaxEdge_adj_le U V inI i hi hU hV c₁).1
   have hx : x=⟨U i,hU⟩:=Fin.ext hUx.symm
   have hy : y=⟨V i,hV⟩:=Fin.ext hVy.symm
   rw [hx,hy]
   rw [hx] at h1
   rw [hy] at h3
   exact h1.trans (h2.trans h3)
 · have hU : U i < n:=hUy ▸ y.isLt
   have hV : V i < n:=hVx ▸ x.isLt
   have h2:=(relaxEdge_adj_le U V inI i hi hU hV c₁).2
   have hx : x=⟨V i,hV⟩:=Fin.ext hVx.symm
   have hy : y=⟨U i,hU⟩:=Fin.ext hUy.symm
   rw [hx,hy]
   rw [hx] at h1
   rw [hy] at h3
   exact h1.trans (h2.trans h3)
lemma relaxPass_walk_le (U V : Fin m→ ℕ) (inI : Fin m→ Bool) :
 ∀ {x y : Fin n} (p : (sGr n U V inI).Walk x y) (r : ℕ),p.length≤ r → (relaxPass n U V inI)^[r] (fun z : Fin n=>z.val) x≤ y.val
 | x,_,SimpleGraph.Walk.nil,r,_ =>
  relaxPass_iter_le U V inI r (fun z : Fin n=>z.val) x
 | x,z,SimpleGraph.Walk.cons hadj rest,0,hlen=>by
  simp at hlen
 | x,z,SimpleGraph.Walk.cons hadj rest,r+1,hlen=>by
  rw [Function.iterate_succ_apply']
  have ih:=relaxPass_walk_le U V inI rest r (by simp at hlen; omega)
  exact (relaxPass_adj_le U V inI _ hadj).trans ih
lemma compId_le_of_reachable (U V : Fin m→ ℕ) (inI : Fin m→ Bool)
 {x y : Fin n} (hreach : (sGr n U V inI).Reachable x y) :
 cId n U V inI x≤ y.val:=by
 obtain ⟨p,hp⟩:=hreach.exists_isPath
 have hlen : p.length≤ n:=by
  have h1 : p.length < Fintype.card (Fin n):=hp.length_lt
  simp only [Fintype.card_fin] at h1
  omega
 exact relaxPass_walk_le U V inI p n hlen
theorem compId_eq_iff (U V : Fin m→ ℕ) (inI : Fin m→ Bool) (x y : Fin n) :
 cId n U V inI x=cId n U V inI y↔(sGr n U V inI).Reachable x y:=by
 constructor
 · intro heq
   rcases compId_reachable U V inI x with ⟨zx,hrx,hcx⟩
   rcases compId_reachable U V inI y with ⟨zy,hry,hcy⟩
   have hzx : zx=zy:=Fin.ext (by omega)
   rw [hzx] at hrx
   exact hrx.trans hry.symm
 · intro hxy
   rcases compId_reachable U V inI x with ⟨zx,hrx,hcx⟩
   rcases compId_reachable U V inI y with ⟨zy,hry,hcy⟩
   have h1 : cId n U V inI x≤ zy.val:=compId_le_of_reachable U V inI (hxy.trans hry)
   have h2 : cId n U V inI y≤ zx.val:=compId_le_of_reachable U V inI (hxy.symm.trans hrx)
   omega
def selCount (inI : Fin m→ Bool) : ℕ :=
 (Finset.univ.filter fun i : Fin m=>inI i=true).card
def compCount (n : ℕ) (U V : Fin m→ ℕ) (inI : Fin m→ Bool) : ℕ :=
 (Finset.univ.image (cId n U V inI)).card
def ValidEdges (n : ℕ) (U V : Fin m→ ℕ) : Prop :=
 (∀ i : Fin m,U i < V i∧V i < n) ∧(∀ i j : Fin m,U i=U j→ V i=V j→ i=j)
def eraseEdge (inI : Fin m→ Bool) (a : Fin m) : Fin m→ Bool :=
 fun i=>if i=a then false else inI i
def insertEdge (inI : Fin m→ Bool) (b : Fin m) : Fin m→ Bool :=
 fun i=>if i=b then true else inI i
lemma subGraph_mono {U V : Fin m→ ℕ} {I₁ I₂ : Fin m→ Bool}
 (hsub : ∀ i,I₁ i=true→ I₂ i=true) :
 sGr n U V I₁≤ sGr n U V I₂:=by
 intro x y ⟨hne,i,hi,h⟩
 exact ⟨hne,i,hsub i hi,h⟩
lemma subGraph_erase_le (U V : Fin m→ ℕ) (inI : Fin m→ Bool) (a : Fin m) :
 sGr n U V (eraseEdge inI a)≤ sGr n U V inI :=
 subGraph_mono fun i hi=>by
  unfold eraseEdge at hi
  split_ifs at hi
  exact hi
lemma subGraph_insert_ge (U V : Fin m→ ℕ) (inI : Fin m→ Bool) (b : Fin m) :
 sGr n U V inI≤ sGr n U V (insertEdge inI b) :=
 subGraph_mono fun i hi=>by
  unfold insertEdge
  split_ifs <;> [rfl; exact hi]
lemma walk_of_insert_not_adj {U V : Fin m→ ℕ} (_hVE : ValidEdges n U V)
 {inI : Fin m→ Bool} {b : Fin m} {x y : Fin n}
 (p : (sGr n U V (insertEdge inI b)).Walk x y)
 (havoid : ∀ u v : Fin n,s(u,v) ∈ p.edges → ¬ ((U b=u.val∧V b=v.val)∨(U b=v.val∧V b=u.val))) :
 (sGr n U V inI).Reachable x y:=by
 induction p with
 | nil=>exact SimpleGraph.Reachable.refl _
 | @cons u v w hadj rest ih =>
  have hne_b : ¬ ((U b=u.val∧V b=v.val)∨(U b=v.val∧V b=u.val)) :=
   havoid u v (by simp)
  rcases hadj with ⟨hne,i,hi,hor⟩
  have hib : i≠b:=by
   intro heq; subst heq; exact hne_b hor
  unfold insertEdge at hi
  rw [if_neg hib] at hi
  have hadj' : (sGr n U V inI).Adj u v:=⟨hne,i,hi,hor⟩
  exact hadj'.reachable.trans (ih fun a c hm=>havoid a c (List.mem_cons_of_mem _ hm))
lemma isAcyclic_insert {U V : Fin m→ ℕ} (hVE : ValidEdges n U V)
 {inI : Fin m→ Bool} (hacyc : (sGr n U V inI).IsAcyclic)
 {b : Fin m} (hdis : cId n U V inI ⟨U b,(hVE.1 b).1.trans (hVE.1 b).2⟩ ≠
  cId n U V inI ⟨V b,(hVE.1 b).2⟩) :
 (sGr n U V (insertEdge inI b)).IsAcyclic:=by
 intro v c hc
 let ub : Fin n:=⟨U b,(hVE.1 b).1.trans (hVE.1 b).2⟩
 let vb : Fin n:=⟨V b,(hVE.1 b).2⟩
 have hnot_reach : ¬ (sGr n U V inI).Reachable ub vb:=by
  rwa [← compId_eq_iff]
 by_cases hmem : s(ub,vb) ∈ c.edges
 ·
  have hsplit : ∀ {x y : Fin n} (w : (sGr n U V (insertEdge inI b)).Walk x y),w.edges.Nodup→ s(ub,vb) ∈ w.edges → (∃ (p : (sGr n U V (insertEdge inI b)).Walk x ub)
   (q : (sGr n U V (insertEdge inI b)).Walk vb y),s(ub,vb) ∉ p.edges∧s(ub,vb) ∉ q.edges) ∨
   (∃ (p : (sGr n U V (insertEdge inI b)).Walk x vb)
    (q : (sGr n U V (insertEdge inI b)).Walk ub y),s(ub,vb) ∉ p.edges∧s(ub,vb) ∉ q.edges):=by
   intro x y w
   induction w with
   | nil=>intro _ hm; simp at hm
   | @cons a d e hadj rest ih =>
    intro hnd hm
    simp only [SimpleGraph.Walk.edges_cons,List.nodup_cons,List.mem_cons] at hnd hm
    rcases hm with heq | hrest
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact Or.inl ⟨SimpleGraph.Walk.nil,rest,by simp,hnd.1⟩
      · exact Or.inr ⟨SimpleGraph.Walk.nil,rest,by simp,by rw [Sym2.eq_swap]; exact hnd.1⟩
    · have hne : s(a,d)≠s(ub,vb):=fun h=>hnd.1 (h ▸ hrest)
      rcases ih hnd.2 hrest with ⟨p,q,hp,hq⟩ | ⟨p,q,hp,hq⟩
      · refine Or.inl ⟨SimpleGraph.Walk.cons hadj p,q,?_,hq⟩
        simp [hne.symm,hp]
      · refine Or.inr ⟨SimpleGraph.Walk.cons hadj p,q,?_,hq⟩
        simp [hne.symm,hp]
  have hav : ∀ {x y : Fin n} (w : (sGr n U V (insertEdge inI b)).Walk x y),s(ub,vb) ∉ w.edges→ (sGr n U V inI).Reachable x y:=by
   intro x y w hnm
   refine walk_of_insert_not_adj hVE w fun u' v' hmem' hor=>hnm ?_
   have heq : s(ub,vb)=s(u',v'):=by
    rw [Sym2.eq_iff]
    rcases hor with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Or.inl ⟨Fin.ext h1,Fin.ext h2⟩
    · exact Or.inr ⟨Fin.ext h1,Fin.ext h2⟩
   rwa [heq]
  rcases hsplit c hc.edges_nodup hmem with ⟨p,q,hp,hq⟩ | ⟨p,q,hp,hq⟩
  · exact hnot_reach ((hav p hp).symm.trans (hav q hq).symm)
  · exact hnot_reach ((hav q hq).trans (hav p hp))
 ·
  have hlift : ∀ {x y : Fin n} (w : (sGr n U V (insertEdge inI b)).Walk x y),s(ub,vb) ∉ w.edges → ∃ w' : (sGr n U V inI).Walk x y,w'.support=w.support∧w'.edges=w.edges:=by
   intro x y w
   induction w with
   | nil=>intro _; exact ⟨SimpleGraph.Walk.nil,rfl,rfl⟩
   | @cons a d e hadj rest ih =>
    intro hnm
    simp only [SimpleGraph.Walk.edges_cons,List.mem_cons,not_or] at hnm
    rcases ih hnm.2 with ⟨rest',hsup,hedg⟩
    rcases hadj with ⟨hne,i,hi,hor⟩
    have hib : i≠b:=by
     intro heq; subst heq
     apply hnm.1
     rw [Sym2.eq_iff]
     rcases hor with ⟨h1,h2⟩ | ⟨h1,h2⟩
     · exact Or.inl ⟨Fin.ext h1,Fin.ext h2⟩
     · exact Or.inr ⟨Fin.ext h1,Fin.ext h2⟩
    unfold insertEdge at hi
    rw [if_neg hib] at hi
    have hadj' : (sGr n U V inI).Adj a d:=⟨hne,i,hi,hor⟩
    exact ⟨SimpleGraph.Walk.cons hadj' rest',
     by rw [SimpleGraph.Walk.support_cons,hsup]; rfl,
     by rw [SimpleGraph.Walk.edges_cons,hedg]; rfl⟩
  rcases hlift c hmem with ⟨c',hsup,hedg⟩
  have hc' : c'.IsCycle:=by
   rw [SimpleGraph.Walk.isCycle_def]
   refine ⟨⟨by rw [hedg]; exact hc.edges_nodup⟩,?_,?_⟩
   · intro hnil
     have hlen : c'.edges.length=0:=by rw [hnil]; rfl
     rw [hedg] at hlen
     cases c with
     | nil=>exact hc.ne_nil rfl
     | cons _ _=>simp at hlen
   · rw [hsup]; exact hc.support_nodup
  exact hacyc c' hc'
lemma not_reachable_erase_of_isAcyclic {U V : Fin m→ ℕ} (hVE : ValidEdges n U V)
 {inI : Fin m→ Bool} (hacyc : (sGr n U V inI).IsAcyclic)
 {a : Fin m} (ha : inI a=true) :
 ¬ (sGr n U V (eraseEdge inI a)).Reachable
  ⟨U a,(hVE.1 a).1.trans (hVE.1 a).2⟩ ⟨V a,(hVE.1 a).2⟩:=by
 let ua : Fin n:=⟨U a,(hVE.1 a).1.trans (hVE.1 a).2⟩
 let va : Fin n:=⟨V a,(hVE.1 a).2⟩
 intro hreach
 obtain ⟨p,hp⟩:=hreach.exists_isPath
 let p' : (sGr n U V inI).Walk ua va:=p.mapLe (subGraph_erase_le U V inI a)
 have hp' : p'.IsPath:=by
  rw [SimpleGraph.Walk.isPath_def]
  simpa [p'] using hp.support_nodup
 have hne : va≠ua:=fun h=>by
  have:=congrArg Fin.val h; dsimp [ua,va] at this; have:=(hVE.1 a).1; omega
 have hadj : (sGr n U V inI).Adj va ua:=⟨hne,a,ha,Or.inr ⟨rfl,rfl⟩⟩
 have hnot_mem : s(va,ua) ∉ p'.edges:=by
  have h1 : p'.edges=p.edges:=by simp [p']
  rw [h1]
  intro hm
  have hall : ∀ {x y : Fin n} (w : (sGr n U V (eraseEdge inI a)).Walk x y),s(va,ua) ∉ w.edges:=by
   intro x y w
   induction w with
   | nil=>simp
   | @cons u v _ h_ad _ ih =>
    simp only [SimpleGraph.Walk.edges_cons,List.mem_cons,not_or]
    refine ⟨?_,ih⟩
    intro heq
    rcases h_ad with ⟨_,i,hi,hor⟩
    have hia : i≠a:=by
     intro h; subst h; simp [eraseEdge] at hi
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1',h2'⟩ | ⟨h1',h2'⟩
    · have hv' : u.val=V a:=congrArg Fin.val h1'.symm
      have hu' : v.val=U a:=congrArg Fin.val h2'.symm
      rcases hor with ⟨hUi,hVi⟩ | ⟨hUi,hVi⟩
      · have:=(hVE.1 i).1; have:=(hVE.1 a).1; omega
      · exact hia (hVE.2 i a (hUi.trans hu') (hVi.trans hv'))
    · have hu' : u.val=U a:=congrArg Fin.val h2'.symm
      have hv' : v.val=V a:=congrArg Fin.val h1'.symm
      rcases hor with ⟨hUi,hVi⟩ | ⟨hUi,hVi⟩
      · exact hia (hVE.2 i a (hUi.trans hu') (hVi.trans hv'))
      · have:=(hVE.1 i).1; have:=(hVE.1 a).1; omega
  exact hall p hm
 have hcyc : (SimpleGraph.Walk.cons hadj p').IsCycle:=by
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨⟨by rw [SimpleGraph.Walk.edges_cons,List.nodup_cons]; exact ⟨hnot_mem,hp'.edges_nodup⟩⟩,(fun h=>by cases h),
   by rw [SimpleGraph.Walk.support_cons,List.tail_cons]; exact hp'.support_nodup⟩
 exact hacyc _ hcyc
lemma compCount_insert_of_ne {U V : Fin m→ ℕ} (hVE : ValidEdges n U V)
 {inI : Fin m→ Bool} {b : Fin m}
 (hdis : cId n U V inI ⟨U b,(hVE.1 b).1.trans (hVE.1 b).2⟩ ≠
  cId n U V inI ⟨V b,(hVE.1 b).2⟩) :
 compCount n U V (insertEdge inI b)+1=compCount n U V inI:=by
 let ub : Fin n:=⟨U b,(hVE.1 b).1.trans (hVE.1 b).2⟩
 let vb : Fin n:=⟨V b,(hVE.1 b).2⟩
 let cU:=cId n U V inI ub
 let cV:=cId n U V inI vb
 have hreach_iff : ∀ x y : Fin n,(sGr n U V (insertEdge inI b)).Reachable x y ↔
  (sGr n U V inI).Reachable x y ∨
  ((sGr n U V inI).Reachable x ub∧(sGr n U V inI).Reachable vb y) ∨
  ((sGr n U V inI).Reachable x vb∧(sGr n U V inI).Reachable ub y):=by
  intro x y
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil=>exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons u v z hadj _ ih =>
     have hstep : (sGr n U V inI).Reachable u v ∨
      (u=ub∧v=vb)∨(u=vb∧v=ub):=by
      rcases hadj with ⟨hne,i,hi,hor⟩
      by_cases hib : i=b
      · subst hib
        rcases hor with ⟨h1,h2⟩ | ⟨h1,h2⟩
        · exact Or.inr (Or.inl ⟨Fin.ext h1.symm,Fin.ext h2.symm⟩)
        · exact Or.inr (Or.inr ⟨Fin.ext h2.symm,Fin.ext h1.symm⟩)
      · unfold insertEdge at hi; rw [if_neg hib] at hi
        exact Or.inl (SimpleGraph.Adj.reachable ⟨hne,i,hi,hor⟩)
     rcases hstep with huv | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
     · rcases ih with h | ⟨h1,h2⟩ | ⟨h1,h2⟩
       · exact Or.inl (huv.trans h)
       · exact Or.inr (Or.inl ⟨huv.trans h1,h2⟩)
       · exact Or.inr (Or.inr ⟨huv.trans h1,h2⟩)
     · rcases ih with h | ⟨h1,h2⟩ | ⟨h1,h2⟩
       · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _,h⟩)
       · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _,h2⟩)
       · exact Or.inl h2
     · rcases ih with h | ⟨h1,h2⟩ | ⟨h1,h2⟩
       · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _,h⟩)
       · exact Or.inl h2
       · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _,h2⟩)
  · rintro (h | ⟨h1,h2⟩ | ⟨h1,h2⟩)
    · exact h.mono (subGraph_insert_ge U V inI b)
    · have hne : ub≠vb:=fun h=>by
       have:=congrArg Fin.val h; dsimp [ub,vb] at this; have:=(hVE.1 b).1; omega
      have hadj : (sGr n U V (insertEdge inI b)).Adj ub vb :=
       ⟨hne,b,by simp [insertEdge],Or.inl ⟨rfl,rfl⟩⟩
      exact ((h1.mono (subGraph_insert_ge U V inI b)).trans hadj.reachable).trans
       (h2.mono (subGraph_insert_ge U V inI b))
    · have hne : vb≠ub:=fun h=>by
       have:=congrArg Fin.val h; dsimp [ub,vb] at this; have:=(hVE.1 b).1; omega
      have hadj : (sGr n U V (insertEdge inI b)).Adj vb ub :=
       ⟨hne,b,by simp [insertEdge],Or.inr ⟨rfl,rfl⟩⟩
      exact ((h1.mono (subGraph_insert_ge U V inI b)).trans hadj.reachable).trans
       (h2.mono (subGraph_insert_ge U V inI b))
 have hcomp_eq : ∀ x : Fin n,cId n U V (insertEdge inI b) x =
  if cId n U V inI x=cU∨cId n U V inI x=cV then min cU cV
  else cId n U V inI x:=by
  intro x
  have hle1 : cId n U V (insertEdge inI b) x ≤
   if cId n U V inI x=cU∨cId n U V inI x=cV then min cU cV
   else cId n U V inI x:=by
   rcases compId_reachable U V inI x with ⟨zx,hrx,hcx⟩
   split_ifs with hor
   · rcases compId_reachable U V inI ub with ⟨zu,hru,hcu⟩
     rcases compId_reachable U V inI vb with ⟨zv,hrv,hcv⟩
     have h1 : cId n U V (insertEdge inI b) x≤ zu.val:=by
      apply compId_le_of_reachable
      rw [hreach_iff]
      rcases hor with hxU | hxV
      · exact Or.inl (((compId_eq_iff U V inI x ub).mp hxU).trans hru)
      · exact Or.inr (Or.inr ⟨(compId_eq_iff U V inI x vb).mp hxV,hru⟩)
     have h2 : cId n U V (insertEdge inI b) x≤ zv.val:=by
      apply compId_le_of_reachable
      rw [hreach_iff]
      rcases hor with hxU | hxV
      · exact Or.inr (Or.inl ⟨(compId_eq_iff U V inI x ub).mp hxU,hrv⟩)
      · exact Or.inl (((compId_eq_iff U V inI x vb).mp hxV).trans hrv)
     have hcu' : cU=zu.val:=hcu
     have hcv' : cV=zv.val:=hcv
     rw [hcu',hcv']
     exact le_min h1 h2
   · rw [hcx]
     exact compId_le_of_reachable U V (insertEdge inI b)
      (hrx.mono (subGraph_insert_ge U V inI b))
  have hle2 : (if cId n U V inI x=cU∨cId n U V inI x=cV then min cU cV
   else cId n U V inI x)≤ cId n U V (insertEdge inI b) x:=by
   rcases compId_reachable U V (insertEdge inI b) x with ⟨z,hrz,hcz⟩
   rw [hcz]
   rw [hreach_iff] at hrz
   split_ifs with hor
   · rcases hrz with h | ⟨_,h2⟩ | ⟨_,h2⟩
     · have hx : cId n U V inI x≤ z.val:=compId_le_of_reachable U V inI h
       rcases hor with hxU | hxV
       · exact (min_le_left cU cV).trans (hxU ▸ hx)
       · exact (min_le_right cU cV).trans (hxV ▸ hx)
     · exact (min_le_right cU cV).trans (compId_le_of_reachable U V inI h2)
     · exact (min_le_left cU cV).trans (compId_le_of_reachable U V inI h2)
   · rcases hrz with h | ⟨h1,_⟩ | ⟨h1,_⟩
     · exact compId_le_of_reachable U V inI h
     · exfalso; exact hor (Or.inl ((compId_eq_iff U V inI x ub).mpr h1))
     · exfalso; exact hor (Or.inr ((compId_eq_iff U V inI x vb).mpr h1))
  exact le_antisymm hle1 hle2
 have himg : Finset.univ.image (cId n U V (insertEdge inI b)) =
  (Finset.univ.image (cId n U V inI)).erase (max cU cV):=by
  ext k
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_erase]
  constructor
  · rintro ⟨x,rfl⟩
    rw [hcomp_eq x]
    split_ifs with hor
    · have hne_mm : min cU cV≠max cU cV:=by
       by_cases hle : cU≤ cV
       · rw [min_eq_left hle,max_eq_right hle]; exact hdis
       · rw [min_eq_right (le_of_not_ge hle),max_eq_left (le_of_not_ge hle)]; exact hdis.symm
      refine ⟨hne_mm,?_⟩
      by_cases hle : cU≤ cV
      · rw [min_eq_left hle]; exact ⟨ub,rfl⟩
      · rw [min_eq_right (le_of_not_ge hle)]; exact ⟨vb,rfl⟩
    · refine ⟨?_,x,rfl⟩
      intro hmax
      apply hor
      rcases max_choice cU cV with hm | hm <;> [exact Or.inl (hmax.trans hm); exact Or.inr (hmax.trans hm)]
  · rintro ⟨hne,x,rfl⟩
    refine ⟨x,?_⟩
    rw [hcomp_eq x]
    split_ifs with hor
    · rcases hor with hxU | hxV
      · rw [hxU] at hne ⊢
        have : cU < cV:=by omega
        exact min_eq_left (le_of_lt this)
      · rw [hxV] at hne ⊢
        have : cV < cU:=by omega
        exact min_eq_right (le_of_lt this)
    · rfl
 have hmem_max : max cU cV ∈ Finset.univ.image (cId n U V inI):=by
  rcases max_choice cU cV with hm | hm
  · rw [hm]; exact Finset.mem_image.mpr ⟨ub,Finset.mem_univ _,rfl⟩
  · rw [hm]; exact Finset.mem_image.mpr ⟨vb,Finset.mem_univ _,rfl⟩
 unfold compCount
 rw [himg,Finset.card_erase_add_one hmem_max]
theorem compCount_add_selCount {U V : Fin m→ ℕ} (hVE : ValidEdges n U V)
 {inI : Fin m→ Bool} (hacyc : (sGr n U V inI).IsAcyclic) :
 compCount n U V inI+selCount inI=n:=by
 generalize hk : selCount inI=k
 induction k generalizing inI with
 | zero =>
  have hall : ∀ i,inI i=false:=by
   intro i
   by_contra h
   have ht : inI i=true:=by cases hi : inI i <;> simp_all
   have hpos : 0 < selCount inI:=Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩
   omega
  have hcomp : ∀ x : Fin n,cId n U V inI x=x.val:=by
   intro x
   rcases compId_reachable U V inI x with ⟨z,hrz,hcz⟩
   have hxz : x=z:=by
    rcases hrz with ⟨w⟩
    cases w with
    | nil=>rfl
    | cons hadj _ =>
     rcases hadj with ⟨_,i,hi,_⟩
     rw [hall i] at hi; simp at hi
   rw [hcz,hxz]
  unfold compCount
  have heq : Finset.univ.image (cId n U V inI)=Finset.univ.image (fun x : Fin n=>x.val):=by
   ext a; simp [hcomp]
  rw [heq,Finset.card_image_of_injective _ Fin.val_injective,Finset.card_univ,Fintype.card_fin]
  omega
 | succ k ih =>
  have hpos : 0 < selCount inI:=by omega
  obtain ⟨a,ha_mem⟩:=Finset.card_pos.mp hpos
  have ha : inI a=true:=(Finset.mem_filter.mp ha_mem).2
  let inI':=eraseEdge inI a
  have hacyc' : (sGr n U V inI').IsAcyclic:=by
   intro v c hc
   exact hacyc (c.mapLe (subGraph_erase_le U V inI a)) (hc.mapLe (subGraph_erase_le U V inI a))
  have hsel' : selCount inI'=k:=by
   have hfil : (Finset.univ.filter fun i : Fin m=>inI' i=true) =
    (Finset.univ.filter fun i : Fin m=>inI i=true).erase a:=by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,inI',eraseEdge]
    by_cases hia : i=a <;> simp [hia]
   unfold selCount at hk ⊢
   rw [hfil]
   have:=Finset.card_erase_add_one ha_mem
   omega
  have hih:=ih hacyc' hsel'
  have hdis : cId n U V inI' ⟨U a,(hVE.1 a).1.trans (hVE.1 a).2⟩ ≠
   cId n U V inI' ⟨V a,(hVE.1 a).2⟩:=by
   intro heq
   exact not_reachable_erase_of_isAcyclic hVE hacyc ha ((compId_eq_iff U V inI' _ _).mp heq)
  have hins : insertEdge inI' a=inI:=by
   funext i; simp only [insertEdge,inI',eraseEdge]
   by_cases hia : i=a
   · subst hia; simp [ha]
   · simp [hia]
  have hstep:=compCount_insert_of_ne hVE hdis
  rw [hins] at hstep
  omega
lemma compCount_le_of_reachable_imp {U V : Fin m→ ℕ} {I₁ I₂ : Fin m→ Bool}
 (himp : ∀ x y : Fin n,(sGr n U V I₁).Reachable x y→ (sGr n U V I₂).Reachable x y) :
 compCount n U V I₂≤ compCount n U V I₁:=by
 unfold compCount
 have hwd : ∀ x y : Fin n,cId n U V I₁ x=cId n U V I₁ y → cId n U V I₂ x=cId n U V I₂ y:=fun x y h =>
  (compId_eq_iff U V I₂ x y).mpr (himp x y ((compId_eq_iff U V I₁ x y).mp h))
 let f : ℕ→ ℕ:=fun c =>
  if h : ∃ x : Fin n,cId n U V I₁ x=c then cId n U V I₂ (Classical.choose h) else 0
 have hsub : Finset.univ.image (cId n U V I₂) ⊆ (Finset.univ.image (cId n U V I₁)).image f:=by
  intro k hk
  rcases Finset.mem_image.mp hk with ⟨x,_,rfl⟩
  refine Finset.mem_image.mpr ⟨cId n U V I₁ x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩,?_⟩
  have hex : ∃ y : Fin n,cId n U V I₁ y=cId n U V I₁ x:=⟨x,rfl⟩
  simp only [f,hex,↓reduceDIte]
  exact hwd (Classical.choose hex) x (Classical.choose_spec hex)
 exact (Finset.card_le_card hsub).trans Finset.card_image_le
lemma reachable_iff_of_imp_and_compCount_eq {U V : Fin m→ ℕ} {I₁ I₂ : Fin m→ Bool}
 (himp : ∀ x y : Fin n,(sGr n U V I₁).Reachable x y→ (sGr n U V I₂).Reachable x y)
 (heq : compCount n U V I₁=compCount n U V I₂) :
 ∀ x y : Fin n,(sGr n U V I₁).Reachable x y↔(sGr n U V I₂).Reachable x y:=by
 intro x y
 refine ⟨himp x y,fun h2=>?_⟩
 rw [← compId_eq_iff] at h2 ⊢
 let S₁:=Finset.univ.image (cId n U V I₁)
 let S₂:=Finset.univ.image (cId n U V I₂)
 let f : ℕ→ ℕ:=fun c =>
  if h : ∃ z : Fin n,cId n U V I₁ z=c then cId n U V I₂ (Classical.choose h) else 0
 have hwd : ∀ a b : Fin n,cId n U V I₁ a=cId n U V I₁ b → cId n U V I₂ a=cId n U V I₂ b:=fun a b h =>
  (compId_eq_iff U V I₂ a b).mpr (himp a b ((compId_eq_iff U V I₁ a b).mp h))
 have hfx : ∀ z : Fin n,f (cId n U V I₁ z)=cId n U V I₂ z:=fun z=>by
  have hex : ∃ w : Fin n,cId n U V I₁ w=cId n U V I₁ z:=⟨z,rfl⟩
  simp only [f,hex,↓reduceDIte]
  exact hwd (Classical.choose hex) z (Classical.choose_spec hex)
 have himg : S₁.image f=S₂:=by
  ext d
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨c,hc,rfl⟩
    rcases Finset.mem_image.mp hc with ⟨z,_,rfl⟩
    rw [hfx z]
    exact Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩
  · intro hd
    rcases Finset.mem_image.mp hd with ⟨z,_,rfl⟩
    exact ⟨cId n U V I₁ z,Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩,hfx z⟩
 have hcard_eq : (S₁.image f).card=S₁.card:=by rw [himg]; exact heq.symm
 have hinj : Set.InjOn f (S₁ : Set ℕ):=Finset.injOn_of_card_image_eq hcard_eq
 exact hinj (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
  (Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩) (by rw [hfx x,hfx y,h2])
lemma selCount_le_of_components {U V : Fin m→ ℕ} (hVE : ValidEdges n U V)
 {inF inJ : Fin m→ Bool}
 (hacycF : (sGr n U V inF).IsAcyclic)
 (hacycJ : (sGr n U V inJ).IsAcyclic)
 (hstay : ∀ i : Fin m,inJ i=true → cId n U V inF ⟨U i,(hVE.1 i).1.trans (hVE.1 i).2⟩ =
  cId n U V inF ⟨V i,(hVE.1 i).2⟩) :
 selCount inJ≤ selCount inF:=by
 have himp : ∀ x y : Fin n,(sGr n U V inJ).Reachable x y→ (sGr n U V inF).Reachable x y:=by
  intro x y ⟨w⟩
  induction w with
  | nil=>exact SimpleGraph.Reachable.refl _
  | @cons u v z hadj _ ih =>
   rcases hadj with ⟨_,i,hi,hor⟩
   have hreach_i:=(compId_eq_iff U V inF _ _).mp (hstay i hi)
   have huv : (sGr n U V inF).Reachable u v:=by
    rcases hor with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have hu : u=⟨U i,(hVE.1 i).1.trans (hVE.1 i).2⟩:=Fin.ext h1.symm
      have hv : v=⟨V i,(hVE.1 i).2⟩:=Fin.ext h2.symm
      rw [hu,hv]; exact hreach_i
    · have hu : u=⟨V i,(hVE.1 i).2⟩:=Fin.ext h2.symm
      have hv : v=⟨U i,(hVE.1 i).1.trans (hVE.1 i).2⟩:=Fin.ext h1.symm
      rw [hu,hv]; exact hreach_i.symm
   exact huv.trans ih
 have hcc:=compCount_le_of_reachable_imp himp
 have h1:=compCount_add_selCount hVE hacycF
 have h2:=compCount_add_selCount hVE hacycJ
 omega
def IsRainbow (C : Fin m→ ℕ) (inI : Fin m→ Bool) : Prop :=
 ∀ i j : Fin m,inI i=true→ inI j=true→ C i=C j→ i=j
def IsRainbowForest (n : ℕ) (U V C : Fin m→ ℕ) (inI : Fin m→ Bool) : Prop :=
 (sGr n U V inI).IsAcyclic∧IsRainbow C inI
def isSource (n : ℕ) (U V : Fin m→ ℕ) (inI : Fin m→ Bool) (comp : Fin n→ ℕ) (e : Fin m) : Bool :=
 if hU : U e < n then
  if hV : V e < n then
   (!inI e) && decide (comp ⟨U e,hU⟩≠comp ⟨V e,hV⟩)
  else false
 else false
def isSink (C : Fin m→ ℕ) (inI : Fin m→ Bool) (e : Fin m) : Bool :=
 (!inI e) && (List.finRange m).all fun a=>(!inI a) || decide (C a≠C e)
def exchAdj (n : ℕ) (U V C : Fin m→ ℕ) (inI : Fin m→ Bool) (u v : Fin m) : Prop :=
 (inI u=false∧inI v=true∧C u=C v) ∨
 (inI u=true∧inI v=false ∧∃ (hU : U v < n) (hV : V v < n),cId n U V inI ⟨U v,hU⟩=cId n U V inI ⟨V v,hV⟩ ∧cId n U V (eraseEdge inI u) ⟨U v,hU⟩≠cId n U V (eraseEdge inI u) ⟨V v,hV⟩)
def bfsRelaxFrom (n : ℕ) (U V C : Fin m→ ℕ) (inI : Fin m→ Bool) (comp : Fin n→ ℕ)
 (d : ℕ) (u : Fin m) (st : (Fin m→ ℕ) × (Fin m→ ℕ)) : (Fin m→ ℕ) × (Fin m→ ℕ) :=
 if st.1 u=d then
  if inI u=false then
   (List.finRange m).foldl (fun s a =>
    if inI a=true∧C u=C a∧s.1 a=m+1 then
     (fun x=>if x=a then d+1 else s.1 x,
      fun x=>if x=a then u.val else s.2 x)
    else s) st
  else
   let compNo:=cId n U V (eraseEdge inI u)
   (List.finRange m).foldl (fun s b =>
    if hU : U b < n then
     if hV : V b < n then
      if inI b=false∧comp ⟨U b,hU⟩=comp ⟨V b,hV⟩ ∧compNo ⟨U b,hU⟩≠compNo ⟨V b,hV⟩∧s.1 b=m+1 then
       (fun x=>if x=b then d+1 else s.1 x,
        fun x=>if x=b then u.val else s.2 x)
      else s
     else s
    else s) st
 else st
def bfsLevel (n : ℕ) (U V C : Fin m→ ℕ) (inI : Fin m→ Bool) (comp : Fin n→ ℕ)
 (d : ℕ) (st : (Fin m→ ℕ) × (Fin m→ ℕ)) : (Fin m→ ℕ) × (Fin m→ ℕ) :=
 (List.finRange m).foldl (fun s u=>bfsRelaxFrom n U V C inI comp d u s) st
def bfsInit (n : ℕ) (U V : Fin m→ ℕ) (inI : Fin m→ Bool) (comp : Fin n→ ℕ) :
 (Fin m→ ℕ) × (Fin m→ ℕ) :=
 (fun e=>if isSource n U V inI comp e then 0 else m+1,fun _=>m)
def bfsRunAux (n : ℕ) (U V C : Fin m→ ℕ) (inI : Fin m→ Bool) (comp : Fin n→ ℕ) :
 ℕ→ (Fin m→ ℕ) × (Fin m→ ℕ)
 | 0=>bfsInit n U V inI comp
 | d+1=>bfsLevel n U V C inI comp d (bfsRunAux n U V C inI comp d)
def bRn (n : ℕ) (U V C : Fin m→ ℕ) (inI : Fin m→ Bool) (comp : Fin n→ ℕ) :
 (Fin m→ ℕ) × (Fin m→ ℕ) :=
 bfsRunAux n U V C inI comp m
def bestSink (C : Fin m→ ℕ) (inI : Fin m→ Bool) (dist : Fin m→ ℕ) : Option (Fin m) :=
 ((List.finRange m).foldl (fun best e =>
  if isSink C inI e=true∧dist e < best.2 then (some e,dist e) else best)
  (none,m+1)).1
def flipChain (dist par : Fin m→ ℕ) : ℕ→ Fin m→ (Fin m→ Bool)→ (Fin m→ Bool)
 | 0,cur,inI=>fun x=>if x=cur then !inI x else inI x
 | k+1,cur,inI =>
  let inI':=fun x=>if x=cur then !inI x else inI x
  if dist cur=0 then inI'
  else if h : par cur < m then flipChain dist par k ⟨par cur,h⟩ inI'
  else inI'
def aSt (n : ℕ) (U V C : Fin m→ ℕ) (inI : Fin m→ Bool) : Fin m→ Bool :=
 let comp:=cId n U V inI
 let res:=bRn n U V C inI comp
 match bestSink C inI res.1 with
 | none=>inI
 | some t=>flipChain res.1 res.2 (res.1 t) t inI
def mIn (n : ℕ) (U V C : Fin m→ ℕ) : Fin m→ Bool :=
 (aSt n U V C)^[n] (fun _=>false)
structure BfsInv (n : ℕ) (U V C : Fin m→ ℕ) (inI : Fin m→ Bool)
 (d : ℕ) (st : (Fin m→ ℕ) × (Fin m→ ℕ)) : Prop where
 dist_le : ∀ x : Fin m,st.1 x≤ d∨st.1 x=m+1
 zero_iff : ∀ x : Fin m,st.1 x=0↔isSource n U V inI (cId n U V inI) x=true
 par_spec : ∀ x : Fin m,0 < st.1 x→ st.1 x < m+1 → ∃ h : st.2 x < m,st.1 ⟨st.2 x,h⟩+1=st.1 x∧exchAdj n U V C inI ⟨st.2 x,h⟩ x
 no_skip : ∀ u v : Fin m,st.1 u < d→ exchAdj n U V C inI u v→ st.1 v≤ st.1 u+1
lemma bfsInit_inv (U V C : Fin m→ ℕ) (inI : Fin m→ Bool) :
 BfsInv n U V C inI 0 (bfsInit n U V inI (cId n U V inI)) where
 dist_le x:=by
  unfold bfsInit; dsimp only; split_ifs <;> [exact Or.inl le_rfl; exact Or.inr rfl]
 zero_iff x:=by
  unfold bfsInit; dsimp only; split_ifs with h <;> simp [h]
 par_spec x hpos hlt:=by
  unfold bfsInit at hpos hlt; dsimp only at hpos hlt; split_ifs at hpos hlt <;> omega
 no_skip _ _ hlt _:=by omega
lemma bfsRelaxFrom_preserves (U V C : Fin m→ ℕ) (inI : Fin m→ Bool)
 {d : ℕ} (hd : d < m) (u : Fin m)
 {st : (Fin m→ ℕ) × (Fin m→ ℕ)}
 (h1 : ∀ x,st.1 x≤ d+1∨st.1 x=m+1)
 (h2 : ∀ x,st.1 x=0↔isSource n U V inI (cId n U V inI) x=true)
 (h3 : ∀ x,0 < st.1 x→ st.1 x < m+1 → ∃ h : st.2 x < m,st.1 ⟨st.2 x,h⟩+1=st.1 x∧exchAdj n U V C inI ⟨st.2 x,h⟩ x) :
 let st':=bfsRelaxFrom n U V C inI (cId n U V inI) d u st
 (∀ x,st'.1 x≤ d+1∨st'.1 x=m+1) ∧(∀ x,st'.1 x=0↔isSource n U V inI (cId n U V inI) x=true) ∧(∀ x,0 < st'.1 x→ st'.1 x < m+1 → ∃ h : st'.2 x < m,st'.1 ⟨st'.2 x,h⟩+1=st'.1 x∧exchAdj n U V C inI ⟨st'.2 x,h⟩ x) ∧(∀ x,st.1 x < m+1→ st'.1 x=st.1 x∧st'.2 x=st.2 x) ∧(∀ x,st.1 x=m+1→ st'.1 x=d+1∨st'.1 x=m+1) ∧(st.1 u=d→ ∀ v,exchAdj n U V C inI u v→ st'.1 v≤ d+1):=by
 have hfold : ∀ (P : Fin m→ Prop) [DecidablePred P] (hP : ∀ v,P v→ exchAdj n U V C inI u v)
  (hu : st.1 u=d) (L : List (Fin m)),
  let st':=L.foldl (fun (s : (Fin m→ ℕ) × (Fin m→ ℕ)) v =>
   if P v∧s.1 v=m+1 then
    (fun x=>if x=v then d+1 else s.1 x,
     fun x=>if x=v then u.val else s.2 x)
   else s) st
  (∀ x,st'.1 x≤ d+1∨st'.1 x=m+1) ∧(∀ x,st'.1 x=0↔isSource n U V inI (cId n U V inI) x=true) ∧(∀ x,0 < st'.1 x→ st'.1 x < m+1 → ∃ h : st'.2 x < m,st'.1 ⟨st'.2 x,h⟩+1=st'.1 x∧exchAdj n U V C inI ⟨st'.2 x,h⟩ x) ∧(∀ x,st.1 x < m+1→ st'.1 x=st.1 x∧st'.2 x=st.2 x) ∧(∀ x,st.1 x=m+1→ st'.1 x=d+1∨st'.1 x=m+1) ∧(∀ v ∈ L,P v→ st'.1 v≤ d+1):=by
  intro P _ hP hu L
  induction L generalizing st with
  | nil =>
   refine ⟨h1,h2,h3,fun _ _=>⟨rfl,rfl⟩,fun _ hx=>Or.inr hx,fun _ hm=>by simp at hm⟩
  | cons a rest ih =>
   dsimp only [List.foldl_cons]
   by_cases hcond : P a∧st.1 a=m+1
   · let st1 : (Fin m→ ℕ) × (Fin m→ ℕ) :=
      (fun x=>if x=a then d+1 else st.1 x,
       fun x=>if x=a then u.val else st.2 x)
     have hst1_eq : (if P a∧st.1 a=m+1 then st1 else st)=st1:=if_pos hcond
     rw [hst1_eq]
     have h1' : ∀ x,st1.1 x≤ d+1∨st1.1 x=m+1:=fun x=>by
      dsimp only [st1]; split_ifs <;> [exact Or.inl le_rfl; exact h1 x]
     have h2' : ∀ x,st1.1 x=0↔isSource n U V inI (cId n U V inI) x=true:=fun x=>by
      dsimp only [st1]; split_ifs with hx
      · subst hx; have h0:=(h2 x).not.mp (by omega); simp [h0]
      · exact h2 x
     have h3' : ∀ x,0 < st1.1 x→ st1.1 x < m+1 → ∃ h : st1.2 x < m,st1.1 ⟨st1.2 x,h⟩+1=st1.1 x ∧exchAdj n U V C inI ⟨st1.2 x,h⟩ x:=by
      intro x hpos hlt
      dsimp only [st1] at hpos hlt ⊢
      by_cases hx : x=a
      · subst hx
        simp only [↓reduceIte] at hpos hlt ⊢
        refine ⟨u.isLt,?_,hP x hcond.1⟩
        have hua : u≠x:=fun h=>by rw [h] at hu; omega
        simp [hua,hu]
      · simp only [hx,↓reduceIte] at hpos hlt ⊢
        rcases h3 x hpos hlt with ⟨h,heq,hadj⟩
        refine ⟨h,?_,hadj⟩
        have hne : (⟨st.2 x,h⟩ : Fin m)≠a:=fun he=>by
         rw [he] at heq; omega
        simp [hne,heq]
     have hu' : st1.1 u=d:=by
      dsimp only [st1]
      have hua : u≠a:=fun h=>by rw [h] at hu; omega
      simp [hua,hu]
     have hpres1 : ∀ x,st.1 x < m+1→ st1.1 x=st.1 x∧st1.2 x=st.2 x:=fun x hx=>by
      have hxa : x≠a:=fun h=>by rw [h] at hx; omega
      simp [st1,hxa]
     obtain ⟨r1,r2,r3,r4,r4b,r5⟩:=ih h1' h2' h3' hu'
     refine ⟨r1,r2,r3,fun x hx=>?_,fun x hx=>?_,fun v hv hPv=>?_⟩
     · have hlt1 : st1.1 x < m+1:=by rw [(hpres1 x hx).1]; exact hx
       exact ⟨(r4 x hlt1).1.trans (hpres1 x hx).1,(r4 x hlt1).2.trans (hpres1 x hx).2⟩
     · by_cases hxa : x=a
       · subst hxa
         have ha1 : st1.1 x=d+1:=by simp [st1]
         have hlt1 : st1.1 x < m+1:=by omega
         exact Or.inl ((r4 x hlt1).1.trans ha1)
       · have hx1 : st1.1 x=m+1:=by simp [st1,hxa,hx]
         exact r4b x hx1
     · rcases List.mem_cons.mp hv with rfl | hrest
       · have ha1 : st1.1 v=d+1:=by simp [st1]
         have hlt1 : st1.1 v < m+1:=by omega
         rw [(r4 v hlt1).1,ha1]
       · exact r5 v hrest hPv
   · rw [if_neg hcond]
     obtain ⟨r1,r2,r3,r4,r4b,r5⟩:=ih h1 h2 h3 hu
     refine ⟨r1,r2,r3,r4,r4b,fun v hv hPv=>?_⟩
     rcases List.mem_cons.mp hv with rfl | hrest
     · have hne : st.1 v≠m+1:=fun h=>hcond ⟨hPv,h⟩
       have hle : st.1 v≤ d+1:=(h1 v).resolve_right hne
       have hlt : st.1 v < m+1:=by omega
       rw [(r4 v hlt).1]; exact hle
     · exact r5 v hrest hPv
 unfold bfsRelaxFrom
 by_cases hud : st.1 u=d
 · rw [if_pos hud]
   by_cases hiu : inI u=false
   · rw [if_pos hiu]
     let P : Fin m→ Prop:=fun a=>inI a=true∧C u=C a
     have hP : ∀ v,P v→ exchAdj n U V C inI u v:=fun v hv=>Or.inl ⟨hiu,hv.1,hv.2⟩
     obtain ⟨r1,r2,r3,r4,r4b,r5⟩:=hfold P hP hud (List.finRange m)
     have heq_fold : (List.finRange m).foldl (fun (s : (Fin m→ ℕ) × (Fin m→ ℕ)) a =>
      if inI a=true∧C u=C a∧s.1 a=m+1 then
       (fun x=>if x=a then d+1 else s.1 x,
        fun x=>if x=a then u.val else s.2 x)
      else s) st =
      (List.finRange m).foldl (fun (s : (Fin m→ ℕ) × (Fin m→ ℕ)) a =>
       if P a∧s.1 a=m+1 then
        (fun x=>if x=a then d+1 else s.1 x,
         fun x=>if x=a then u.val else s.2 x)
       else s) st:=by
      congr 1; funext s a; simp [P,and_assoc]
     rw [heq_fold]
     refine ⟨r1,r2,r3,r4,r4b,fun _ v hadj=>?_⟩
     rcases hadj with ⟨_,h1v,h2v⟩ | ⟨ht,_⟩
     · exact r5 v (List.mem_finRange v) ⟨h1v,h2v⟩
     · rw [hiu] at ht; simp at ht
   · rw [if_neg hiu]
     have hiuT : inI u=true:=by cases hu : inI u <;> simp_all
     let comp:=cId n U V inI
     let compNo:=cId n U V (eraseEdge inI u)
     let P : Fin m→ Prop:=fun b =>
      ∃ (hU : U b < n) (hV : V b < n),inI b=false∧comp ⟨U b,hU⟩=comp ⟨V b,hV⟩∧compNo ⟨U b,hU⟩≠compNo ⟨V b,hV⟩
     have hP : ∀ v,P v→ exchAdj n U V C inI u v:=fun v ⟨hU,hV,hb,h1c,h2c⟩ =>
      Or.inr ⟨hiuT,hb,hU,hV,h1c,h2c⟩
     classical
     obtain ⟨r1,r2,r3,r4,r4b,r5⟩:=hfold P hP hud (List.finRange m)
     have heq_fold : (List.finRange m).foldl (fun (s : (Fin m→ ℕ) × (Fin m→ ℕ)) b =>
      if hU : U b < n then
       if hV : V b < n then
        if inI b=false∧comp ⟨U b,hU⟩=comp ⟨V b,hV⟩ ∧compNo ⟨U b,hU⟩≠compNo ⟨V b,hV⟩∧s.1 b=m+1 then
         (fun x=>if x=b then d+1 else s.1 x,
          fun x=>if x=b then u.val else s.2 x)
        else s
       else s
      else s) st =
      (List.finRange m).foldl (fun (s : (Fin m→ ℕ) × (Fin m→ ℕ)) b =>
       if P b∧s.1 b=m+1 then
        (fun x=>if x=b then d+1 else s.1 x,
         fun x=>if x=b then u.val else s.2 x)
       else s) st:=by
      congr 1; funext s b
      by_cases hU : U b < n
      · by_cases hV : V b < n
        · simp only [hU,hV,↓reduceDIte]
          have hiff : (inI b=false∧comp ⟨U b,hU⟩=comp ⟨V b,hV⟩ ∧compNo ⟨U b,hU⟩≠compNo ⟨V b,hV⟩∧s.1 b=m+1)↔(P b∧s.1 b=m+1) :=
           ⟨fun ⟨h1',h2',h3',h4'⟩=>⟨⟨hU,hV,h1',h2',h3'⟩,h4'⟩,
            fun ⟨⟨_,_,h1',h2',h3'⟩,h4'⟩=>⟨h1',h2',h3',h4'⟩⟩
          by_cases hc : P b∧s.1 b=m+1
          · rw [if_pos (hiff.mpr hc),if_pos hc]
          · rw [if_neg (fun h=>hc (hiff.mp h)),if_neg hc]
        · have hnp : ¬ P b:=by rintro ⟨_,hv',_⟩; exact hV hv'
          rw [dif_pos hU,dif_neg hV,if_neg (fun h=>hnp h.1)]
      · have hnp : ¬ P b:=by rintro ⟨hu',_⟩; exact hU hu'
        rw [dif_neg hU,if_neg (fun h=>hnp h.1)]
     rw [heq_fold]
     refine ⟨r1,r2,r3,r4,r4b,fun _ v hadj=>?_⟩
     rcases hadj with ⟨hf,_⟩ | ⟨_,hb,hU,hV,h1c,h2c⟩
     · rw [hiuT] at hf; simp at hf
     · exact r5 v (List.mem_finRange v) ⟨hU,hV,hb,h1c,h2c⟩
 · rw [if_neg hud]
   exact ⟨h1,h2,h3,fun _ _=>⟨rfl,rfl⟩,fun _ hx=>Or.inr hx,fun h=>absurd h hud⟩
lemma bfsLevel_inv (U V C : Fin m→ ℕ) (inI : Fin m→ Bool)
 {d : ℕ} (hd : d < m) {st : (Fin m→ ℕ) × (Fin m→ ℕ)}
 (hinv : BfsInv n U V C inI d st) :
 BfsInv n U V C inI (d+1) (bfsLevel n U V C inI (cId n U V inI) d st):=by
 have hfold : ∀ (L : List (Fin m)) (s : (Fin m→ ℕ) × (Fin m→ ℕ)),(∀ x,s.1 x≤ d+1∨s.1 x=m+1) → (∀ x,s.1 x=0↔isSource n U V inI (cId n U V inI) x=true) → (∀ x,0 < s.1 x→ s.1 x < m+1 → ∃ h : s.2 x < m,s.1 ⟨s.2 x,h⟩+1=s.1 x∧exchAdj n U V C inI ⟨s.2 x,h⟩ x) →
  let s':=L.foldl (fun cur u=>bfsRelaxFrom n U V C inI (cId n U V inI) d u cur) s
  (∀ x,s'.1 x≤ d+1∨s'.1 x=m+1) ∧(∀ x,s'.1 x=0↔isSource n U V inI (cId n U V inI) x=true) ∧(∀ x,0 < s'.1 x→ s'.1 x < m+1 → ∃ h : s'.2 x < m,s'.1 ⟨s'.2 x,h⟩+1=s'.1 x∧exchAdj n U V C inI ⟨s'.2 x,h⟩ x) ∧(∀ x,s.1 x < m+1→ s'.1 x=s.1 x∧s'.2 x=s.2 x) ∧(∀ x,s.1 x=m+1→ s'.1 x=d+1∨s'.1 x=m+1) ∧(∀ u ∈ L,s.1 u=d→ ∀ v,exchAdj n U V C inI u v→ s'.1 v≤ d+1):=by
  intro L
  induction L with
  | nil =>
   intro s h1 h2 h3
   exact ⟨h1,h2,h3,fun _ _=>⟨rfl,rfl⟩,fun _ hx=>Or.inr hx,fun _ hm=>by simp at hm⟩
  | cons u rest ih =>
   intro s h1 h2 h3
   dsimp only [List.foldl_cons]
   obtain ⟨a1,a2,a3,a4,a4b,a5⟩:=bfsRelaxFrom_preserves U V C inI hd u h1 h2 h3
   obtain ⟨b1,b2,b3,b4,b4b,b5⟩:=ih _ a1 a2 a3
   refine ⟨b1,b2,b3,?_,?_,?_⟩
   · intro x hx
     have h1':=a4 x hx
     have h2':=b4 x (by rw [h1'.1]; exact hx)
     exact ⟨h2'.1.trans h1'.1,h2'.2.trans h1'.2⟩
   · intro x hx
     rcases a4b x hx with h1' | h1'
     · exact Or.inl ((b4 x (by omega)).1.trans h1')
     · exact b4b x h1'
   · intro w hw hwd v hadj
     rcases List.mem_cons.mp hw with rfl | hrest
     · have hle:=a5 hwd v hadj
       rw [(b4 v (by omega)).1]; exact hle
     · have hwd' : (bfsRelaxFrom n U V C inI (cId n U V inI) d u s).1 w=d:=by
        rw [(a4 w (by omega)).1,hwd]
       exact b5 w hrest hwd' v hadj
 have h1_init : ∀ x,st.1 x≤ d+1∨st.1 x=m+1:=fun x =>
  (hinv.dist_le x).imp (fun h=>Nat.le_succ_of_le h) id
 obtain ⟨r1,r2,r3,r4,r4b,r5⟩:=hfold (List.finRange m) st h1_init hinv.zero_iff hinv.par_spec
 refine ⟨r1,r2,r3,?_⟩
 intro u v hu hadj
 unfold bfsLevel at hu ⊢
 have hsu : st.1 u≤ d:=by
  rcases hinv.dist_le u with hle | heq
  · exact hle
  · rcases r4b u heq with h' | h' <;> omega
 have hequ : (List.foldl (fun cur u=>bfsRelaxFrom n U V C inI (cId n U V inI) d u cur) st (List.finRange m)).1 u=st.1 u :=
  (r4 u (by omega)).1
 rcases Nat.lt_or_eq_of_le hsu with hlt | heqd
 · have hsv:=hinv.no_skip u v hlt hadj
   rw [(r4 v (by omega)).1,hequ]
   exact hsv
 · rw [hequ,heqd]
   exact r5 u (List.mem_finRange u) heqd v hadj
lemma bfsRunAux_inv (U V C : Fin m→ ℕ) (inI : Fin m→ Bool) :
 ∀ d≤ m,BfsInv n U V C inI d (bfsRunAux n U V C inI (cId n U V inI) d)
 | 0,_=>bfsInit_inv U V C inI
 | d+1,hd=>bfsLevel_inv U V C inI (by omega) (bfsRunAux_inv U V C inI d (by omega))
lemma bfsRun_inv (U V C : Fin m→ ℕ) (inI : Fin m→ Bool) :
 BfsInv n U V C inI m (bRn n U V C inI (cId n U V inI)) :=
 bfsRunAux_inv U V C inI m le_rfl
lemma bfsRun_dist_lt_m (U V C : Fin m→ ℕ) (inI : Fin m→ Bool) :
 let res:=bRn n U V C inI (cId n U V inI)
 ∀ x : Fin m,res.1 x < m+1→ res.1 x < m:=by
 intro res x hx
 have hinv : BfsInv n U V C inI m res:=bfsRun_inv (n:=n) U V C inI
 by_contra hge
 have heq : res.1 x=m:=by omega
 have hex : ∀ k≤ m,∃ y : Fin m,res.1 y=m - k:=by
  intro k
  induction k with
  | zero=>intro _; exact ⟨x,by simpa using heq⟩
  | succ k ih =>
   intro hk
   obtain ⟨y,hy⟩:=ih (by omega)
   have hpos : 0 < res.1 y:=by omega
   have hlt : res.1 y < m+1:=by omega
   obtain ⟨hp,hprev,_⟩:=hinv.par_spec y hpos hlt
   exact ⟨⟨res.2 y,hp⟩,by omega⟩
 choose f hf using hex
 let g : Fin (m+1)→ Fin m:=fun i=>f i.val (Nat.le_of_lt_succ i.isLt)
 have hinj : Function.Injective g:=by
  intro i j hij
  have h1:=hf i.val (Nat.le_of_lt_succ i.isLt)
  have h2:=hf j.val (Nat.le_of_lt_succ j.isLt)
  have h3 : res.1 (g i)=res.1 (g j):=congrArg res.1 hij
  dsimp [g] at h3
  have:=i.isLt; have:=j.isLt
  exact Fin.ext (by omega)
 have hcard:=Fintype.card_le_of_injective g hinj
 simp only [Fintype.card_fin] at hcard
 omega
lemma bfsRun_closed (U V C : Fin m→ ℕ) (inI : Fin m→ Bool) :
 let res:=bRn n U V C inI (cId n U V inI)
 ∀ u v : Fin m,res.1 u < m+1→ exchAdj n U V C inI u v→ res.1 v≤ res.1 u+1:=by
 intro res u v hu hadj
 have hlt:=bfsRun_dist_lt_m (n:=n) U V C inI u hu
 exact (bfsRun_inv (n:=n) U V C inI).no_skip u v hlt hadj
lemma bestSink_spec (C : Fin m→ ℕ) (inI : Fin m→ Bool) (dist : Fin m→ ℕ) :
 (∀ t : Fin m,bestSink C inI dist=some t → isSink C inI t=true∧dist t < m+1 ∧∀ e : Fin m,isSink C inI e=true→ dist t≤ dist e) ∧(bestSink C inI dist=none → ∀ e : Fin m,isSink C inI e=true→ m+1≤ dist e):=by
 have hfold : ∀ (L : List (Fin m)) (acc : Option (Fin m) × ℕ),(∀ t,acc.1=some t→ isSink C inI t=true∧dist t=acc.2∧acc.2 < m+1) → (acc.1=none→ acc.2=m+1) →
  let res:=L.foldl (fun best e =>
   if isSink C inI e=true∧dist e < best.2 then (some e,dist e) else best) acc
  (∀ t,res.1=some t→ isSink C inI t=true∧dist t=res.2∧res.2 < m+1) ∧(res.1=none→ res.2=m+1) ∧res.2≤ acc.2 ∧(∀ e ∈ L,isSink C inI e=true→ res.2≤ dist e):=by
  intro L
  induction L with
  | nil =>
   intro acc h1 h2
   exact ⟨h1,h2,le_rfl,fun _ hm=>by simp at hm⟩
  | cons e rest ih =>
   intro acc h1 h2
   dsimp only [List.foldl_cons]
   by_cases hc : isSink C inI e=true∧dist e < acc.2
   · rw [if_pos hc]
     have hacc_le : acc.2≤ m+1:=by
      cases h : acc.1 with
      | none=>exact le_of_eq (h2 h)
      | some t=>exact le_of_lt (h1 t h).2.2
     have h1' : ∀ t,some e=some t→ isSink C inI t=true∧dist t=dist e∧dist e < m+1:=by
      rintro t h; cases h; exact ⟨hc.1,rfl,by omega⟩
     have h2' : some e=none→ dist e=m+1:=fun h=>by cases h
     obtain ⟨r1,r2,r3,r4⟩:=ih (some e,dist e) h1' h2'
     refine ⟨r1,r2,r3.trans (le_of_lt hc.2),fun x hx hs=>?_⟩
     rcases List.mem_cons.mp hx with rfl | hrest
     · exact r3
     · exact r4 x hrest hs
   · rw [if_neg hc]
     obtain ⟨r1,r2,r3,r4⟩:=ih acc h1 h2
     refine ⟨r1,r2,r3,fun x hx hs=>?_⟩
     rcases List.mem_cons.mp hx with rfl | hrest
     · have hge : acc.2≤ dist x:=by
        by_contra hlt; exact hc ⟨hs,Nat.lt_of_not_ge hlt⟩
       exact r3.trans hge
     · exact r4 x hrest hs
 obtain ⟨r1,r2,_,r4⟩:=hfold (List.finRange m) (none,m+1)
  (fun _ h=>by cases h) (fun _=>rfl)
 unfold bestSink
 constructor
 · intro t ht
   obtain ⟨hs,hdeq,hlt⟩:=r1 t ht
   refine ⟨hs,hdeq ▸ hlt,fun e he=>hdeq ▸ r4 e (List.mem_finRange e) he⟩
 · intro hnone e he
   have hval:=r2 hnone
   have hle:=r4 e (List.mem_finRange e) he
   omega
lemma isSink_iff (C : Fin m→ ℕ) (inI : Fin m→ Bool) (e : Fin m) :
 isSink C inI e=true↔inI e=false∧∀ a : Fin m,inI a=true→ C a≠C e:=by
 unfold isSink
 simp only [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,List.mem_finRange,true_implies,Bool.or_eq_true,decide_eq_true_eq]
 constructor
 · rintro ⟨he,hall⟩
   refine ⟨he,fun a ha=>?_⟩
   rcases hall a with h | h
   · rw [ha] at h; simp at h
   · exact h
 · rintro ⟨he,hall⟩
   refine ⟨he,fun a=>?_⟩
   cases ha : inI a
   · exact Or.inl rfl
   · exact Or.inr (hall a ha)
lemma isSource_iff {U V : Fin m→ ℕ} (hVE : ValidEdges n U V) (inI : Fin m→ Bool) (e : Fin m) :
 isSource n U V inI (cId n U V inI) e=true ↔
  inI e=false ∧cId n U V inI ⟨U e,(hVE.1 e).1.trans (hVE.1 e).2⟩ ≠
  cId n U V inI ⟨V e,(hVE.1 e).2⟩:=by
 unfold isSource
 have hU : U e < n:=(hVE.1 e).1.trans (hVE.1 e).2
 have hV : V e < n:=(hVE.1 e).2
 simp [hU,hV]
lemma exists_shortest_path {U V C : Fin m→ ℕ} (hVE : ValidEdges n U V)
 {inI : Fin m→ Bool} {t : Fin m}
 (ht : bestSink C inI (bRn n U V C inI (cId n U V inI)).1=some t) :
 let res:=bRn n U V C inI (cId n U V inI)
 let L:=res.1 t
 ∃ (k : ℕ) (_hL : L=2*k) (P : Fin (L+1)→ Fin m),P ⟨L,Nat.lt_succ_self L⟩=t ∧(∀ i : Fin (L+1),res.1 (P i)=i.val) ∧(∀ i : Fin L,exchAdj n U V C inI (P i.castSucc) (P i.succ)) ∧(∀ i : Fin (L+1),inI (P i)=decide (i.val % 2=1)) ∧Function.Injective P ∧(∀ x : Fin m,flipChain res.1 res.2 L t inI x =
  if x ∈ Set.range P then !inI x else inI x):=by
 intro res L
 have hinv : BfsInv n U V C inI m res:=bfsRun_inv (n:=n) U V C inI
 obtain ⟨ht_sink,ht_lt,_⟩:=(bestSink_spec C inI res.1).1 t ht
 have hchain : ∀ (d : ℕ) (cur : Fin m),res.1 cur=d→ d < m+1 → ∃ P : Fin (d+1)→ Fin m,P ⟨d,Nat.lt_succ_self d⟩=cur ∧(∀ i : Fin (d+1),res.1 (P i)=i.val) ∧(∀ i : Fin d,exchAdj n U V C inI (P i.castSucc) (P i.succ)) ∧(∀ (in0 : Fin m→ Bool) (x : Fin m),flipChain res.1 res.2 d cur in0 x=if x ∈ Set.range P then !in0 x else in0 x):=by
  intro d
  induction d with
  | zero =>
   intro cur hcur _
   refine ⟨fun _=>cur,rfl,fun i=>by dsimp only; rw [hcur]; have:=i.isLt; omega,fun i=>Fin.elim0 i,?_⟩
   intro in0 x
   simp only [flipChain,Set.mem_range,exists_const]
   by_cases hx : x=cur
   · subst hx; simp
   · simp [Ne.symm hx,hx]
  | succ d ih =>
   intro cur hcur hlt
   obtain ⟨hp,hprev,hadj⟩:=hinv.par_spec cur (by omega) (by omega)
   let prev : Fin m:=⟨res.2 cur,hp⟩
   have hprev_eq : res.1 prev=d:=by dsimp only [prev]; omega
   obtain ⟨P₀,hP₀_last,hP₀_dist,hP₀_adj,hP₀_flip⟩:=ih prev hprev_eq (by omega)
   let P : Fin (d+2)→ Fin m:=Fin.snoc P₀ cur
   have hnot_in : cur ∉ Set.range P₀:=by
    rintro ⟨i,hi⟩
    have h1:=hP₀_dist i
    rw [hi,hcur] at h1
    have:=i.isLt; omega
   refine ⟨P,by simp [P,Fin.snoc],?_,?_,?_⟩
   · intro i
     by_cases hi : i.val < d+1
     · have : i=(⟨i.val,hi⟩ : Fin (d+1)).castSucc:=Fin.ext rfl
       rw [this]
       dsimp only [P]
       rw [Fin.snoc_castSucc]
       exact hP₀_dist ⟨i.val,hi⟩
     · have : i=Fin.last (d+1):=Fin.ext (by dsimp [Fin.last]; have:=i.isLt; omega)
       rw [this]; simp [P,Fin.snoc_last,hcur]
   · intro i
     by_cases hi : i.val < d
     · have h1 : i.castSucc=(⟨i.val,hi⟩ : Fin d).castSucc.castSucc:=Fin.ext rfl
       have h2 : i.succ=(⟨i.val,hi⟩ : Fin d).succ.castSucc:=Fin.ext rfl
       rw [h1,h2]; simp only [P,Fin.snoc_castSucc]; exact hP₀_adj ⟨i.val,hi⟩
     · have hlast : i.val=d:=by have:=i.isLt; omega
       have h1 : i.castSucc=(⟨d,Nat.lt_succ_self d⟩ : Fin (d+1)).castSucc:=Fin.ext hlast
       have h2 : i.succ=Fin.last (d+1):=Fin.ext (by dsimp; omega)
       rw [h1,h2]; simp only [P,Fin.snoc_castSucc,Fin.snoc_last,hP₀_last]
       exact hadj
   · intro in0 x
     have hne0 : res.1 cur≠0:=by omega
     dsimp only [flipChain]
     rw [if_neg hne0,dif_pos hp]
     rw [hP₀_flip _ x]
     have hrange : x ∈ Set.range P↔x ∈ Set.range P₀∨x=cur:=by
      constructor
      · rintro ⟨i,rfl⟩
        by_cases hi : i.val < d+1
        · left; exact ⟨⟨i.val,hi⟩,by simp [P,Fin.snoc,hi]; rfl⟩
        · right
          have : i=Fin.last (d+1):=Fin.ext (by dsimp [Fin.last]; have:=i.isLt; omega)
          rw [this]; simp [P,Fin.snoc_last]
      · rintro (⟨i,rfl⟩ | rfl)
        · exact ⟨i.castSucc,by simp [P,Fin.snoc_castSucc]⟩
        · exact ⟨Fin.last (d+1),by simp [P,Fin.snoc_last]⟩
     by_cases hxP : x ∈ Set.range P₀
     · have hxc : x≠cur:=fun h=>hnot_in (h ▸ hxP)
       have hxP' : x ∈ Set.range P:=hrange.mpr (Or.inl hxP)
       simp [hxP,hxP',hxc]
     · by_cases hxc : x=cur
       · subst hxc
         have hxP' : x ∈ Set.range P:=hrange.mpr (Or.inr rfl)
         simp [hxP,hxP']
       · have hxP' : x ∉ Set.range P:=by rw [hrange]; push Not; exact ⟨hxP,hxc⟩
         simp [hxP,hxP',hxc]
 obtain ⟨P,hlast,hdist,hadj,hflip⟩:=hchain L t rfl ht_lt
 have hpar : ∀ i : Fin (L+1),inI (P i)=decide (i.val % 2=1):=by
  intro ⟨j,hj⟩
  induction j with
  | zero =>
   have h0 : res.1 (P ⟨0,hj⟩)=0:=hdist ⟨0,hj⟩
   have hsrc:=(hinv.zero_iff (P ⟨0,hj⟩)).mp h0
   have hf:=((isSource_iff hVE inI (P ⟨0,hj⟩)).mp hsrc).1
   exact hf
  | succ j ih =>
   have hprev:=ih (by omega)
   have hstep:=hadj ⟨j,by omega⟩
   change exchAdj n U V C inI (P ⟨j,by omega⟩) (P ⟨j+1,hj⟩) at hstep
   rcases hstep with ⟨hf,ht',_⟩ | ⟨ht',hf,_⟩
   · rw [hf] at hprev
     have heven : j % 2=0:=by
      have : ¬ j % 2=1:=by simpa using hprev.symm
      omega
     simp [ht',show (j+1) % 2=1 by omega]
   · rw [ht'] at hprev
     have hodd : j % 2=1:=by simpa using hprev.symm
     simp [hf,show (j+1) % 2=0 by omega]
 have hLeven : L % 2=0:=by
  have h1:=hpar ⟨L,Nat.lt_succ_self L⟩
  rw [hlast] at h1
  have hf:=((isSink_iff C inI t).mp ht_sink).1
  rw [hf] at h1
  have : ¬ L % 2=1:=by simpa using h1.symm
  omega
 refine ⟨L / 2,by omega,P,hlast,hdist,hadj,hpar,?_,hflip inI⟩
 intro i j hij
 have h1:=hdist i
 have h2:=hdist j
 rw [hij] at h1
 exact Fin.ext (by omega)
theorem augmentStep_of_some {U V C : Fin m→ ℕ} (hVE : ValidEdges n U V)
 {inI : Fin m→ Bool} (hRF : IsRainbowForest n U V C inI)
 {t : Fin m} (ht : bestSink C inI (bRn n U V C inI (cId n U V inI)).1=some t) :
 IsRainbowForest n U V C (aSt n U V C inI) ∧selCount (aSt n U V C inI)=selCount inI+1:=by
 let res:=bRn n U V C inI (cId n U V inI)
 let L:=res.1 t
 have haug_eq : aSt n U V C inI=flipChain res.1 res.2 L t inI:=by
  unfold aSt; dsimp only; rw [ht]
 rw [haug_eq]
 obtain ⟨k,hL,P,hlast,hdist,hadj,hpar,hinj,hflip⟩:=exists_shortest_path hVE ht
 have hL_eq : res.1 t=2*k:=hL
 have hL_def : L=2*k:=hL
 have hinv : BfsInv n U V C inI m res:=bfsRun_inv (n:=n) U V C inI
 have hclosed : ∀ u v : Fin m,res.1 u < m+1→ exchAdj n U V C inI u v→ res.1 v≤ res.1 u+1 :=
  bfsRun_closed (n:=n) U V C inI
 obtain ⟨ht_sink,ht_lt,ht_min⟩:=(bestSink_spec C inI res.1).1 t ht
 let inI':=flipChain res.1 res.2 L t inI
 let b : Fin (k+1)→ Fin m:=fun j=>P ⟨2*j.val,by omega⟩
 let a : Fin k→ Fin m:=fun r=>P ⟨2*r.val+1,by omega⟩
 have hb_false : ∀ j : Fin (k+1),inI (b j)=false:=fun j=>by
  have:=hpar ⟨2*j.val,by omega⟩; simpa [b] using this
 have ha_true : ∀ r : Fin k,inI (a r)=true:=fun r=>by
  have:=hpar ⟨2*r.val+1,by omega⟩; simpa [a,show (2*r.val+1) % 2=1 by omega] using this
 have ha_inj : Function.Injective a:=fun r₁ r₂ h=>by
  have:=congrArg Fin.val (hinj h); dsimp at this; exact Fin.ext (by omega)
 have hb_inj : Function.Injective b:=fun j₁ j₂ h=>by
  have:=congrArg Fin.val (hinj h); dsimp at this; exact Fin.ext (by omega)
 have hab_ne : ∀ (r : Fin k) (j : Fin (k+1)),a r≠b j:=fun r j h=>by
  have:=congrArg Fin.val (hinj h); dsimp at this; omega
 have hmem_range_iff : ∀ x : Fin m,x ∈ Set.range P↔(∃ r : Fin k,a r=x)∨(∃ j : Fin (k+1),b j=x):=by
  intro x
  constructor
  · rintro ⟨i,rfl⟩
    by_cases he : i.val % 2=0
    · exact Or.inr ⟨⟨i.val / 2,by omega⟩,congrArg P (Fin.ext (by dsimp; omega))⟩
    · exact Or.inl ⟨⟨i.val / 2,by omega⟩,congrArg P (Fin.ext (by dsimp; omega))⟩
  · rintro (⟨r,rfl⟩ | ⟨j,rfl⟩)
    · exact ⟨⟨2*r.val+1,by omega⟩,rfl⟩
    · exact ⟨⟨2*j.val,by omega⟩,rfl⟩
 have hcard : selCount inI'=selCount inI+1:=by
  let S0:=Finset.univ.filter fun x : Fin m=>inI x=true
  let S1:=Finset.univ.filter fun x : Fin m=>inI' x=true
  let Aset : Finset (Fin m):=Finset.univ.image a
  let Bset : Finset (Fin m):=Finset.univ.image b
  have hAsub : Aset ⊆ S0:=by
   intro x hx; rcases Finset.mem_image.mp hx with ⟨r,_,rfl⟩
   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha_true r⟩
  have hBdisj : Disjoint (S0 \ Aset) Bset:=by
   rw [Finset.disjoint_left]
   intro x hx1 hx2
   rcases Finset.mem_image.mp hx2 with ⟨j,_,rfl⟩
   have ht0:=(Finset.mem_filter.mp (Finset.mem_sdiff.mp hx1).1).2
   rw [hb_false j] at ht0; simp at ht0
  have hS1_eq : S1=(S0 \ Aset) ∪ Bset:=by
   ext x
   simp only [S1,S0,Aset,Bset,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,Finset.mem_sdiff,Finset.mem_image]
   have hfx : inI' x=if x ∈ Set.range P then !inI x else inI x:=hflip x
   rw [hfx]
   by_cases hA : ∃ r : Fin k,a r=x
   · rcases hA with ⟨r,rfl⟩
     have hmem : a r ∈ Set.range P:=(hmem_range_iff (a r)).mpr (Or.inl ⟨r,rfl⟩)
     have hnB : ¬ ∃ j : Fin (k+1),b j=a r:=fun ⟨j,hj⟩=>hab_ne r j hj.symm
     rw [if_pos hmem]; simp [ha_true r,hnB]
   · by_cases hB : ∃ j : Fin (k+1),b j=x
     · rcases hB with ⟨j,rfl⟩
       have hmem : b j ∈ Set.range P:=(hmem_range_iff (b j)).mpr (Or.inr ⟨j,rfl⟩)
       rw [if_pos hmem]; simp [hb_false j]
     · have hnmem : x ∉ Set.range P:=by rw [hmem_range_iff x]; exact not_or.mpr ⟨hA,hB⟩
       rw [if_neg hnmem]; simp [hA,hB]
  have hAcard : Aset.card=k:=by
   rw [Finset.card_image_of_injective _ ha_inj,Finset.card_univ,Fintype.card_fin]
  have hBcard : Bset.card=k+1:=by
   rw [Finset.card_image_of_injective _ hb_inj,Finset.card_univ,Fintype.card_fin]
  change S1.card=S0.card+1
  rw [hS1_eq,Finset.card_union_of_disjoint hBdisj,Finset.card_sdiff_of_subset hAsub,hAcard,hBcard]
  have hle : k≤ S0.card:=hAcard ▸ Finset.card_le_card hAsub
  omega
 have hcol_eq : ∀ r : Fin k,C (b r.castSucc)=C (a r):=by
  intro r
  have hstep:=hadj ⟨2*r.val,by omega⟩
  change exchAdj n U V C inI (b r.castSucc) (a r) at hstep
  rcases hstep with ⟨_,_,hc⟩ | ⟨ht',_⟩
  · exact hc
  · rw [hb_false r.castSucc] at ht'; simp at ht'
 have hbk_fresh : ∀ x : Fin m,inI x=true→ C x≠C (b (Fin.last k)):=by
  have hbk_eq : b (Fin.last k)=t:=by
   have heq : (⟨2*(Fin.last k).val,by dsimp [Fin.last]; omega⟩ : Fin (L+1)) =
    ⟨L,Nat.lt_succ_self L⟩:=Fin.ext (by dsimp [Fin.last]; omega)
   exact (congrArg P heq).trans hlast
  rw [hbk_eq]
  exact ((isSink_iff C inI t).mp ht_sink).2
 have hrain' : IsRainbow C inI':=by
  intro x y hx hy hCxy
  have hclass : ∀ z : Fin m,inI' z=true → z=b (Fin.last k)∨(∃ r : Fin k,z=b r.castSucc∧C z=C (a r)) ∨
   (inI z=true∧∀ r : Fin k,z≠a r):=by
   intro z hz
   have hfz : inI' z=if z ∈ Set.range P then !inI z else inI z:=hflip z
   rw [hfz] at hz
   by_cases hA : ∃ r : Fin k,a r=z
   · rcases hA with ⟨r,rfl⟩
     have hmem : a r ∈ Set.range P:=(hmem_range_iff (a r)).mpr (Or.inl ⟨r,rfl⟩)
     rw [if_pos hmem] at hz; simp [ha_true r] at hz
   · by_cases hB : ∃ j : Fin (k+1),b j=z
     · rcases hB with ⟨j,rfl⟩
       by_cases hj : j.val < k
       · right; left
         refine ⟨⟨j.val,hj⟩,congrArg b (Fin.ext rfl),?_⟩
         simpa using hcol_eq ⟨j.val,hj⟩
       · left; exact congrArg b (Fin.ext (by dsimp [Fin.last]; have:=j.isLt; omega))
     · have hnmem : z ∉ Set.range P:=by rw [hmem_range_iff z]; exact not_or.mpr ⟨hA,hB⟩
       rw [if_neg hnmem] at hz
       exact Or.inr (Or.inr ⟨hz,fun r h=>hA ⟨r,h.symm⟩⟩)
  rcases hclass x hx with rfl | ⟨rx,rfl,hCx⟩ | ⟨hxI,hxA⟩ <;>
  rcases hclass y hy with rfl | ⟨ry,rfl,hCy⟩ | ⟨hyI,hyA⟩
  · rfl
  · exfalso; exact hbk_fresh (a ry) (ha_true ry) (hCy.symm.trans hCxy.symm)
  · exfalso; exact hbk_fresh y hyI hCxy.symm
  · exfalso; exact hbk_fresh (a rx) (ha_true rx) (hCx.symm.trans hCxy)
  · have har : a rx=a ry:=hRF.2 (a rx) (a ry) (ha_true rx) (ha_true ry) (hCx.symm.trans (hCxy.trans hCy))
    have : rx=ry:=ha_inj har
    subst this; rfl
  · exfalso
    have heq : a rx=y:=hRF.2 (a rx) y (ha_true rx) hyI (hCx.symm.trans hCxy)
    exact hyA rx heq.symm
  · exfalso; exact hbk_fresh x hxI hCxy
  · exfalso
    have heq : x=a ry:=hRF.2 x (a ry) hxI (ha_true ry) (hCxy.trans hCy)
    exact hxA ry heq
  · exact hRF.2 x y hxI hyI hCxy
 have hcyc_step : ∀ r : Fin k,cId n U V inI ⟨U (b r.succ),(hVE.1 _).1.trans (hVE.1 _).2⟩ =
  cId n U V inI ⟨V (b r.succ),(hVE.1 _).2⟩ ∧cId n U V (eraseEdge inI (a r)) ⟨U (b r.succ),(hVE.1 _).1.trans (hVE.1 _).2⟩ ≠
  cId n U V (eraseEdge inI (a r)) ⟨V (b r.succ),(hVE.1 _).2⟩:=by
  intro r
  have hstep:=hadj ⟨2*r.val+1,by omega⟩
  change exchAdj n U V C inI (a r) (b r.succ) at hstep
  rcases hstep with ⟨hf,_⟩ | ⟨_,_,_,_,h1,h2⟩
  · rw [ha_true r] at hf; simp at hf
  · exact ⟨h1,h2⟩
 have hno_shortcut : ∀ (r j : Fin k),r.val < j.val → cId n U V (eraseEdge inI (a r)) ⟨U (b j.succ),(hVE.1 _).1.trans (hVE.1 _).2⟩ =
  cId n U V (eraseEdge inI (a r)) ⟨V (b j.succ),(hVE.1 _).2⟩:=by
  intro r j hrj
  by_contra hne
  have hadj_bad : exchAdj n U V C inI (a r) (b j.succ) :=
   Or.inr ⟨ha_true r,hb_false j.succ,(hVE.1 _).1.trans (hVE.1 _).2,(hVE.1 _).2,(hcyc_step j).1,hne⟩
  have hda : res.1 (a r)=2*r.val+1:=hdist ⟨2*r.val+1,by omega⟩
  have hdb : res.1 (b j.succ)=2*(j.val+1):=hdist ⟨2*(j.val+1),by omega⟩
  have hle:=hclosed (a r) (b j.succ) (by omega) hadj_bad
  omega
 let H : ℕ→ (Fin m→ Bool):=fun r x =>
  if ∃ s : Fin k,r≤ s.val∧a s=x then false
  else if ∃ j : Fin k,r≤ j.val∧b j.succ=x then true
  else inI x
 have hH_inv : ∀ r≤ k,(sGr n U V (H r)).IsAcyclic ∧selCount (H r)=selCount inI ∧∀ x y : Fin n,(sGr n U V (H r)).Reachable x y↔(sGr n U V inI).Reachable x y:=by
  intro r hr
  generalize hd : k - r=d
  induction d generalizing r with
  | zero =>
   have hrk : r=k:=by omega
   have hHr : H r=inI:=by
    funext x; simp only [H]
    have h1 : ¬ ∃ s : Fin k,r≤ s.val∧a s=x:=fun ⟨s,hs,_⟩=>by have:=s.isLt; omega
    have h2 : ¬ ∃ j : Fin k,r≤ j.val∧b j.succ=x:=fun ⟨j,hj,_⟩=>by have:=j.isLt; omega
    rw [if_neg h1,if_neg h2]
   rw [hHr]
   exact ⟨hRF.1,rfl,fun _ _=>Iff.rfl⟩
  | succ d ih =>
   have hrlt : r < k:=by omega
   obtain ⟨hacyc_next,hsel_next,hreach_next⟩:=ih (r+1) (by omega) (by omega)
   let rF : Fin k:=⟨r,hrlt⟩
   let H':=eraseEdge (H (r+1)) (a rF)
   have ha_in_next : H (r+1) (a rF)=true:=by
    simp only [H]
    have h1 : ¬ ∃ s : Fin k,r+1≤ s.val∧a s=a rF:=fun ⟨s,hs,heq⟩=>by
     have:=congrArg Fin.val (ha_inj heq); dsimp [rF] at this; omega
    have h2 : ¬ ∃ j : Fin k,r+1≤ j.val∧b j.succ=a rF:=fun ⟨j,_,heq⟩ =>
     hab_ne rF j.succ heq.symm
    rw [if_neg h1,if_neg h2]
    exact ha_true rF
   have hb_out_H' : H' (b rF.succ)=false:=by
    simp only [H',eraseEdge,H]
    have hne : b rF.succ≠a rF:=(hab_ne rF rF.succ).symm
    have h1 : ¬ ∃ s : Fin k,r+1≤ s.val∧a s=b rF.succ:=fun ⟨s,_,heq⟩ =>
     hab_ne s rF.succ heq
    have h2 : ¬ ∃ j : Fin k,r+1≤ j.val∧b j.succ=b rF.succ:=fun ⟨j,hj,heq⟩=>by
     have:=congrArg Fin.val (hb_inj heq); dsimp [rF] at this; omega
    rw [if_neg hne,if_neg h1,if_neg h2]
    exact hb_false rF.succ
   have hHr_eq : H r=insertEdge H' (b rF.succ):=by
    funext x
    simp only [H,insertEdge,H',eraseEdge]
    by_cases hxb : x=b rF.succ
    · subst hxb
      have h1 : ¬ ∃ s : Fin k,r≤ s.val∧a s=b rF.succ:=fun ⟨s,_,heq⟩ =>
       hab_ne s rF.succ heq
      have h2 : ∃ j : Fin k,r≤ j.val∧b j.succ=b rF.succ:=⟨rF,le_rfl,rfl⟩
      simp [h1,h2]
    · by_cases hxa : x=a rF
      · subst hxa
        have h1 : ∃ s : Fin k,r≤ s.val∧a s=a rF:=⟨rF,le_rfl,rfl⟩
        simp [hxb,h1]
      · have heq1 : (∃ s : Fin k,r≤ s.val∧a s=x)↔(∃ s : Fin k,r+1≤ s.val∧a s=x):=by
         constructor
         · rintro ⟨s,hs,rfl⟩
           refine ⟨s,?_,rfl⟩
           have : s.val≠r:=fun h=>hxa (congrArg a (Fin.ext h))
           omega
         · rintro ⟨s,hs,rfl⟩; exact ⟨s,by omega,rfl⟩
        have heq2 : (∃ j : Fin k,r≤ j.val∧b j.succ=x)↔(∃ j : Fin k,r+1≤ j.val∧b j.succ=x):=by
         constructor
         · rintro ⟨j,hj,rfl⟩
           refine ⟨j,?_,rfl⟩
           have : j.val≠r:=fun h=>hxb (congrArg (fun z : Fin k=>b z.succ) (Fin.ext h))
           omega
         · rintro ⟨j,hj,rfl⟩; exact ⟨j,by omega,rfl⟩
        simp [hxb,hxa,heq1,heq2]
   have hH'_stay : ∀ e : Fin m,H' e=true → cId n U V (eraseEdge inI (a rF)) ⟨U e,(hVE.1 e).1.trans (hVE.1 e).2⟩ =
    cId n U V (eraseEdge inI (a rF)) ⟨V e,(hVE.1 e).2⟩:=by
    intro e he
    simp only [H',eraseEdge,H] at he
    by_cases hea : e=a rF
    · simp [hea] at he
    · rw [if_neg hea] at he
      by_cases hA : ∃ s : Fin k,r+1≤ s.val∧a s=e
      · rw [if_pos hA] at he; simp at he
      · rw [if_neg hA] at he
        by_cases hB : ∃ j : Fin k,r+1≤ j.val∧b j.succ=e
        · rcases hB with ⟨j,hj,rfl⟩
          exact hno_shortcut rF j (by dsimp [rF]; omega)
        · rw [if_neg hB] at he
          have her : eraseEdge inI (a rF) e=true:=by simp [eraseEdge,hea,he]
          have hneUV : (⟨U e,(hVE.1 e).1.trans (hVE.1 e).2⟩ : Fin n)≠⟨V e,(hVE.1 e).2⟩:=fun h=>by
           have:=congrArg Fin.val h; dsimp at this; have:=(hVE.1 e).1; omega
          have hadj_e : (sGr n U V (eraseEdge inI (a rF))).Adj
           ⟨U e,(hVE.1 e).1.trans (hVE.1 e).2⟩ ⟨V e,(hVE.1 e).2⟩ :=
           ⟨hneUV,e,her,Or.inl ⟨rfl,rfl⟩⟩
          exact (compId_eq_iff U V (eraseEdge inI (a rF)) _ _).mpr hadj_e.reachable
   have hH'_imp : ∀ x y : Fin n,(sGr n U V H').Reachable x y → (sGr n U V (eraseEdge inI (a rF))).Reachable x y:=by
    intro x y ⟨w⟩
    induction w with
    | nil=>exact SimpleGraph.Reachable.refl _
    | @cons u v z hadj _ ihw =>
     rcases hadj with ⟨_,e,he,hor⟩
     have hre:=(compId_eq_iff U V (eraseEdge inI (a rF)) _ _).mp (hH'_stay e he)
     have huv : (sGr n U V (eraseEdge inI (a rF))).Reachable u v:=by
      rcases hor with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · have hu : u=⟨U e,(hVE.1 e).1.trans (hVE.1 e).2⟩:=Fin.ext h1.symm
        have hv : v=⟨V e,(hVE.1 e).2⟩:=Fin.ext h2.symm
        rw [hu,hv]; exact hre
      · have hu : u=⟨V e,(hVE.1 e).2⟩:=Fin.ext h2.symm
        have hv : v=⟨U e,(hVE.1 e).1.trans (hVE.1 e).2⟩:=Fin.ext h1.symm
        rw [hu,hv]; exact hre.symm
     exact huv.trans ihw
   have hdis_br : cId n U V H' ⟨U (b rF.succ),(hVE.1 _).1.trans (hVE.1 _).2⟩ ≠
    cId n U V H' ⟨V (b rF.succ),(hVE.1 _).2⟩:=by
    intro heq
    have hr1:=(compId_eq_iff U V H' _ _).mp heq
    have hr2:=hH'_imp _ _ hr1
    exact (hcyc_step rF).2 ((compId_eq_iff U V (eraseEdge inI (a rF)) _ _).mpr hr2)
   have hacyc_H' : (sGr n U V H').IsAcyclic:=by
    intro v c hc
    exact hacyc_next (c.mapLe (subGraph_erase_le U V (H (r+1)) (a rF)))
     (hc.mapLe (subGraph_erase_le U V (H (r+1)) (a rF)))
   have hacyc_Hr : (sGr n U V (H r)).IsAcyclic:=by
    rw [hHr_eq]; exact isAcyclic_insert hVE hacyc_H' hdis_br
   have hsel_Hr : selCount (H r)=selCount inI:=by
    have hsel_H' : selCount H'+1=selCount (H (r+1)):=by
     have hfil : (Finset.univ.filter fun i : Fin m=>H' i=true) =
      (Finset.univ.filter fun i : Fin m=>H (r+1) i=true).erase (a rF):=by
      ext i; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,H',eraseEdge]
      by_cases hi : i=a rF <;> simp [hi]
     unfold selCount; rw [hfil]
     exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha_in_next⟩)
    have hsel_ins : selCount (H r)=selCount H'+1:=by
     have hfil : (Finset.univ.filter fun i : Fin m=>H r i=true) =
      insert (b rF.succ) (Finset.univ.filter fun i : Fin m=>H' i=true):=by
      ext i; rw [hHr_eq]
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,insertEdge]
      by_cases hi : i=b rF.succ <;> simp [hi]
     unfold selCount; rw [hfil,Finset.card_insert_of_notMem]
     simp [hb_out_H']
    omega
   have hHr_imp : ∀ x y : Fin n,(sGr n U V (H r)).Reachable x y → (sGr n U V inI).Reachable x y:=by
    intro x y ⟨w⟩
    induction w with
    | nil=>exact SimpleGraph.Reachable.refl _
    | @cons u v z hadj _ ihw =>
     rcases hadj with ⟨hne,e,he,hor⟩
     have huv : (sGr n U V inI).Reachable u v:=by
      rw [hHr_eq] at he
      by_cases heb : e=b rF.succ
      · subst heb
        have hrb:=(compId_eq_iff U V inI _ _).mp (hcyc_step rF).1
        rcases hor with ⟨h1,h2⟩ | ⟨h1,h2⟩
        · have hu : u=⟨U (b rF.succ),(hVE.1 _).1.trans (hVE.1 _).2⟩:=Fin.ext h1.symm
          have hv : v=⟨V (b rF.succ),(hVE.1 _).2⟩:=Fin.ext h2.symm
          rw [hu,hv]; exact hrb
        · have hu : u=⟨V (b rF.succ),(hVE.1 _).2⟩:=Fin.ext h2.symm
          have hv : v=⟨U (b rF.succ),(hVE.1 _).1.trans (hVE.1 _).2⟩:=Fin.ext h1.symm
          rw [hu,hv]; exact hrb.symm
      · simp only [insertEdge,heb,↓reduceIte] at he
        have hnext : H (r+1) e=true:=by
         simp only [H',eraseEdge] at he; split_ifs at he; exact he
        have hadj_n : (sGr n U V (H (r+1))).Adj u v:=⟨hne,e,hnext,hor⟩
        exact (hreach_next u v).mp hadj_n.reachable
     exact huv.trans ihw
   have hcc_eq : compCount n U V (H r)=compCount n U V inI:=by
    have h1:=compCount_add_selCount hVE hacyc_Hr
    have h2:=compCount_add_selCount hVE hRF.1
    omega
   exact ⟨hacyc_Hr,hsel_Hr,reachable_iff_of_imp_and_compCount_eq hHr_imp hcc_eq⟩
 obtain ⟨hacyc_H0,_,hreach_H0⟩:=hH_inv 0 (Nat.zero_le k)
 have hinI'_eq : inI'=insertEdge (H 0) (b 0):=by
  funext x
  have hfx : inI' x=if x ∈ Set.range P then !inI x else inI x:=hflip x
  rw [hfx]
  simp only [insertEdge,H,Nat.zero_le,true_and]
  by_cases hxb0 : x=b 0
  · subst hxb0
    have hmem : b 0 ∈ Set.range P:=(hmem_range_iff (b 0)).mpr (Or.inr ⟨0,rfl⟩)
    rw [if_pos hmem]; simp [hb_false 0]
  · by_cases hA : ∃ r : Fin k,a r=x
    · rcases hA with ⟨r,rfl⟩
      have hmem : a r ∈ Set.range P:=(hmem_range_iff (a r)).mpr (Or.inl ⟨r,rfl⟩)
      rw [if_pos hmem]; simp [hxb0,ha_true r]
    · have hB_iff : (∃ j : Fin (k+1),b j=x)↔(∃ j : Fin k,b j.succ=x):=by
       constructor
       · rintro ⟨j,rfl⟩
         cases j using Fin.cases with
         | zero=>exact absurd rfl hxb0
         | succ j'=>exact ⟨j',rfl⟩
       · rintro ⟨j,rfl⟩; exact ⟨j.succ,rfl⟩
      by_cases hB : ∃ j : Fin k,b j.succ=x
      · rcases hB with ⟨j,rfl⟩
        have hmem : b j.succ ∈ Set.range P:=(hmem_range_iff (b j.succ)).mpr (Or.inr ⟨j.succ,rfl⟩)
        rw [if_pos hmem]; simp [hxb0,hA,hb_false j.succ]
      · have hnmem : x ∉ Set.range P:=by rw [hmem_range_iff x,hB_iff]; exact not_or.mpr ⟨hA,hB⟩
        rw [if_neg hnmem]; simp [hxb0,hA,hB]
 have hb0_src : isSource n U V inI (cId n U V inI) (b 0)=true :=
  (hinv.zero_iff (b 0)).mp (hdist ⟨0,Nat.succ_pos L⟩)
 have hb0_dis : cId n U V (H 0) ⟨U (b 0),(hVE.1 _).1.trans (hVE.1 _).2⟩ ≠
  cId n U V (H 0) ⟨V (b 0),(hVE.1 _).2⟩:=by
  intro heq
  have hr1:=(compId_eq_iff U V (H 0) _ _).mp heq
  have hr2:=(hreach_H0 _ _).mp hr1
  exact ((isSource_iff hVE inI (b 0)).mp hb0_src).2 ((compId_eq_iff U V inI _ _).mpr hr2)
 have hacyc' : (sGr n U V inI').IsAcyclic:=by
  rw [hinI'_eq]; exact isAcyclic_insert hVE hacyc_H0 hb0_dis
 exact ⟨⟨hacyc',hrain'⟩,hcard⟩
theorem optimal_of_bestSink_none {U V C : Fin m→ ℕ} (hVE : ValidEdges n U V)
 {inI : Fin m→ Bool} (hRF : IsRainbowForest n U V C inI)
 (hnone : bestSink C inI (bRn n U V C inI (cId n U V inI)).1=none)
 {inJ : Fin m→ Bool} (hRFJ : IsRainbowForest n U V C inJ) :
 selCount inJ≤ selCount inI:=by
 let res:=bRn n U V C inI (cId n U V inI)
 have hinv : BfsInv n U V C inI m res:=bfsRun_inv (n:=n) U V C inI
 have hclosed : ∀ u v : Fin m,res.1 u < m+1→ exchAdj n U V C inI u v→ res.1 v≤ res.1 u+1 :=
  bfsRun_closed (n:=n) U V C inI
 have hno_sink:=(bestSink_spec C inI res.1).2 hnone
 let inR : Fin m→ Bool:=fun e=>decide (res.1 e < m+1)
 let JR : Fin m→ Bool:=fun e=>inJ e && inR e
 let JNR : Fin m→ Bool:=fun e=>inJ e && !inR e
 let IR : Fin m→ Bool:=fun e=>inI e && inR e
 let INR : Fin m→ Bool:=fun e=>inI e && !inR e
 have hJR_le : selCount JR≤ selCount IR:=by
  have hex_col : ∀ e : Fin m,inR e=true→ ∃ a : Fin m,IR a=true∧C a=C e:=by
   intro e heR
   have he_lt : res.1 e < m+1:=of_decide_eq_true heR
   by_cases hi : inI e=true
   · exact ⟨e,by simp [IR,hi,heR],rfl⟩
   · have hif : inI e=false:=by cases h : inI e <;> simp_all
     have hnot_sink : ¬ isSink C inI e=true:=fun hs=>by
      have:=hno_sink e hs; omega
     rw [isSink_iff] at hnot_sink
     push Not at hnot_sink
     obtain ⟨a,haI,haC⟩:=hnot_sink hif
     have hadj : exchAdj n U V C inI e a:=Or.inl ⟨hif,haI,haC.symm⟩
     have ha_lt : res.1 a≤ res.1 e+1:=hclosed e a he_lt hadj
     have he_lt_m : res.1 e < m:=bfsRun_dist_lt_m U V C inI e he_lt
     have haR : inR a=true:=decide_eq_true (by omega)
     exact ⟨a,by simp [IR,haI,haR],haC⟩
  let SJR:=Finset.univ.filter fun e : Fin m=>JR e=true
  let SIR:=Finset.univ.filter fun a : Fin m=>IR a=true
  have hinjJ : Set.InjOn C (SJR : Set (Fin m)):=by
   intro x hx y hy hxy
   exact hRFJ.2 x y (Bool.and_eq_true _ _ |>.mp (Finset.mem_filter.mp hx).2).1
    (Bool.and_eq_true _ _ |>.mp (Finset.mem_filter.mp hy).2).1 hxy
  have hinjI : Set.InjOn C (SIR : Set (Fin m)):=by
   intro x hx y hy hxy
   exact hRF.2 x y (Bool.and_eq_true _ _ |>.mp (Finset.mem_filter.mp hx).2).1
    (Bool.and_eq_true _ _ |>.mp (Finset.mem_filter.mp hy).2).1 hxy
  have hsub : SJR.image C ⊆ SIR.image C:=by
   intro c hc
   rcases Finset.mem_image.mp hc with ⟨e,he,rfl⟩
   have heR : inR e=true:=(Bool.and_eq_true _ _ |>.mp (Finset.mem_filter.mp he).2).2
   obtain ⟨a,ha,haC⟩:=hex_col e heR
   exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,haC⟩
  have h1:=Finset.card_image_of_injOn hinjJ
  have h2:=Finset.card_image_of_injOn hinjI
  have h3:=Finset.card_le_card hsub
  change SJR.card≤ SIR.card
  omega
 have hJNR_le : selCount JNR≤ selCount INR:=by
  have hacyc_INR : (sGr n U V INR).IsAcyclic:=by
   intro v c hc
   have hle : sGr n U V INR≤ sGr n U V inI :=
    subGraph_mono fun i hi=>(Bool.and_eq_true _ _ |>.mp hi).1
   exact hRF.1 (c.mapLe hle) (hc.mapLe hle)
  have hacyc_JNR : (sGr n U V JNR).IsAcyclic:=by
   intro v c hc
   have hle : sGr n U V JNR≤ sGr n U V inJ :=
    subGraph_mono fun i hi=>(Bool.and_eq_true _ _ |>.mp hi).1
   exact hRFJ.1 (c.mapLe hle) (hc.mapLe hle)
  refine selCount_le_of_components hVE hacyc_INR hacyc_JNR fun e heJNR=>?_
  have heNR : inR e=false:=by
   have h:=(Bool.and_eq_true _ _ |>.mp heJNR).2
   simpa using h
  have he_eq : res.1 e=m+1:=by
   have hnot : ¬ res.1 e < m+1:=by simpa [inR] using heNR
   exact (hinv.dist_le e).resolve_left (by omega)
  by_cases heI : inI e=true
  ·
   have heINR : INR e=true:=by simp [INR,heI,heNR]
   have hne : (⟨U e,(hVE.1 e).1.trans (hVE.1 e).2⟩ : Fin n)≠⟨V e,(hVE.1 e).2⟩:=fun h=>by
    have:=congrArg Fin.val h; dsimp at this; have:=(hVE.1 e).1; omega
   exact (compId_eq_iff U V INR _ _).mpr (SimpleGraph.Adj.reachable ⟨hne,e,heINR,Or.inl ⟨rfl,rfl⟩⟩)
  ·
   have heIf : inI e=false:=by cases h : inI e <;> simp_all
   have hnot_src : ¬ isSource n U V inI (cId n U V inI) e=true:=fun hs=>by
    have:=(hinv.zero_iff e).mpr hs; omega
   have hconnI : (sGr n U V inI).Reachable
    ⟨U e,(hVE.1 e).1.trans (hVE.1 e).2⟩ ⟨V e,(hVE.1 e).2⟩:=by
    rw [← compId_eq_iff]
    by_contra hne
    exact hnot_src ((isSource_iff hVE inI e).mpr ⟨heIf,hne⟩)
   obtain ⟨p,hp⟩:=hconnI.exists_isPath
   have hpath_INR : ∀ {x y : Fin n} (w : (sGr n U V inI).Walk x y),(∀ (a : Fin m),inI a=true → s(⟨U a,(hVE.1 a).1.trans (hVE.1 a).2⟩,⟨V a,(hVE.1 a).2⟩) ∈ w.edges → inR a=false) → (sGr n U V INR).Reachable x y:=by
    intro x y w hall
    induction w with
    | nil=>exact SimpleGraph.Reachable.refl _
    | @cons u v z hadj rest ih =>
     have hadj_copy:=hadj
     obtain ⟨hne,a,haI,hor⟩:=hadj_copy
     have hmem_a : s(⟨U a,(hVE.1 a).1.trans (hVE.1 a).2⟩,⟨V a,(hVE.1 a).2⟩) ∈
      (SimpleGraph.Walk.cons hadj rest).edges:=by
      simp only [SimpleGraph.Walk.edges_cons,List.mem_cons]
      left; rw [Sym2.eq_iff]
      rcases hor with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact Or.inl ⟨Fin.ext h1,Fin.ext h2⟩
      · exact Or.inr ⟨Fin.ext h1,Fin.ext h2⟩
     have haNR : inR a=false:=hall a haI hmem_a
     have haINR : INR a=true:=by simp [INR,haI,haNR]
     have hadj' : (sGr n U V INR).Adj u v:=⟨hne,a,haINR,hor⟩
     exact hadj'.reachable.trans (ih fun b hb hm=>hall b hb (List.mem_cons_of_mem _ hm))
   apply (compId_eq_iff U V INR _ _).mpr
   refine hpath_INR p fun a haI ha_in_p=>?_
   by_contra haR_not_false
   have haR : inR a=true:=by cases h : inR a <;> simp_all
   have ha_lt : res.1 a < m+1:=of_decide_eq_true haR
   have hsep_a : cId n U V (eraseEdge inI a) ⟨U e,(hVE.1 e).1.trans (hVE.1 e).2⟩ ≠
    cId n U V (eraseEdge inI a) ⟨V e,(hVE.1 e).2⟩:=by
    intro hconn_no
    have hr_no:=(compId_eq_iff U V (eraseEdge inI a) _ _).mp hconn_no
    obtain ⟨q,hq⟩:=hr_no.exists_isPath
    let q' : (sGr n U V inI).Walk ⟨U e,(hVE.1 e).1.trans (hVE.1 e).2⟩ ⟨V e,(hVE.1 e).2⟩ :=
     q.mapLe (subGraph_erase_le U V inI a)
    have hq' : q'.IsPath:=by
     rw [SimpleGraph.Walk.isPath_def]; simpa [q'] using hq.support_nodup
    have huniq : p=q' :=
     congrArg Subtype.val (@Subsingleton.elim _ (hRF.1.subsingleton_path _ _) ⟨p,hp⟩ ⟨q',hq'⟩)
    rw [huniq] at ha_in_p
    have hq_edges : q'.edges=q.edges:=by simp [q']
    rw [hq_edges] at ha_in_p
    have hno_a : ∀ {x y : Fin n} (w : (sGr n U V (eraseEdge inI a)).Walk x y),s(⟨U a,(hVE.1 a).1.trans (hVE.1 a).2⟩,⟨V a,(hVE.1 a).2⟩) ∉ w.edges:=by
     intro x y w
     induction w with
     | nil=>simp
     | @cons u v _ h_ad _ ih =>
      simp only [SimpleGraph.Walk.edges_cons,List.mem_cons,not_or]
      refine ⟨?_,ih⟩
      intro heq
      rcases h_ad with ⟨_,b,hb,hor⟩
      have hba : b≠a:=fun h=>by subst h; simp [eraseEdge] at hb
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · have hu' : u.val=U a:=congrArg Fin.val h1.symm
        have hv' : v.val=V a:=congrArg Fin.val h2.symm
        rcases hor with ⟨hUb,hVb⟩ | ⟨hUb,hVb⟩
        · exact hba (hVE.2 b a (hUb.trans hu') (hVb.trans hv'))
        · have:=(hVE.1 b).1; have:=(hVE.1 a).1; omega
      · have hv' : u.val=V a:=congrArg Fin.val h2.symm
        have hu' : v.val=U a:=congrArg Fin.val h1.symm
        rcases hor with ⟨hUb,hVb⟩ | ⟨hUb,hVb⟩
        · have:=(hVE.1 b).1; have:=(hVE.1 a).1; omega
        · exact hba (hVE.2 b a (hUb.trans hu') (hVb.trans hv'))
    exact hno_a q ha_in_p
   have hadj_ae : exchAdj n U V C inI a e :=
    Or.inr ⟨haI,heIf,(hVE.1 e).1.trans (hVE.1 e).2,(hVE.1 e).2,(compId_eq_iff U V inI _ _).mpr hconnI,hsep_a⟩
   have he_le:=hclosed a e ha_lt hadj_ae
   have ha_lt_m : res.1 a < m:=bfsRun_dist_lt_m (n:=n) U V C inI a ha_lt
   omega
 have hsplit : ∀ f : Fin m→ Bool,selCount f=selCount (fun e=>f e && inR e)+selCount (fun e=>f e && !inR e):=by
  intro f
  unfold selCount
  have hdisj : Disjoint
   (Finset.univ.filter fun e : Fin m=>(f e && inR e)=true)
   (Finset.univ.filter fun e : Fin m=>(f e && !inR e)=true):=by
   rw [Finset.disjoint_left]
   intro e h1 h2
   have a1:=(Finset.mem_filter.mp h1).2
   have a2:=(Finset.mem_filter.mp h2).2
   simp only [Bool.and_eq_true,Bool.not_eq_true'] at a1 a2
   rw [a1.2] at a2
   exact Bool.noConfusion a2.2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext e
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union]
  cases f e <;> cases inR e <;> simp
 have hJ : selCount inJ=selCount JR+selCount JNR:=hsplit inJ
 have hI : selCount inI=selCount IR+selCount INR:=hsplit inI
 omega
theorem matroidIntersect_spec {U V C : Fin m→ ℕ} (hVE : ValidEdges n U V) :
 let inI:=mIn n U V C
 IsRainbowForest n U V C inI ∧∀ inJ : Fin m→ Bool,IsRainbowForest n U V C inJ→ selCount inJ≤ selCount inI:=by
 have hstep : ∀ (inI : Fin m→ Bool),IsRainbowForest n U V C inI → IsRainbowForest n U V C (aSt n U V C inI) ∧(selCount (aSt n U V C inI)=selCount inI+1 ∨
  (aSt n U V C inI=inI∧∀ inJ,IsRainbowForest n U V C inJ→ selCount inJ≤ selCount inI)):=by
  intro inI hRF
  cases hbs : bestSink C inI (bRn n U V C inI (cId n U V inI)).1 with
  | some t =>
   obtain ⟨hRF',hc'⟩:=augmentStep_of_some hVE hRF hbs
   exact ⟨hRF',Or.inl hc'⟩
  | none =>
   have heq : aSt n U V C inI=inI:=by unfold aSt; dsimp only; rw [hbs]
   rw [heq]
   exact ⟨hRF,Or.inr ⟨rfl,fun inJ hRFJ=>optimal_of_bestSink_none hVE hRF hbs hRFJ⟩⟩
 have hiter : ∀ r : ℕ,
  let inI:=(aSt n U V C)^[r] (fun _=>false)
  IsRainbowForest n U V C inI ∧(selCount inI=r∨∀ inJ,IsRainbowForest n U V C inJ→ selCount inJ≤ selCount inI):=by
  intro r
  induction r with
  | zero =>
   refine ⟨⟨?_,?_⟩,Or.inl ?_⟩
   · intro v c hc
     cases c with
     | nil=>exact hc.ne_nil rfl
     | cons hadj _=>rcases hadj with ⟨_,i,hi,_⟩; simp at hi
   · intro i _ hi; simp at hi
   · simp [selCount]
  | succ r ih =>
   rw [Function.iterate_succ_apply']
   obtain ⟨hRF,hcard_or_opt⟩:=ih
   obtain ⟨hRF',hres⟩:=hstep _ hRF
   refine ⟨hRF',?_⟩
   rcases hcard_or_opt with hcard | hopt
   · rcases hres with hinc | ⟨heq,hopt'⟩
     · exact Or.inl (by omega)
     · rw [heq]; exact Or.inr hopt'
   · rcases hres with hinc | ⟨heq,hopt'⟩
     · exact Or.inr fun inJ hRFJ=>(hopt inJ hRFJ).trans (by omega)
     · rw [heq]; exact Or.inr hopt'
 obtain ⟨hRF,hcard_or_opt⟩:=hiter n
 refine ⟨hRF,?_⟩
 rcases hcard_or_opt with hcard | hopt
 ·
  intro inJ hRFJ
  have h1:=compCount_add_selCount hVE hRFJ.1
  unfold mIn
  omega
 · exact hopt
lemma matroidIntersect_congr_colors {U V C₁ C₂ : Fin m→ ℕ}
 (hC : ∀ i j : Fin m,C₁ i=C₁ j↔C₂ i=C₂ j) :
 mIn n U V C₁=mIn n U V C₂:=by
 have hisSink : ∀ inI e,isSink C₁ inI e=isSink C₂ inI e:=by
  intro inI e
  simp only [isSink]
  congr 1
  have hfun : (fun a : Fin m=>!inI a || decide (C₁ a≠C₁ e)) =
   (fun a : Fin m=>!inI a || decide (C₂ a≠C₂ e)):=by
   funext a; congr 1; exact decide_eq_decide.mpr (not_congr (hC a e))
  rw [hfun]
 have hbest : ∀ inI dist,bestSink C₁ inI dist=bestSink C₂ inI dist:=by
  intro inI dist; unfold bestSink
  have : (fun (best : Option (Fin m) × ℕ) (e : Fin m) =>
   if isSink C₁ inI e=true∧dist e < best.2 then (some e,dist e) else best) =
   (fun (best : Option (Fin m) × ℕ) (e : Fin m) =>
    if isSink C₂ inI e=true∧dist e < best.2 then (some e,dist e) else best):=by
   funext best e; rw [hisSink]
  rw [this]
 have hrelax : ∀ inI comp d u st,bfsRelaxFrom n U V C₁ inI comp d u st=bfsRelaxFrom n U V C₂ inI comp d u st:=by
  intro inI comp d u st; unfold bfsRelaxFrom
  split_ifs <;> try rfl
  congr 1; funext s a
  have hiff : (inI a=true∧C₁ u=C₁ a∧s.1 a=m+1) ↔
   (inI a=true∧C₂ u=C₂ a∧s.1 a=m+1):=by rw [hC u a]
  by_cases h : inI a=true∧C₁ u=C₁ a∧s.1 a=m+1
  · rw [if_pos h,if_pos (hiff.mp h)]
  · rw [if_neg h,if_neg (fun h'=>h (hiff.mpr h'))]
 have hlevel : ∀ inI comp d st,bfsLevel n U V C₁ inI comp d st=bfsLevel n U V C₂ inI comp d st:=by
  intro inI comp d st; unfold bfsLevel
  have : (fun s u=>bfsRelaxFrom n U V C₁ inI comp d u s) =
   (fun s u=>bfsRelaxFrom n U V C₂ inI comp d u s):=by
   funext s u; exact hrelax inI comp d u s
  rw [this]
 have hrunAux : ∀ inI comp d,bfsRunAux n U V C₁ inI comp d=bfsRunAux n U V C₂ inI comp d:=by
  intro inI comp d; induction d with
  | zero=>rfl
  | succ d ih=>simp only [bfsRunAux,ih,hlevel]
 have hstep : aSt n U V C₁=aSt n U V C₂:=by
  funext inI
  dsimp only [aSt,bRn]
  rw [hrunAux,hbest]
 unfold mIn
 rw [hstep]
end MatroidCore
def edgeU (es : List ColoredEdge) (i : Fin es.length) : ℕ:=(es.get i).1
def edgeV (es : List ColoredEdge) (i : Fin es.length) : ℕ:=(es.get i).2.1
def edgeC (es : List ColoredEdge) (i : Fin es.length) : ℕ:=(es.get i).2.2
def filterSel (es : List ColoredEdge) (inI : Fin es.length→ Bool) : List ColoredEdge :=
 (List.finRange es.length).filterMap fun i=>if inI i then some (es.get i) else none
def solveCore (g : GraphInput) : Option (List ColoredEdge) :=
 let n:=g.1
 let es:=g.2
 if n=0 then none
 else if n=1 then some []
 else if es.length+1 < n then none
 else if (List.finRange es.length).all (fun i=>decide (edgeU es i < n∧edgeV es i < n)) then
  let inI:=mIn n (edgeU es) (edgeV es) (edgeC es)
  if selCount inI=n - 1 then some (filterSel es inI) else none
 else none
lemma validEdges_of_validInput {g : GraphInput} (hv : ValidInput g) :
 ValidEdges g.1 (edgeU g.2) (edgeV g.2):=by
 refine ⟨fun i=>hv.1 (g.2.get i) (List.get_mem g.2 i),fun i j hU hV=>?_⟩
 have hnd:=hv.2
 rw [List.nodup_iff_injective_get] at hnd
 have heq : (g.2.map fun e=>(e.1,e.2.1)).get ⟨i.val,by simp⟩ =
  (g.2.map fun e=>(e.1,e.2.1)).get ⟨j.val,by simp⟩:=by
  simp only [List.get_eq_getElem,List.getElem_map]
  exact Prod.ext hU hV
 have hfin:=hnd heq
 exact Fin.ext (Fin.mk.inj hfin)
lemma filterSel_subset (es : List ColoredEdge) (inI : Fin es.length→ Bool) :
 filterSel es inI ⊆ es:=by
 intro e he
 unfold filterSel at he
 rw [List.mem_filterMap] at he
 rcases he with ⟨i,_,hi⟩
 split_ifs at hi
 cases hi
 exact List.get_mem es i
lemma mem_filterSel_iff (es : List ColoredEdge) (inI : Fin es.length→ Bool) (e : ColoredEdge) :
 e ∈ filterSel es inI↔∃ i : Fin es.length,inI i=true∧es.get i=e:=by
 unfold filterSel
 rw [List.mem_filterMap]
 constructor
 · rintro ⟨i,_,hi⟩
   by_cases h : inI i=true
   · simp only [h,↓reduceIte,Option.some.injEq] at hi
     exact ⟨i,h,hi⟩
   · simp only [h,↓reduceIte,reduceCtorEq] at hi
 · rintro ⟨i,hi,rfl⟩
   exact ⟨i,List.mem_finRange i,by simp [hi]⟩
lemma edgeGraph_filterSel_eq_subGraph {g : GraphInput} (_hv : ValidInput g)
 (inI : Fin g.2.length→ Bool) :
 edgeGraph g.1 (filterSel g.2 inI)=sGr g.1 (edgeU g.2) (edgeV g.2) inI:=by
 ext x y
 simp only [edgeGraph,SimpleGraph.fromRel_adj,sGr,mem_filterSel_iff]
 constructor
 · rintro ⟨hne,⟨c,i,hi,heq⟩ | ⟨c,i,hi,heq⟩⟩
   · refine ⟨hne,i,hi,Or.inl ?_⟩
     have h1 : (g.2.get i).1=x.val:=congrArg Prod.fst heq
     have h2 : (g.2.get i).2.1=y.val:=congrArg (fun p=>p.2.1) heq
     exact ⟨h1,h2⟩
   · refine ⟨hne,i,hi,Or.inr ?_⟩
     have h1 : (g.2.get i).1=y.val:=congrArg Prod.fst heq
     have h2 : (g.2.get i).2.1=x.val:=congrArg (fun p=>p.2.1) heq
     exact ⟨h1,h2⟩
 · rintro ⟨hne,i,hi,⟨h1,h2⟩ | ⟨h1,h2⟩⟩
   · refine ⟨hne,Or.inl ⟨(g.2.get i).2.2,i,hi,?_⟩⟩
     cases he : g.2.get i with
     | mk u vc =>
      cases vc with
      | mk v c =>
       rw [List.get_eq_getElem] at he
       dsimp only [edgeU,edgeV] at h1 h2
       rw [List.get_eq_getElem,he] at h1 h2
       subst h1; subst h2; rfl
   · refine ⟨hne,Or.inr ⟨(g.2.get i).2.2,i,hi,?_⟩⟩
     cases he : g.2.get i with
     | mk u vc =>
      cases vc with
      | mk v c =>
       rw [List.get_eq_getElem] at he
       dsimp only [edgeU,edgeV] at h1 h2
       rw [List.get_eq_getElem,he] at h1 h2
       subst h1; subst h2; rfl
lemma nodup_colors_filterSel {es : List ColoredEdge} {inI : Fin es.length→ Bool}
 (hrain : IsRainbow (edgeC es) inI) :
 ((filterSel es inI).map fun e=>e.2.2).Nodup:=by
 unfold filterSel
 have haux : ∀ L : List (Fin es.length),L.Nodup → ((L.filterMap fun i=>if inI i then some (es.get i) else none).map fun e=>e.2.2).Nodup:=by
  intro L
  induction L with
  | nil=>intro _; simp
  | cons i rest ih =>
   intro hnd
   rw [List.nodup_cons] at hnd
   simp only [List.filterMap_cons]
   split_ifs with hi
   · simp only [List.map_cons,List.nodup_cons]
     refine ⟨?_,ih hnd.2⟩
     intro hm
     rw [List.mem_map] at hm
     rcases hm with ⟨e,he,hce⟩
     rw [List.mem_filterMap] at he
     rcases he with ⟨j,hj,hje⟩
     split_ifs at hje with hjI
     cases hje
     have hij : j=i:=hrain j i hjI hi hce
     exact hnd.1 (hij ▸ hj)
   · exact ih hnd.2
 exact haux (List.finRange es.length) (List.nodup_finRange es.length)
lemma connected_of_acyclic_card_eq {n m : ℕ} {U V : Fin m→ ℕ} (hVE : ValidEdges n U V)
 (hn : 1≤ n) {inI : Fin m→ Bool} (hacyc : (sGr n U V inI).IsAcyclic)
 (hcard : selCount inI=n - 1) :
 (sGr n U V inI).Connected:=by
 have h1:=compCount_add_selCount hVE hacyc
 have hcc : compCount n U V inI=1:=by omega
 have : Nonempty (Fin n):=⟨⟨0,by omega⟩⟩
 refine ⟨fun x y=>?_⟩
 rw [← compId_eq_iff]
 have hcard1 : (Finset.univ.image (cId n U V inI)).card=1:=hcc
 rw [Finset.card_eq_one] at hcard1
 rcases hcard1 with ⟨c,hc⟩
 have hx : cId n U V inI x=c :=
  Finset.mem_singleton.mp (hc ▸ Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
 have hy : cId n U V inI y=c :=
  Finset.mem_singleton.mp (hc ▸ Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩)
 exact hx.trans hy.symm
lemma exists_sel_of_rainbowSpanningTree {g : GraphInput} (hv : ValidInput g)
 {ts : List ColoredEdge} (ht : RainbowSpanningTree g ts) :
 1≤ g.1∧∃ inJ : Fin g.2.length→ Bool,IsRainbowForest g.1 (edgeU g.2) (edgeV g.2) (edgeC g.2) inJ ∧selCount inJ=g.1 - 1:=by
 have hconn:=ht.2.2.connected
 have : Nonempty (Fin g.1):=hconn.nonempty
 have hn1 : 1≤ g.1:=by
  obtain ⟨v⟩:=hconn.nonempty
  have:=Nat.zero_lt_of_lt v.isLt
  omega
 classical
 let inJ : Fin g.2.length→ Bool:=fun i=>decide (g.2.get i ∈ ts)
 have hVE:=validEdges_of_validInput hv
 have hGeq : sGr g.1 (edgeU g.2) (edgeV g.2) inJ=edgeGraph g.1 ts:=by
  ext x y
  simp only [sGr,edgeGraph,SimpleGraph.fromRel_adj,inJ,decide_eq_true_eq]
  constructor
  · rintro ⟨hne,i,hi,⟨h1,h2⟩ | ⟨h1,h2⟩⟩
    · refine ⟨hne,Or.inl ⟨(g.2.get i).2.2,?_⟩⟩
      cases he : g.2.get i with
      | mk u vc =>
       cases vc with
       | mk v c =>
        rw [he] at hi
        rw [List.get_eq_getElem] at he
        dsimp only [edgeU,edgeV] at h1 h2
        rw [List.get_eq_getElem,he] at h1 h2
        subst h1; subst h2; exact hi
    · refine ⟨hne,Or.inr ⟨(g.2.get i).2.2,?_⟩⟩
      cases he : g.2.get i with
      | mk u vc =>
       cases vc with
       | mk v c =>
        rw [he] at hi
        rw [List.get_eq_getElem] at he
        dsimp only [edgeU,edgeV] at h1 h2
        rw [List.get_eq_getElem,he] at h1 h2
        subst h1; subst h2; exact hi
  · rintro ⟨hne,⟨c,hm⟩ | ⟨c,hm⟩⟩
    · have hm' : (x.val,y.val,c) ∈ g.2:=ht.1 hm
      obtain ⟨i,hi⟩:=List.mem_iff_get.mp hm'
      refine ⟨hne,i,hi.symm ▸ hm,Or.inl ?_⟩
      rw [List.get_eq_getElem] at hi
      simp [edgeU,edgeV,hi]
    · have hm' : (y.val,x.val,c) ∈ g.2:=ht.1 hm
      obtain ⟨i,hi⟩:=List.mem_iff_get.mp hm'
      refine ⟨hne,i,hi.symm ▸ hm,Or.inr ?_⟩
      rw [List.get_eq_getElem] at hi
      simp [edgeU,edgeV,hi]
 have hacyc : (sGr g.1 (edgeU g.2) (edgeV g.2) inJ).IsAcyclic:=by
  rw [hGeq]; exact ht.2.2.isAcyclic
 have hrain : IsRainbow (edgeC g.2) inJ:=by
  intro i j hi hj hCij
  have hmi : g.2.get i ∈ ts:=of_decide_eq_true hi
  have hmj : g.2.get j ∈ ts:=of_decide_eq_true hj
  obtain ⟨pi,hpi⟩:=List.mem_iff_get.mp hmi
  obtain ⟨pj,hpj⟩:=List.mem_iff_get.mp hmj
  have hnd:=ht.2.1
  rw [List.nodup_iff_injective_get] at hnd
  have heq_c : (ts.map fun e=>e.2.2).get ⟨pi.val,by simp⟩ =
   (ts.map fun e=>e.2.2).get ⟨pj.val,by simp⟩:=by
   simp only [List.get_eq_getElem,List.getElem_map]
   have h1 : ts[pi.val]=g.2.get i:=hpi
   have h2 : ts[pj.val]=g.2.get j:=hpj
   rw [h1,h2]; exact hCij
  have hpeq : pi=pj:=Fin.ext (Fin.mk.inj (hnd heq_c))
  have hget_eq : g.2.get i=g.2.get j:=by rw [← hpi,hpeq,hpj]
  exact hVE.2 i j (congrArg Prod.fst hget_eq) (congrArg (fun p=>p.2.1) hget_eq)
 have hcc : compCount g.1 (edgeU g.2) (edgeV g.2) inJ=1:=by
  have hconn' : (sGr g.1 (edgeU g.2) (edgeV g.2) inJ).Connected:=by
   rw [hGeq]; exact hconn
  unfold compCount
  rw [Finset.card_eq_one]
  refine ⟨cId g.1 (edgeU g.2) (edgeV g.2) inJ ⟨0,by omega⟩,?_⟩
  ext c
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_singleton]
  constructor
  · rintro ⟨x,rfl⟩
    exact (compId_eq_iff _ _ inJ x ⟨0,by omega⟩).mpr (hconn' x ⟨0,by omega⟩)
  · rintro rfl; exact ⟨⟨0,by omega⟩,rfl⟩
 have hsum:=compCount_add_selCount hVE hacyc
 exact ⟨hn1,inJ,⟨hacyc,hrain⟩,by omega⟩
theorem solveCore_correct (g : GraphInput) (hv : ValidInput g) :
 (∀ es,solveCore g=some es→ RainbowSpanningTree g es) ∧(solveCore g=none↔¬ ∃ es,RainbowSpanningTree g es):=by
 have hVE:=validEdges_of_validInput hv
 have hall_valid : (List.finRange g.2.length).all
  (fun i=>decide (edgeU g.2 i < g.1∧edgeV g.2 i < g.1))=true:=by
  simp only [List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq]
  intro i; exact ⟨(hVE.1 i).1.trans (hVE.1 i).2,(hVE.1 i).2⟩
 by_cases hn0 : g.1=0
 · have hsol : solveCore g=none:=by unfold solveCore; simp [hn0]
   rw [hsol]
   refine ⟨(fun _ h=>by cases h),⟨fun _ ⟨ts,ht⟩=>?_,fun _=>rfl⟩⟩
   have:=(exists_sel_of_rainbowSpanningTree hv ht).1
   omega
 by_cases hn1 : g.1=1
 · have hsol : solveCore g=some []:=by unfold solveCore; simp [hn1]
   rw [hsol]
   have htree : RainbowSpanningTree g []:=by
    refine ⟨List.nil_subset _,by simp,?_,?_⟩
    · have : Nonempty (Fin g.1):=⟨⟨0,by omega⟩⟩
      refine ⟨fun x y=>?_⟩
      have hxy : x=y:=Fin.ext (by have:=x.isLt; have:=y.isLt; omega)
      rw [hxy]
    · intro v c hc
      cases c with
      | nil=>exact hc.ne_nil rfl
      | cons hadj _=>simp [edgeGraph,SimpleGraph.fromRel_adj] at hadj
   exact ⟨(fun es h=>by cases h; exact htree),⟨(fun h=>by cases h),fun h=>absurd ⟨[],htree⟩ h⟩⟩
 by_cases hshort : g.2.length+1 < g.1
 · have hsol : solveCore g=none:=by unfold solveCore; simp [hn0,hn1,hshort]
   rw [hsol]
   refine ⟨(fun _ h=>by cases h),⟨fun _ ⟨ts,ht⟩=>?_,fun _=>rfl⟩⟩
   obtain ⟨_,inJ,_,hcard⟩:=exists_sel_of_rainbowSpanningTree hv ht
   have hle : selCount inJ≤ g.2.length:=by
    unfold selCount
    exact (Finset.card_filter_le _ _).trans (by simp)
   omega
 let inI:=mIn g.1 (edgeU g.2) (edgeV g.2) (edgeC g.2)
 have hsol_eq : solveCore g=if selCount inI=g.1 - 1 then some (filterSel g.2 inI) else none:=by
  unfold solveCore
  simp only [hn0,hn1,hshort,↓reduceIte,hall_valid]
  rfl
 obtain ⟨hRF,hmax⟩:=matroidIntersect_spec (n:=g.1) (m:=g.2.length) hVE
 by_cases hhit : selCount inI=g.1 - 1
 · have hsol : solveCore g=some (filterSel g.2 inI):=by rw [hsol_eq,if_pos hhit]
   have hRST : RainbowSpanningTree g (filterSel g.2 inI):=by
    refine ⟨filterSel_subset g.2 inI,nodup_colors_filterSel hRF.2,?_⟩
    rw [edgeGraph_filterSel_eq_subGraph hv inI]
    exact ⟨connected_of_acyclic_card_eq hVE (by omega) hRF.1 hhit,hRF.1⟩
   rw [hsol]
   exact ⟨(fun es h=>by cases h; exact hRST),⟨(fun h=>by cases h),fun h=>absurd ⟨_,hRST⟩ h⟩⟩
 · have hsol : solveCore g=none:=by rw [hsol_eq,if_neg hhit]
   rw [hsol]
   refine ⟨(fun _ h=>by cases h),⟨fun _ ⟨ts,ht⟩=>?_,fun _=>rfl⟩⟩
   obtain ⟨_,inJ,hRFJ,hcardJ⟩:=exists_sel_of_rainbowSpanningTree hv ht
   have hle1 : selCount inJ≤ selCount inI:=hmax inJ hRFJ
   have hsum : compCount g.1 (edgeU g.2) (edgeV g.2) inI+selCount inI=g.1 :=
    compCount_add_selCount hVE hRF.1
   have hcc_pos : 1≤ compCount g.1 (edgeU g.2) (edgeV g.2) inI :=
    Finset.card_pos.mpr ⟨cId g.1 (edgeU g.2) (edgeV g.2) inI ⟨0,by omega⟩,Finset.mem_image.mpr ⟨⟨0,by omega⟩,Finset.mem_univ _,rfl⟩⟩
   omega
abbrev Sym:=Option Bool
inductive Prog (K σ : Type) where
 | skip
 | push (k : K) (f : σ→ Sym)
 | pop (k : K) (f : σ→ Option Sym→ σ)
 | peek (k : K) (f : σ→ Option Sym→ σ)
 | load (f : σ→ σ)
 | seq (p q : Prog K σ)
 | cond (c : σ→ Bool) (p q : Prog K σ)
 | while (c : σ→ Bool) (body : Prog K σ)
namespace Prog
variable {K σ : Type}
def numLabels : Prog K σ→ ℕ
 | .skip=>1
 | .push _ _=>1
 | .pop _ _=>1
 | .peek _ _=>1
 | .load _=>1
 | .seq p q=>p.numLabels+q.numLabels
 | .cond _ p q=>1+p.numLabels+q.numLabels
 | .while _ body=>1+body.numLabels
lemma numLabels_pos : ∀ p : Prog K σ,0 < p.numLabels
 | .skip=>Nat.zero_lt_one
 | .push _ _=>Nat.zero_lt_one
 | .pop _ _=>Nat.zero_lt_one
 | .peek _ _=>Nat.zero_lt_one
 | .load _=>Nat.zero_lt_one
 | .seq p _=>Nat.add_pos_left (numLabels_pos p) _
 | .cond _ _ _=>by simp [numLabels]
 | .while _ _=>by simp [numLabels]
abbrev Conf (K σ : Type):=σ × (K→ List Sym)
inductive Exec [DecidableEq K] : Prog K σ→ ℕ→ Conf K σ→ Conf K σ→ Prop where
 | skip (s : Conf K σ) : Exec .skip 1 s s
 | push (k : K) (f : σ→ Sym) (v : σ) (S : K→ List Sym) :
  Exec (.push k f) 1 (v,S) (v,update S k (f v :: S k))
 | pop (k : K) (f : σ→ Option Sym→ σ) (v : σ) (S : K→ List Sym) :
  Exec (.pop k f) 1 (v,S) (f v (S k).head?,update S k (S k).tail)
 | peek (k : K) (f : σ→ Option Sym→ σ) (v : σ) (S : K→ List Sym) :
  Exec (.peek k f) 1 (v,S) (f v (S k).head?,S)
 | load (f : σ→ σ) (v : σ) (S : K→ List Sym) :
  Exec (.load f) 1 (v,S) (f v,S)
 | seq {p q : Prog K σ} {t₁ t₂ : ℕ} {s₁ s₂ s₃ : Conf K σ} :
  Exec p t₁ s₁ s₂→ Exec q t₂ s₂ s₃→ Exec (.seq p q) (t₁+t₂) s₁ s₃
 | cond_true {c : σ→ Bool} {p q : Prog K σ} {t : ℕ} {v : σ} {S : K→ List Sym} {s' : Conf K σ} :
  c v=true→ Exec p t (v,S) s'→ Exec (.cond c p q) (1+t) (v,S) s'
 | cond_false {c : σ→ Bool} {p q : Prog K σ} {t : ℕ} {v : σ} {S : K→ List Sym} {s' : Conf K σ} :
  c v=false→ Exec q t (v,S) s'→ Exec (.cond c p q) (1+t) (v,S) s'
 | while_false {c : σ→ Bool} {body : Prog K σ} {v : σ} {S : K→ List Sym} :
  c v=false→ Exec (.while c body) 1 (v,S) (v,S)
 | while_true {c : σ→ Bool} {body : Prog K σ} {t₁ t₂ : ℕ} {v : σ} {S : K→ List Sym}
  {s₂ s₃ : Conf K σ} :
  c v=true→ Exec body t₁ (v,S) s₂→ Exec (.while c body) t₂ s₂ s₃ → Exec (.while c body) (1+t₁+t₂) (v,S) s₃
def compileStmt {N : ℕ} :
 (p : Prog K σ)→ (base : ℕ)→ (exit : Fin N)→ (base+p.numLabels≤ N) → Fin N→ Option (Turing.TM2.Stmt (fun _ : K=>Sym) (Fin N) σ)
 | .skip,base,exit,_,l =>
  if l.val=base then some (Turing.TM2.Stmt.goto fun _=>exit) else none
 | .push k f,base,exit,_,l =>
  if l.val=base then some (Turing.TM2.Stmt.push k f (Turing.TM2.Stmt.goto fun _=>exit)) else none
 | .pop k f,base,exit,_,l =>
  if l.val=base then some (Turing.TM2.Stmt.pop k f (Turing.TM2.Stmt.goto fun _=>exit)) else none
 | .peek k f,base,exit,_,l =>
  if l.val=base then some (Turing.TM2.Stmt.peek k f (Turing.TM2.Stmt.goto fun _=>exit)) else none
 | .load f,base,exit,_,l =>
  if l.val=base then some (Turing.TM2.Stmt.load f (Turing.TM2.Stmt.goto fun _=>exit)) else none
 | .seq p q,base,exit,h,l =>
  let hq : 0 < q.numLabels:=numLabels_pos q
  let mid : Fin N:=⟨base+p.numLabels,by simp [numLabels] at h; omega⟩
  match compileStmt p base mid (by simp [numLabels] at h; omega) l with
  | some st=>some st
  | none=>compileStmt q (base+p.numLabels) exit (by simp [numLabels] at h; omega) l
 | .cond c p q,base,exit,h,l =>
  let hp : 0 < p.numLabels:=numLabels_pos p
  let hq : 0 < q.numLabels:=numLabels_pos q
  if l.val=base then
   some (Turing.TM2.Stmt.branch c
    (Turing.TM2.Stmt.goto fun _=>⟨base+1,by simp [numLabels] at h; omega⟩)
    (Turing.TM2.Stmt.goto fun _=>⟨base+1+p.numLabels,by simp [numLabels] at h; omega⟩))
  else
   match compileStmt p (base+1) exit (by simp [numLabels] at h; omega) l with
   | some st=>some st
   | none=>compileStmt q (base+1+p.numLabels) exit (by simp [numLabels] at h; omega) l
 | .while c body,base,exit,h,l =>
  let hb : 0 < body.numLabels:=numLabels_pos body
  if l.val=base then
   some (Turing.TM2.Stmt.branch c
    (Turing.TM2.Stmt.goto fun _=>⟨base+1,by simp [numLabels] at h; omega⟩)
    (Turing.TM2.Stmt.goto fun _=>exit))
  else
   compileStmt body (base+1) ⟨base,by simp [numLabels] at h; omega⟩
    (by simp [numLabels] at h; omega) l
lemma compileStmt_none_of_outside {N : ℕ} :
 ∀ (p : Prog K σ) (base : ℕ) (exit : Fin N) (h : base+p.numLabels≤ N) (l : Fin N),(l.val < base∨base+p.numLabels≤ l.val)→ compileStmt p base exit h l=none
 | .skip,base,_,_,l,hout=>by simp [compileStmt]; simp [numLabels] at hout; omega
 | .push _ _,base,_,_,l,hout=>by simp [compileStmt]; simp [numLabels] at hout; omega
 | .pop _ _,base,_,_,l,hout=>by simp [compileStmt]; simp [numLabels] at hout; omega
 | .peek _ _,base,_,_,l,hout=>by simp [compileStmt]; simp [numLabels] at hout; omega
 | .load _,base,_,_,l,hout=>by simp [compileStmt]; simp [numLabels] at hout; omega
 | .seq p q,base,exit,h,l,hout=>by
  simp only [numLabels] at hout
  simp only [compileStmt]
  have hp:=compileStmt_none_of_outside p base ⟨base+p.numLabels,by simp [numLabels] at h; have:=numLabels_pos q; omega⟩
   (by simp [numLabels] at h; omega) l (by omega)
  have hq:=compileStmt_none_of_outside q (base+p.numLabels) exit (by simp [numLabels] at h; omega) l (by omega)
  rw [hp,hq]
 | .cond c p q,base,exit,h,l,hout=>by
  simp only [numLabels] at hout
  simp only [compileStmt]
  have hne : l.val≠base:=by have:=numLabels_pos p; have:=numLabels_pos q; omega
  rw [if_neg hne]
  have hp:=compileStmt_none_of_outside p (base+1) exit (by simp [numLabels] at h; omega) l (by omega)
  have hq:=compileStmt_none_of_outside q (base+1+p.numLabels) exit (by simp [numLabels] at h; omega) l (by omega)
  rw [hp,hq]
 | .while c body,base,exit,h,l,hout=>by
  simp only [numLabels] at hout
  simp only [compileStmt]
  have hne : l.val≠base:=by have:=numLabels_pos body; omega
  rw [if_neg hne]
  exact compileStmt_none_of_outside body (base+1) ⟨base,by simp [numLabels] at h; have:=numLabels_pos body; omega⟩
   (by simp [numLabels] at h; omega) l (by omega)
def Agrees {N : ℕ} (M : Fin N→ Turing.TM2.Stmt (fun _ : K=>Sym) (Fin N) σ)
 (p : Prog K σ) (base : ℕ) (exit : Fin N) (h : base+p.numLabels≤ N) : Prop :=
 ∀ (l : Fin N) (st : Turing.TM2.Stmt (fun _ : K=>Sym) (Fin N) σ),compileStmt p base exit h l=some st→ M l=st
lemma step_iter_add {α : Type*} (f : α→ Option α) (t₁ t₂ : ℕ) (x : Option α) :
 (flip bind f)^[t₁+t₂] x=(flip bind f)^[t₂] ((flip bind f)^[t₁] x):=by
 rw [add_comm,Function.iterate_add_apply]
theorem exec_simulates [DecidableEq K] {N : ℕ}
 (M : Fin N→ Turing.TM2.Stmt (fun _ : K=>Sym) (Fin N) σ)
 {p : Prog K σ} {t : ℕ} {s₁ s₂ : Conf K σ} (hex : Exec p t s₁ s₂) :
 ∀ (base : ℕ) (exit : Fin N) (h : base+p.numLabels≤ N),Agrees M p base exit h → (flip bind (Turing.TM2.step M))^[t]
  (some ⟨some ⟨base,by have:=numLabels_pos p; omega⟩,s₁.1,s₁.2⟩) =
  some ⟨some exit,s₂.1,s₂.2⟩:=by
 induction hex with
 | skip s =>
  intro base exit h hag
  have hm : M ⟨base,by have:=numLabels_pos (.skip : Prog K σ); omega⟩ =
   Turing.TM2.Stmt.goto fun _=>exit :=
   hag _ _ (by simp [compileStmt])
  simp [flip,Turing.TM2.step,hm,Turing.TM2.stepAux]
 | push k f v S =>
  intro base exit h hag
  have hm : M ⟨base,by have:=numLabels_pos (.push k f : Prog K σ); omega⟩ =
   Turing.TM2.Stmt.push k f (Turing.TM2.Stmt.goto fun _=>exit) :=
   hag _ _ (by simp [compileStmt])
  simp [flip,Turing.TM2.step,hm,Turing.TM2.stepAux]
 | pop k f v S =>
  intro base exit h hag
  have hm : M ⟨base,by have:=numLabels_pos (.pop k f : Prog K σ); omega⟩ =
   Turing.TM2.Stmt.pop k f (Turing.TM2.Stmt.goto fun _=>exit) :=
   hag _ _ (by simp [compileStmt])
  simp [flip,Turing.TM2.step,hm,Turing.TM2.stepAux]
 | peek k f v S =>
  intro base exit h hag
  have hm : M ⟨base,by have:=numLabels_pos (.peek k f : Prog K σ); omega⟩ =
   Turing.TM2.Stmt.peek k f (Turing.TM2.Stmt.goto fun _=>exit) :=
   hag _ _ (by simp [compileStmt])
  simp [flip,Turing.TM2.step,hm,Turing.TM2.stepAux]
 | load f v S =>
  intro base exit h hag
  have hm : M ⟨base,by have:=numLabels_pos (.load f : Prog K σ); omega⟩ =
   Turing.TM2.Stmt.load f (Turing.TM2.Stmt.goto fun _=>exit) :=
   hag _ _ (by simp [compileStmt])
  simp [flip,Turing.TM2.step,hm,Turing.TM2.stepAux]
 | @seq p q t₁ t₂ s₁ s₂ s₃ _ _ ih₁ ih₂ =>
  intro base exit h hag
  let mid : Fin N:=⟨base+p.numLabels,by simp [numLabels] at h; have:=numLabels_pos q; omega⟩
  have hag₁ : Agrees M p base mid (by simp [numLabels] at h; omega):=by
   intro l st hl
   exact hag l st (by simp only [compileStmt]; rw [hl])
  have hag₂ : Agrees M q (base+p.numLabels) exit (by simp [numLabels] at h; omega):=by
   intro l st hl
   have hnot : compileStmt p base mid (by simp [numLabels] at h; omega) l=none:=by
    apply compileStmt_none_of_outside
    by_contra hcon
    have hq_none:=compileStmt_none_of_outside q (base+p.numLabels) exit (by simp [numLabels] at h; omega) l (by omega)
    rw [hq_none] at hl; cases hl
   exact hag l st (by simp only [compileStmt]; rw [hnot,hl])
  rw [step_iter_add,ih₁ base mid _ hag₁]
  exact ih₂ (base+p.numLabels) exit _ hag₂
 | @cond_true c p q t v S s' hc _ ih =>
  intro base exit h hag
  have hm : M ⟨base,by simp [numLabels] at h; omega⟩ =
   Turing.TM2.Stmt.branch c
    (Turing.TM2.Stmt.goto fun _=>⟨base+1,by simp [numLabels] at h; have:=numLabels_pos p; omega⟩)
    (Turing.TM2.Stmt.goto fun _=>⟨base+1+p.numLabels,by simp [numLabels] at h; have:=numLabels_pos q; omega⟩) :=
   hag _ _ (by simp [compileStmt])
  have hag₁ : Agrees M p (base+1) exit (by simp [numLabels] at h; omega):=by
   intro l st hl
   have hne : l.val≠base:=by
    intro heq
    have hpn:=compileStmt_none_of_outside p (base+1) exit (by simp [numLabels] at h; omega) l (by omega)
    rw [hpn] at hl; cases hl
   exact hag l st (by simp only [compileStmt,hne,↓reduceIte]; rw [hl])
  rw [step_iter_add]
  have h1 : (flip bind (Turing.TM2.step M))^[1]
   (some ⟨some ⟨base,by simp [numLabels] at h; omega⟩,v,S⟩) =
   some ⟨some ⟨base+1,by simp [numLabels] at h; have:=numLabels_pos p; omega⟩,v,S⟩:=by
   simp [flip,Turing.TM2.step,hm,Turing.TM2.stepAux,hc]
  rw [h1]
  exact ih (base+1) exit _ hag₁
 | @cond_false c p q t v S s' hc _ ih =>
  intro base exit h hag
  have hm : M ⟨base,by simp [numLabels] at h; omega⟩ =
   Turing.TM2.Stmt.branch c
    (Turing.TM2.Stmt.goto fun _=>⟨base+1,by simp [numLabels] at h; have:=numLabels_pos p; omega⟩)
    (Turing.TM2.Stmt.goto fun _=>⟨base+1+p.numLabels,by simp [numLabels] at h; have:=numLabels_pos q; omega⟩) :=
   hag _ _ (by simp [compileStmt])
  have hag₂ : Agrees M q (base+1+p.numLabels) exit (by simp [numLabels] at h; omega):=by
   intro l st hl
   have hne : l.val≠base:=by
    intro heq
    have hqn:=compileStmt_none_of_outside q (base+1+p.numLabels) exit (by simp [numLabels] at h; omega) l (by omega)
    rw [hqn] at hl; cases hl
   have hpn : compileStmt p (base+1) exit (by simp [numLabels] at h; omega) l=none:=by
    apply compileStmt_none_of_outside
    by_contra hcon
    have hqn:=compileStmt_none_of_outside q (base+1+p.numLabels) exit (by simp [numLabels] at h; omega) l (by omega)
    rw [hqn] at hl; cases hl
   exact hag l st (by simp only [compileStmt,hne,↓reduceIte]; rw [hpn,hl])
  rw [step_iter_add]
  have h1 : (flip bind (Turing.TM2.step M))^[1]
   (some ⟨some ⟨base,by simp [numLabels] at h; omega⟩,v,S⟩) =
   some ⟨some ⟨base+1+p.numLabels,by simp [numLabels] at h; have:=numLabels_pos q; omega⟩,v,S⟩:=by
   simp [flip,Turing.TM2.step,hm,Turing.TM2.stepAux,hc]
  rw [h1]
  exact ih (base+1+p.numLabels) exit _ hag₂
 | @while_false c body v S hc =>
  intro base exit h hag
  have hm : M ⟨base,by simp [numLabels] at h; omega⟩ =
   Turing.TM2.Stmt.branch c
    (Turing.TM2.Stmt.goto fun _=>⟨base+1,by simp [numLabels] at h; have:=numLabels_pos body; omega⟩)
    (Turing.TM2.Stmt.goto fun _=>exit) :=
   hag _ _ (by simp [compileStmt])
  simp [flip,Turing.TM2.step,hm,Turing.TM2.stepAux,hc]
 | @while_true c body t₁ t₂ v S s₂ s₃ hc _ _ ih₁ ih₂ =>
  intro base exit h hag
  have hm : M ⟨base,by simp [numLabels] at h; omega⟩ =
   Turing.TM2.Stmt.branch c
    (Turing.TM2.Stmt.goto fun _=>⟨base+1,by simp [numLabels] at h; have:=numLabels_pos body; omega⟩)
    (Turing.TM2.Stmt.goto fun _=>exit) :=
   hag _ _ (by simp [compileStmt])
  have hag_body : Agrees M body (base+1) ⟨base,by simp [numLabels] at h; omega⟩
   (by simp [numLabels] at h; omega):=by
   intro l st hl
   have hne : l.val≠base:=by
    intro heq
    have hbn:=compileStmt_none_of_outside body (base+1) ⟨base,by simp [numLabels] at h; omega⟩
     (by simp [numLabels] at h; omega) l (by omega)
    rw [hbn] at hl; cases hl
   exact hag l st (by simp only [compileStmt,hne,↓reduceIte]; exact hl)
  rw [step_iter_add,step_iter_add]
  have h1 : (flip bind (Turing.TM2.step M))^[1]
   (some ⟨some ⟨base,by simp [numLabels] at h; omega⟩,v,S⟩) =
   some ⟨some ⟨base+1,by simp [numLabels] at h; have:=numLabels_pos body; omega⟩,v,S⟩:=by
   simp [flip,Turing.TM2.step,hm,Turing.TM2.stepAux,hc]
  rw [h1,ih₁ (base+1) ⟨base,by simp [numLabels] at h; omega⟩ _ hag_body]
  exact ih₂ base exit h hag
def toFinTM2 [DecidableEq K] [Fintype K] [Fintype σ]
 (k₀ k₁ : K) (initState : σ) (p : Prog K σ) : Turing.FinTM2 where
 K:=K
 kDecidableEq:=inferInstance
 kFin:=inferInstance
 k₀:=k₀
 k₁:=k₁
 Γ:=fun _=>Sym
 Λ:=Fin (p.numLabels+1)
 main:=⟨0,Nat.succ_pos _⟩
 ΛFin:=inferInstance
 σ:=σ
 initialState:=initState
 σFin:=inferInstance
 Γk₀Fin:=inferInstance
 m:=fun l =>
  (compileStmt p 0 ⟨p.numLabels,Nat.lt_succ_self _⟩ (Nat.zero_add _ ▸ Nat.le_succ _) l).getD Turing.TM2.Stmt.halt
def outputsInTime_of_exec [DecidableEq K] [Fintype K] [Fintype σ]
 (k₀ k₁ : K) (initState : σ) (p : Prog K σ)
 (inp out : List Sym) (t bound : ℕ) (ht : t+1≤ bound)
 (hex : Exec p t
  (initState,fun k=>if k=k₀ then inp else [])
  (initState,fun k=>if k=k₁ then out else [])) :
 Turing.TM2OutputsInTime (toFinTM2 k₀ k₁ initState p) inp (some out) bound:=by
 let hle : 0+p.numLabels≤ p.numLabels+1:=by simp
 let exit : Fin (p.numLabels+1):=⟨p.numLabels,Nat.lt_succ_self _⟩
 let M : Fin (p.numLabels+1)→ Turing.TM2.Stmt (fun _ : K=>Sym) (Fin (p.numLabels+1)) σ :=
  fun l=>(compileStmt p 0 exit hle l).getD Turing.TM2.Stmt.halt
 have hag : Agrees M p 0 exit hle:=by
  intro l st hl
  dsimp only [M]; rw [hl]; rfl
 have hhalt : M exit=Turing.TM2.Stmt.halt:=by
  have hnone:=compileStmt_none_of_outside p 0 exit hle exit (Or.inr (by simp [exit]))
  dsimp only [M]; rw [hnone]; rfl
 have hsim:=exec_simulates M hex 0 exit hle hag
 dsimp only at hsim
 refine ⟨⟨t+1,?_⟩,ht⟩
 rw [step_iter_add]
 have hfinal : (flip bind (Turing.TM2.step M))^[1]
  (some ⟨some exit,initState,fun (k : K)=>if k=k₁ then out else []⟩) =
  some ⟨none,initState,fun (k : K)=>if k=k₁ then out else []⟩:=by
  simp [flip,Turing.TM2.step,hhalt,Turing.TM2.stepAux]
 change (flip bind (Turing.TM2.step M))^[1]
  ((flip bind (Turing.TM2.step M))^[t]
   (some ⟨some ⟨0,Nat.succ_pos _⟩,initState,fun (k : K)=>if k=k₀ then inp else []⟩)) =
  some ⟨none,initState,fun (k : K)=>if k=k₁ then out else []⟩
 rw [hsim,hfinal]
end Prog
inductive Bank where
 | inp | out | raw | rTm | bA | bB | bTm | oRv
 | reg (r : Fin 14)
 | arr (a : Fin 10)
 deriving DecidableEq
instance : Fintype Bank where
 elems :=
  {.inp,.out,.raw,.rTm,.bA,.bB,.bTm,.oRv} ∪
  (Finset.univ.image Bank.reg) ∪
  (Finset.univ.image Bank.arr)
 complete:=by
  intro b
  cases b <;> simp
structure RS where
 s1 : Option Sym
 s2 : Option Sym
 f1 : Bool
 f2 : Bool
 deriving DecidableEq
def initRegState : RS:=⟨none,none,false,false⟩
instance : Fintype RS :=
 Fintype.ofEquiv (Option Sym × Option Sym × Bool × Bool)
  { toFun:=fun ⟨a,b,c,d⟩=>⟨a,b,c,d⟩
    invFun:=fun ⟨a,b,c,d⟩=>⟨a,b,c,d⟩
    left_inv:=fun ⟨_,_,_,_⟩=>rfl
    right_inv:=fun ⟨_,_,_,_⟩=>rfl }
abbrev MProg:=Prog Bank RS
abbrev MConf:=Prog.Conf Bank RS
private instance : HPow MProg MProg MProg:=⟨Prog.seq⟩
private abbrev PE:=@Prog.Exec
private abbrev pk:=@Prog.peek Bank RS
private abbrev po:=@Prog.pop Bank RS
private abbrev pu:=@Prog.push Bank RS
private abbrev ld:=@Prog.load Bank RS
private abbrev cd:=@Prog.cond Bank RS
private abbrev wh:=@Prog.while Bank RS
private abbrev pSk:=@Prog.skip Bank RS
private abbrev pS {K σ : Type} [DecidableEq K] {p q : Prog K σ} {t1 t2 c1 c2 c3} (h1 : PE p t1 c1 c2) (h2 : PE q t2 c2 c3):=Prog.Exec.seq h1 h2
private abbrev pCT1 {p q : MProg} {t : ℕ} {v : RS} {S : Bank→ List Sym} {s' : MConf} (hc : v.f1=true) (h : PE p t (v,S) s'):=Prog.Exec.cond_true (c:=fun st : RS=>st.f1) (q:=q) hc h
private abbrev pCF1 {p q : MProg} {t : ℕ} {v : RS} {S : Bank→ List Sym} {s' : MConf} (hc : v.f1=false) (h : PE q t (v,S) s'):=Prog.Exec.cond_false (c:=fun st : RS=>st.f1) (p:=p) hc h
open Prog.Exec (cond_true cond_false)
def un0 (k : ℕ) : List Sym:=List.replicate k (some true)
def aE : List ℕ→ List Sym
 | []=>[]
 | x :: xs=>un0 x++[none]++aE xs
def pClear (k : Bank) : MProg :=
 pk k (fun st o=>{ st with s1:=o }) ^ wh (fun st=>st.s1.isSome) (
  po k (fun st _=>st) ^ pk k (fun st o=>{ st with s1:=o })
 )
lemma epCl (k : Bank) (v : RS) (S : Bank→ List Sym) :
 ∃ (t : ℕ) (v' : RS),t≤ 3*(S k).length+2 ∧v'.f1=v.f1∧v'.f2=v.f2 ∧PE (pClear k) t (v,S) (v',update S k []):=by
 have hloop : ∀ (L : List Sym) (v0 : RS) (S0 : Bank→ List Sym),S0 k=L→ v0.s1=L.head? → ∃ (t : ℕ) (v' : RS),t≤ 3*L.length+1 ∧v'.f1=v0.f1∧v'.f2=v0.f2 ∧PE (wh (fun st=>st.s1.isSome)
  (po k (fun st _=>st) ^ pk k (fun st o=>{ st with s1:=o })))
  t (v0,S0) (v',update S0 k []):=by
  intro L
  induction L with
  | nil =>
   intro v0 S0 hSk hs1
   refine ⟨1,v0,by omega,rfl,rfl,?_⟩
   have hupd : update S0 k []=S0:=by
    funext j; by_cases hjk : j=k
    · subst hjk; simp [hSk]
    · simp [hjk]
   rw [hupd]
   exact Prog.Exec.while_false (by simp [hs1])
  | cons a rest ih =>
   intro v0 S0 hSk hs1
   let S1:=update S0 k rest
   let v1 : RS:={ v0 with s1:=rest.head? }
   have hbody : PE
    (po k (fun st _=>st) ^ pk k (fun st o=>{ st with s1:=o }))
    2 (v0,S0) (v1,S1):=by
    have h1 : PE (po k (fun st _=>st)) 1 (v0,S0) (v0,S1):=by
     simpa [S1,hSk] using Prog.Exec.pop k (fun st _=>st) v0 S0
    have h2 : PE (pk k (fun st o=>{ st with s1:=o })) 1 (v0,S1) (v1,S1):=by
     simpa [v1,S1] using Prog.Exec.peek k (fun st o=>{ st with s1:=o }) v0 S1
    exact pS h1 h2
   obtain ⟨t',v',ht',hf1,hf2,hrest⟩:=ih v1 S1 (by simp [S1]) rfl
   have hupd : update S1 k []=update S0 k []:=by
    funext j; by_cases hjk : j=k <;> simp [S1,hjk]
   rw [hupd] at hrest
   refine ⟨1+2+t',v',by simp; omega,hf1,hf2,?_⟩
   exact Prog.Exec.while_true (by simp [hs1]) hbody hrest
 obtain ⟨t,v',ht,hf1,hf2,hwhile⟩:=hloop (S k) { v with s1:=(S k).head? } S rfl rfl
 refine ⟨1+t,v',by omega,hf1,hf2,?_⟩
 exact pS (Prog.Exec.peek k (fun st o=>{ st with s1:=o }) v S) hwhile
def pRevTransfer (src dst : Bank) : MProg :=
 pk src (fun st o=>{ st with s1:=o }) ^ wh (fun st=>st.s1.isSome) (
  po src (fun st o=>{ st with s1:=o }) ^ pu dst (fun st=>st.s1.getD none) ^ pk src (fun st o=>{ st with s1:=o })
 )
lemma exec_pRevTransfer {src dst : Bank} (hne : src≠dst) (v : RS) (S : Bank→ List Sym) :
 ∃ (t : ℕ) (v' : RS),t≤ 4*(S src).length+2 ∧v'.f1=v.f1∧v'.f2=v.f2 ∧PE (pRevTransfer src dst) t (v,S)
  (v',update (update S src []) dst ((S src).reverse++S dst)):=by
 have hloop : ∀ (L : List Sym) (v0 : RS) (S0 : Bank→ List Sym),S0 src=L→ v0.s1=L.head? → ∃ (t : ℕ) (v' : RS),t≤ 4*L.length+1 ∧v'.f1=v0.f1∧v'.f2=v0.f2 ∧PE (wh (fun st=>st.s1.isSome)
  (po src (fun st o=>{ st with s1:=o }) ^ pu dst (fun st=>st.s1.getD none) ^ pk src (fun st o=>{ st with s1:=o })))
  t (v0,S0)
  (v',update (update S0 src []) dst (L.reverse++S0 dst)):=by
  intro L
  induction L with
  | nil =>
   intro v0 S0 hS hs1
   refine ⟨1,v0,by omega,rfl,rfl,?_⟩
   have hupd : update (update S0 src []) dst ([]++S0 dst)=S0:=by
    funext j
    by_cases hjd : j=dst
    · subst hjd; simp
    · by_cases hjs : j=src
      · subst hjs; simp [hjd,hS]
      · simp [hjd,hjs]
   rw [List.reverse_nil,hupd]
   exact Prog.Exec.while_false (by simp [hs1])
  | cons a rest ih =>
   intro v0 S0 hS hs1
   let S1:=update S0 src rest
   let v1 : RS:={ v0 with s1:=some a }
   let S2:=update S1 dst (a :: S0 dst)
   let v2 : RS:={ v1 with s1:=rest.head? }
   have hS1_dst : S1 dst=S0 dst:=by simp [S1,Ne.symm hne]
   have hS2_src : S2 src=rest:=by simp [S2,hne,S1]
   have h1 : PE (po src (fun st o=>{ st with s1:=o })) 1 (v0,S0) (v1,S1):=by
    simpa [v1,S1,hS] using Prog.Exec.pop src (fun st o=>{ st with s1:=o }) v0 S0
   have h2 : PE (pu dst (fun st=>st.s1.getD none)) 1 (v1,S1) (v1,S2):=by
    simpa [S2,v1,hS1_dst] using Prog.Exec.push dst (fun st=>st.s1.getD none) v1 S1
   have h3 : PE (pk src (fun st o=>{ st with s1:=o })) 1 (v1,S2) (v2,S2):=by
    simpa [v2,hS2_src] using Prog.Exec.peek src (fun st o=>{ st with s1:=o }) v1 S2
   have hbody : PE _ 3 (v0,S0) (v2,S2) :=
    pS h1 (pS h2 h3)
   obtain ⟨t',v',ht',hf1,hf2,hrest⟩:=ih v2 S2 hS2_src rfl
   have hupd : update (update S2 src []) dst (rest.reverse++S2 dst) =
    update (update S0 src []) dst ((a :: rest).reverse++S0 dst):=by
    funext j
    by_cases hjd : j=dst
    · subst hjd; simp [S2,List.reverse_cons,append_assoc]
    · by_cases hjs : j=src
      · subst hjs; simp [hjd]
      · simp [hjd,hjs,S2,S1]
   rw [hupd] at hrest
   refine ⟨1+3+t',v',by simp; omega,hf1,hf2,?_⟩
   exact Prog.Exec.while_true (by simp [hs1]) hbody hrest
 obtain ⟨t,v',ht,hf1,hf2,hwhile⟩:=hloop (S src) { v with s1:=(S src).head? } S rfl rfl
 refine ⟨1+t,v',by omega,hf1,hf2,?_⟩
 exact pS (Prog.Exec.peek src (fun st o=>{ st with s1:=o }) v S) hwhile
def pCopyOnto (src dst tmp : Bank) : MProg :=
 pClear tmp ^ pRevTransfer src tmp ^ pk tmp (fun st o=>{ st with s1:=o }) ^ wh (fun st=>st.s1.isSome) (
  po tmp (fun st o=>{ st with s1:=o }) ^ pu src (fun st=>st.s1.getD none) ^ pu dst (fun st=>st.s1.getD none) ^ pk tmp (fun st o=>{ st with s1:=o })
 )
lemma exec_pCopyOnto {src dst tmp : Bank} (h1 : src≠dst) (h2 : src≠tmp) (h3 : dst≠tmp)
 (v : RS) (S : Bank→ List Sym) :
 ∃ (t : ℕ) (v' : RS),t≤ 9*(S src).length+3*(S tmp).length+8 ∧v'.f1=v.f1∧v'.f2=v.f2 ∧PE (pCopyOnto src dst tmp) t (v,S)
  (v',update (update S dst (S src++S dst)) tmp []):=by
 obtain ⟨t1,v1,ht1,hf11,hf21,he1⟩:=epCl tmp v S
 let S1:=update S tmp []
 obtain ⟨t2,v2,ht2,hf12,hf22,he2⟩:=exec_pRevTransfer h2 v1 S1
 let S2:=update (update S1 src []) tmp ((S1 src).reverse++S1 tmp)
 have hS1_src : S1 src=S src:=by simp [S1,h2]
 have hS1_tmp : S1 tmp=[]:=by simp [S1]
 have hS2_tmp : S2 tmp=(S src).reverse:=by simp [S2,hS1_src,hS1_tmp]
 have hloop : ∀ (L : List Sym) (va : RS) (Sa : Bank→ List Sym),Sa tmp=L→ va.s1=L.head? → ∃ (t : ℕ) (vb : RS),t≤ 5*L.length+1 ∧vb.f1=va.f1∧vb.f2=va.f2 ∧PE (wh (fun st=>st.s1.isSome)
  (po tmp (fun st o=>{ st with s1:=o }) ^ pu src (fun st=>st.s1.getD none) ^ pu dst (fun st=>st.s1.getD none) ^ pk tmp (fun st o=>{ st with s1:=o })))
  t (va,Sa)
  (vb,update (update (update Sa tmp [])
   src (L.reverse++Sa src)) dst (L.reverse++Sa dst)):=by
  intro L
  induction L with
  | nil =>
   intro va Sa hSt hs1
   refine ⟨1,va,by omega,rfl,rfl,?_⟩
   have hupd : update (update (update Sa tmp [])
    src ([]++Sa src)) dst ([]++Sa dst)=Sa:=by
    funext j
    by_cases hjd : j=dst
    · subst hjd; simp
    · by_cases hjs : j=src
      · subst hjs; simp [hjd]
      · by_cases hjt : j=tmp
        · subst hjt; simp [hjd,hjs,hSt]
        · simp [hjd,hjs,hjt]
   rw [List.reverse_nil,hupd]
   exact Prog.Exec.while_false (by simp [hs1])
  | cons a rest ih =>
   intro va Sa hSt hs1
   let Sa1:=update Sa tmp rest
   let va1 : RS:={ va with s1:=some a }
   let Sa2:=update Sa1 src (a :: Sa src)
   let Sa3:=update Sa2 dst (a :: Sa dst)
   let va2 : RS:={ va1 with s1:=rest.head? }
   have hSa1_src : Sa1 src=Sa src:=by simp [Sa1,h2]
   have hSa2_dst : Sa2 dst=Sa dst:=by simp [Sa2,Sa1,h1.symm,h3]
   have hSa3_tmp : Sa3 tmp=rest:=by simp [Sa3,Sa2,Sa1,h3.symm,h2.symm]
   have p1 : PE (po tmp (fun st o=>{ st with s1:=o })) 1 (va,Sa) (va1,Sa1):=by
    simpa [va1,Sa1,hSt] using Prog.Exec.pop tmp (fun st o=>{ st with s1:=o }) va Sa
   have p2 : PE (pu src (fun st=>st.s1.getD none)) 1 (va1,Sa1) (va1,Sa2):=by
    simpa [Sa2,va1,hSa1_src] using Prog.Exec.push src (fun st=>st.s1.getD none) va1 Sa1
   have p3 : PE (pu dst (fun st=>st.s1.getD none)) 1 (va1,Sa2) (va1,Sa3):=by
    simpa [Sa3,va1,hSa2_dst] using Prog.Exec.push dst (fun st=>st.s1.getD none) va1 Sa2
   have p4 : PE (pk tmp (fun st o=>{ st with s1:=o })) 1 (va1,Sa3) (va2,Sa3):=by
    simpa [va2,hSa3_tmp] using Prog.Exec.peek tmp (fun st o=>{ st with s1:=o }) va1 Sa3
   have hbody : PE _ 4 (va,Sa) (va2,Sa3) :=
    pS p1 (pS p2 (pS p3 p4))
   obtain ⟨t',vb,ht',hf1',hf2',hrest⟩:=ih va2 Sa3 hSa3_tmp rfl
   have hupd : update (update (update Sa3 tmp [])
    src (rest.reverse++Sa3 src)) dst (rest.reverse++Sa3 dst) =
    update (update (update Sa tmp [])
     src ((a :: rest).reverse++Sa src)) dst ((a :: rest).reverse++Sa dst):=by
    funext j
    by_cases hjd : j=dst
    · subst hjd; simp [Sa3,List.reverse_cons,append_assoc]
    · by_cases hjs : j=src
      · subst hjs; simp [hjd,Sa3,Sa2,List.reverse_cons,append_assoc]
      · by_cases hjt : j=tmp
        · subst hjt; simp [hjd,hjs]
        · simp [hjd,hjs,hjt,Sa3,Sa2,Sa1]
   rw [hupd] at hrest
   refine ⟨1+4+t',vb,by simp; omega,hf1',hf2',?_⟩
   exact Prog.Exec.while_true (by simp [hs1]) hbody hrest
 obtain ⟨t3,v3,ht3,hf13,hf23,he3⟩:=hloop (S src).reverse { v2 with s1:=(S src).reverse.head? } S2 hS2_tmp rfl
 have hS2_src : S2 src=[]:=by simp [S2,h2]
 have hS2_dst : S2 dst=S dst:=by simp [S2,S1,h3,h1.symm]
 have hfinal_eq : update (update (update S2 tmp [])
  src ((S src).reverse.reverse++S2 src)) dst ((S src).reverse.reverse++S2 dst) =
  update (update S dst (S src++S dst)) tmp []:=by
  funext j
  rw [List.reverse_reverse,hS2_src,hS2_dst,List.append_nil]
  by_cases hjt : j=tmp
  · subst hjt; simp [h3.symm,h2.symm]
  · by_cases hjd : j=dst
    · subst hjd; simp [hjt]
    · by_cases hjs : j=src
      · subst hjs; simp [hjd,hjt]
      · simp [hjd,hjs,hjt,S2,S1]
 rw [hfinal_eq] at he3
 rw [hS1_src] at ht2
 rw [length_reverse] at ht3
 refine ⟨t1+(t2+(1+t3)),v3,by omega,by rw [hf13,hf12,hf11],by rw [hf23,hf22,hf21],?_⟩
 exact pS he1 (pS he2
  (pS (by simpa [hS2_tmp] using Prog.Exec.peek tmp (fun st o=>{ st with s1:=o }) v2 S2) he3))
def pCopyStack (src dst tmp : Bank) : MProg :=
 pClear dst ^ pCopyOnto src dst tmp
lemma epCS {src dst tmp : Bank} (h1 : src≠dst) (h2 : src≠tmp) (h3 : dst≠tmp)
 (v : RS) (S : Bank→ List Sym) :
 ∃ (t : ℕ) (v' : RS),t≤ 9*(S src).length+3*(S dst).length+3*(S tmp).length+10 ∧v'.f1=v.f1∧v'.f2=v.f2 ∧PE (pCopyStack src dst tmp) t (v,S)
  (v',update (update S dst (S src)) tmp []):=by
 obtain ⟨t1,v1,ht1,hf11,hf21,he1⟩:=epCl dst v S
 let S1:=update S dst []
 obtain ⟨t2,v2,ht2,hf12,hf22,he2⟩:=exec_pCopyOnto h1 h2 h3 v1 S1
 have hS1_src : S1 src=S src:=by simp [S1,h1]
 have hS1_tmp : S1 tmp=S tmp:=by simp [S1,h3.symm]
 have hS1_dst : S1 dst=[]:=by simp [S1]
 rw [hS1_src,hS1_tmp] at ht2
 have hfinal : update (update S1 dst (S1 src++S1 dst)) tmp [] =
  update (update S dst (S src)) tmp []:=by
  rw [hS1_src,hS1_dst,List.append_nil]
  funext j; by_cases hjt : j=tmp <;> by_cases hjd : j=dst <;> simp [S1,hjt,hjd]
 rw [hfinal] at he2
 exact ⟨t1+t2,v2,by omega,hf12.trans hf11,hf22.trans hf21,pS he1 he2⟩
def pSetZero (r : Fin 14) : MProg:=pClear (.reg r)
def pInc (r : Fin 14) : MProg:=pu (.reg r) (fun _=>some true)
def pDec (r : Fin 14) : MProg:=po (.reg r) (fun st _=>st)
def pCopyReg (rSrc rDst : Fin 14) : MProg :=
 pCopyStack (.reg rSrc) (.reg rDst) (.arr 9)
def pCmpReg (r1 r2 : Fin 14) : MProg :=
 pClear (.arr 8) ^ pClear (.arr 9) ^ pk (.reg r1) (fun st o=>{ st with s1:=o }) ^ pk (.reg r2) (fun st o=>{ st with s2:=o }) ^ wh (fun st=>st.s1.isSome && st.s2.isSome) (
  po (.reg r1) (fun st o=>{ st with s1:=o }) ^ pu (.arr 8) (fun st=>st.s1.getD none) ^ po (.reg r2) (fun st o=>{ st with s2:=o }) ^ pu (.arr 9) (fun st=>st.s2.getD none) ^ pk (.reg r1) (fun st o=>{ st with s1:=o }) ^ pk (.reg r2) (fun st o=>{ st with s2:=o })
 ) ^ ld (fun st=>{ st with
  f1:=(!st.s1.isSome) && (!st.s2.isSome),f2:=(!st.s1.isSome) && st.s2.isSome }) ^
 pRevTransfer (.arr 8) (.reg r1) ^ pRevTransfer (.arr 9) (.reg r2)
lemma epCm {r1 r2 : Fin 14} (hne : r1≠r2) (k1 k2 : ℕ)
 (v : RS) (S : Bank→ List Sym)
 (h1 : S (.reg r1)=un0 k1) (h2 : S (.reg r2)=un0 k2) :
 ∃ (t : ℕ) (v' : RS),t≤ 15*(k1+k2)+3*(S (.arr 8)).length+3*(S (.arr 9)).length+20 ∧v'.f1=decide (k1=k2)∧v'.f2=decide (k1 < k2) ∧PE (pCmpReg r1 r2) t (v,S)
  (v',update (update S (.arr 8) []) (.arr 9) []):=by
 obtain ⟨t1,v1,ht1,_,_,he1⟩:=epCl (.arr 8) v S
 let S1:=update S (.arr 8) []
 obtain ⟨t2,v2,ht2,_,_,he2⟩:=epCl (.arr 9) v1 S1
 let S2:=update S1 (.arr 9) []
 have hS2_r1 : S2 (.reg r1)=un0 k1:=by simp [S2,S1,h1]
 have hS2_r2 : S2 (.reg r2)=un0 k2:=by simp [S2,S1,h2]
 have hS2_a8 : S2 (.arr 8)=[]:=by simp [S2,S1]
 have hS2_a9 : S2 (.arr 9)=[]:=by simp [S2]
 have hloop : ∀ (a b : ℕ) (va : RS) (Sa : Bank→ List Sym),Sa (.reg r1)=un0 a→ Sa (.reg r2)=un0 b → va.s1=(un0 a).head?→ va.s2=(un0 b).head? → ∃ (t : ℕ) (vb : RS),t≤ 7*min a b+1 ∧vb.s1=(un0 (a - min a b)).head? ∧vb.s2=(un0 (b - min a b)).head? ∧PE (wh (fun st=>st.s1.isSome && st.s2.isSome) (
  po (.reg r1) (fun st o=>{ st with s1:=o }) ^ pu (.arr 8) (fun st=>st.s1.getD none) ^ po (.reg r2) (fun st o=>{ st with s2:=o }) ^ pu (.arr 9) (fun st=>st.s2.getD none) ^ pk (.reg r1) (fun st o=>{ st with s1:=o }) ^ pk (.reg r2) (fun st o=>{ st with s2:=o })))
  t (va,Sa)
  (vb,update (update (update (update Sa
   (.reg r1) (un0 (a - min a b)))
   (.arr 8) (un0 (min a b)++Sa (.arr 8)))
   (.reg r2) (un0 (b - min a b)))
   (.arr 9) (un0 (min a b)++Sa (.arr 9))):=by
  intro a
  induction a with
  | zero =>
   intro b va Sa ha hb hs1 hs2
   refine ⟨1,va,by omega,by simpa using hs1,by simpa using hs2,?_⟩
   have hupd : update (update (update (update Sa
    (.reg r1) (un0 0)) (.arr 8) (un0 0++Sa (.arr 8)))
    (.reg r2) (un0 b)) (.arr 9) (un0 0++Sa (.arr 9))=Sa:=by
    funext j
    by_cases h9 : j=.arr 9
    · subst h9; simp [un0]
    · by_cases h2' : j=.reg r2
      · subst h2'; simp [h9,hb]
      · by_cases h8 : j=.arr 8
        · subst h8; simp [h9,h2',un0]
        · by_cases h1' : j=.reg r1
          · subst h1'; simp [h9,h2',h8,ha]
          · simp [h9,h2',h8,h1']
   simp only [Nat.zero_min,Nat.sub_zero,hupd]
   exact Prog.Exec.while_false (by simp [hs1,un0])
  | succ a ih =>
   intro b va Sa ha hb hs1 hs2
   cases b with
   | zero =>
    refine ⟨1,va,by omega,by simpa using hs1,by simpa using hs2,?_⟩
    have hupd : update (update (update (update Sa
     (.reg r1) (un0 (a+1))) (.arr 8) (un0 0++Sa (.arr 8)))
     (.reg r2) (un0 0)) (.arr 9) (un0 0++Sa (.arr 9))=Sa:=by
     funext j
     by_cases h9 : j=.arr 9
     · subst h9; simp [un0]
     · by_cases h2' : j=.reg r2
       · subst h2'; simp [h9,hb]
       · by_cases h8 : j=.arr 8
         · subst h8; simp [h9,h2',un0]
         · by_cases h1' : j=.reg r1
           · subst h1'; simp [h9,h2',h8,ha]
           · simp [h9,h2',h8,h1']
    simp only [Nat.min_zero,Nat.sub_zero,hupd]
    exact Prog.Exec.while_false (by simp [hs2,un0])
   | succ b =>
    let Sa1:=update Sa (.reg r1) (un0 a)
    let va1 : RS:={ va with s1:=some (some true) }
    let Sa2:=update Sa1 (.arr 8) (some true :: Sa (.arr 8))
    let Sa3:=update Sa2 (.reg r2) (un0 b)
    let va2 : RS:={ va1 with s2:=some (some true) }
    let Sa4:=update Sa3 (.arr 9) (some true :: Sa (.arr 9))
    let va3 : RS:={ va2 with s1:=(un0 a).head? }
    let va4 : RS:={ va3 with s2:=(un0 b).head? }
    have hp1 : PE (po (.reg r1) (fun st o=>{ st with s1:=o })) 1 (va,Sa) (va1,Sa1):=by
     simpa [va1,Sa1,ha,un0,List.replicate_succ] using Prog.Exec.pop (.reg r1) (fun st o=>{ st with s1:=o }) va Sa
    have hp2 : PE (pu (.arr 8) (fun st=>st.s1.getD none)) 1 (va1,Sa1) (va1,Sa2):=by
     simpa [Sa2,Sa1,va1] using Prog.Exec.push (.arr 8) (fun st=>st.s1.getD none) va1 Sa1
    have hp3 : PE (po (.reg r2) (fun st o=>{ st with s2:=o })) 1 (va1,Sa2) (va2,Sa3):=by
     have : Sa2 (.reg r2)=un0 (b+1):=by simp [Sa2,Sa1,hne.symm,hb]
     simpa [va2,Sa3,this,un0,List.replicate_succ] using Prog.Exec.pop (.reg r2) (fun st o=>{ st with s2:=o }) va1 Sa2
    have hp4 : PE (pu (.arr 9) (fun st=>st.s2.getD none)) 1 (va2,Sa3) (va2,Sa4):=by
     have : Sa3 (.arr 9)=Sa (.arr 9):=by simp [Sa3,Sa2,Sa1]
     simpa [Sa4,va2,this] using Prog.Exec.push (.arr 9) (fun st=>st.s2.getD none) va2 Sa3
    have hp5 : PE (pk (.reg r1) (fun st o=>{ st with s1:=o })) 1 (va2,Sa4) (va3,Sa4):=by
     have : Sa4 (.reg r1)=un0 a:=by simp [Sa4,Sa3,Sa2,Sa1,hne]
     simpa [va3,this] using Prog.Exec.peek (.reg r1) (fun st o=>{ st with s1:=o }) va2 Sa4
    have hp6 : PE (pk (.reg r2) (fun st o=>{ st with s2:=o })) 1 (va3,Sa4) (va4,Sa4):=by
     have : Sa4 (.reg r2)=un0 b:=by simp [Sa4,Sa3]
     simpa [va4,this] using Prog.Exec.peek (.reg r2) (fun st o=>{ st with s2:=o }) va3 Sa4
    have hbody : PE _ 6 (va,Sa) (va4,Sa4) :=
     pS hp1 (pS hp2 (pS hp3
      (pS hp4 (pS hp5 hp6))))
    obtain ⟨t',vb,ht',hvs1,hvs2,hrest⟩:=ih b va4 Sa4
     (by simp [Sa4,Sa3,Sa2,Sa1,hne]) (by simp [Sa4,Sa3]) rfl rfl
    have hmin : min (a+1) (b+1)=min a b+1:=Nat.succ_min_succ a b
    have hsub1 : (a+1) - min (a+1) (b+1)=a - min a b:=by omega
    have hsub2 : (b+1) - min (a+1) (b+1)=b - min a b:=by omega
    have hun_add : ∀ n0 L,un0 n0++(some true :: L)=un0 (n0+1)++L:=by
     intro n0 L; simp [un0,List.replicate_succ',append_assoc]
    have hupd : update (update (update (update Sa4
     (.reg r1) (un0 (a - min a b)))
     (.arr 8) (un0 (min a b)++Sa4 (.arr 8)))
     (.reg r2) (un0 (b - min a b)))
     (.arr 9) (un0 (min a b)++Sa4 (.arr 9)) =
     update (update (update (update Sa
      (.reg r1) (un0 ((a+1) - min (a+1) (b+1))))
      (.arr 8) (un0 (min (a+1) (b+1))++Sa (.arr 8)))
      (.reg r2) (un0 ((b+1) - min (a+1) (b+1))))
      (.arr 9) (un0 (min (a+1) (b+1))++Sa (.arr 9)):=by
     rw [hsub1,hsub2,hmin]
     funext j
     by_cases h9 : j=.arr 9
     · subst h9; simp [Sa4,hun_add]
     · by_cases h2' : j=.reg r2
       · subst h2'; simp [h9]
       · by_cases h8 : j=.arr 8
         · subst h8; simp [h9,h2',Sa4,Sa3,Sa2,hun_add]
         · by_cases h1' : j=.reg r1
           · subst h1'; simp [h9,h2',h8]
           · simp [h9,h2',h8,h1',Sa4,Sa3,Sa2,Sa1]
    rw [hupd] at hrest
    refine ⟨1+6+t',vb,by omega,by rwa [hsub1],by rwa [hsub2],?_⟩
    exact Prog.Exec.while_true (by simp [hs1,hs2,un0]) hbody hrest
 let v3 : RS:={ v2 with s1:=(un0 k1).head? }
 let v4 : RS:={ v3 with s2:=(un0 k2).head? }
 obtain ⟨t3,v5,ht3,hv5s1,hv5s2,he3⟩:=hloop k1 k2 v4 S2 hS2_r1 hS2_r2 rfl rfl
 let S3:=update (update (update (update S2
  (.reg r1) (un0 (k1 - min k1 k2)))
  (.arr 8) (un0 (min k1 k2)++S2 (.arr 8)))
  (.reg r2) (un0 (k2 - min k1 k2)))
  (.arr 9) (un0 (min k1 k2)++S2 (.arr 9))
 let v6 : RS:={ v5 with
  f1:=(!v5.s1.isSome) && (!v5.s2.isSome),f2:=(!v5.s1.isSome) && v5.s2.isSome }
 have hf1 : v6.f1=decide (k1=k2):=by
  simp only [v6,hv5s1,hv5s2]
  by_cases h : k1=k2
  · subst h; simp [un0]
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · have h1' : k1 - min k1 k2=0:=by omega
      have h2' : ∃ d,k2 - min k1 k2=d+1:=⟨k2 - k1 - 1,by omega⟩
      rcases h2' with ⟨d,hd⟩
      simp [h,h1',hd,un0]
    · have h1' : ∃ d,k1 - min k1 k2=d+1:=⟨k1 - k2 - 1,by omega⟩
      rcases h1' with ⟨d,hd⟩
      simp [h,hd,un0]
 have hf2 : v6.f2=decide (k1 < k2):=by
  simp only [v6,hv5s1,hv5s2]
  by_cases hlt : k1 < k2
  · have h1' : k1 - min k1 k2=0:=by omega
    have h2' : ∃ d,k2 - min k1 k2=d+1:=⟨k2 - k1 - 1,by omega⟩
    rcases h2' with ⟨d,hd⟩
    simp [hlt,h1',hd,un0]
  · by_cases heq : k1=k2
    · subst heq; simp [un0]
    · have h1' : ∃ d,k1 - min k1 k2=d+1:=⟨k1 - k2 - 1,by omega⟩
      rcases h1' with ⟨d,hd⟩
      simp [hlt,hd,un0]
 obtain ⟨t4,v7,ht4,hf17,hf27,he4⟩:=exec_pRevTransfer ((fun h=>by cases h) : Bank.arr 8≠Bank.reg r1) v6 S3
 let S4:=update (update S3 (.arr 8) []) (.reg r1) ((S3 (.arr 8)).reverse++S3 (.reg r1))
 obtain ⟨t5,v8,ht5,hf18,hf28,he5⟩:=exec_pRevTransfer ((fun h=>by cases h) : Bank.arr 9≠Bank.reg r2) v7 S4
 have hS3_a8 : S3 (.arr 8)=un0 (min k1 k2):=by simp [S3,hS2_a8]
 have hS4_a9 : S4 (.arr 9)=un0 (min k1 k2):=by simp [S4,S3,hS2_a9]
 have hrev_un : ∀ n0,(un0 n0).reverse=un0 n0:=fun n0=>by simp [un0]
 have hun_app : ∀ a b,un0 a++un0 b=un0 (a+b):=fun a b=>by
  unfold un0; rw [List.replicate_add]
 have hfinal : update (update S4 (.arr 9) []) (.reg r2) ((S4 (.arr 9)).reverse++S4 (.reg r2)) =
  update (update S (.arr 8) []) (.arr 9) []:=by
  funext j
  have hS3_r1 : S3 (.reg r1)=un0 (k1 - min k1 k2):=by simp [S3,hne]
  have hS4_r2 : S4 (.reg r2)=un0 (k2 - min k1 k2):=by simp [S4,S3,hne.symm]
  by_cases h9 : j=.arr 9
  · subst h9; simp
  · by_cases h8 : j=.arr 8
    · subst h8; simp [h9,S4]
    · by_cases hr2 : j=.reg r2
      · subst hr2
        rw [uSf,hS4_a9,hS4_r2,hrev_un,hun_app]
        rw [uNe (fun h=>by cases h),uNe (fun h=>by cases h),h2]
        congr 1; omega
      · by_cases hr1 : j=.reg r1
        · subst hr1
          rw [uNe hr2,uNe h9]
          dsimp only [S4]
          rw [uSf,hS3_a8,hS3_r1,hrev_un,hun_app]
          rw [uNe (fun h=>by cases h),uNe (fun h=>by cases h),h1]
          congr 1; omega
        · simp [h9,h8,hr2,hr1,S4,S3,S2,S1]
 rw [hfinal] at he5
 have hS1_a9 : S1 (.arr 9)=S (.arr 9):=by simp [S1]
 rw [hS1_a9] at ht2
 rw [hS3_a8] at ht4
 rw [hS4_a9] at ht5
 have hlen_un : ∀ n0,(un0 n0).length=n0:=fun n0=>by simp [un0]
 rw [hlen_un] at ht4 ht5
 have hp1 : PE (pk (.reg r1) (fun st o=>{ st with s1:=o })) 1 (v2,S2) (v3,S2):=by
  simpa [v3,hS2_r1] using Prog.Exec.peek (.reg r1) (fun st o=>{ st with s1:=o }) v2 S2
 have hp2 : PE (pk (.reg r2) (fun st o=>{ st with s2:=o })) 1 (v3,S2) (v4,S2):=by
  simpa [v4,hS2_r2] using Prog.Exec.peek (.reg r2) (fun st o=>{ st with s2:=o }) v3 S2
 have hld : PE (ld (fun st=>{ st with
  f1:=(!st.s1.isSome) && (!st.s2.isSome),f2:=(!st.s1.isSome) && st.s2.isSome })) 1 (v5,S3) (v6,S3) :=
  Prog.Exec.load _ v5 S3
 refine ⟨t1+(t2+(1+(1+(t3+(1+(t4+t5)))))),v8,by omega,
  by rw [hf18,hf17,hf1],by rw [hf28,hf27,hf2],?_⟩
 exact pS he1 (pS he2 (pS hp1 (pS hp2
  (pS he3 (pS hld (pS he4 he5))))))
lemma unL (k : ℕ) : (un0 k).length=k:=by simp [un0]
lemma unary_reverse (k : ℕ) : (un0 k).reverse=un0 k:=by simp [un0]
lemma unA (a b : ℕ) : un0 a++un0 b=un0 (a+b):=by
 unfold un0; rw [List.replicate_add]
lemma reg_ne_arr (r : Fin 14) (a : Fin 10) : Bank.reg r≠Bank.arr a:=fun h=>by cases h
lemma arr_ne_reg (a : Fin 10) (r : Fin 14) : Bank.arr a≠Bank.reg r:=fun h=>by cases h
lemma epSZ (r : Fin 14) (v : RS) (S : Bank→ List Sym) :
 ∃ (t : ℕ) (v' : RS),t≤ 3*(S (.reg r)).length+2 ∧v'.f1=v.f1∧v'.f2=v.f2 ∧PE (pSetZero r) t (v,S) (v',update S (.reg r) (un0 0)) :=
 epCl (.reg r) v S
lemma epIn (r : Fin 14) (k : ℕ) (v : RS) (S : Bank→ List Sym)
 (hr : S (.reg r)=un0 k) :
 PE (pInc r) 1 (v,S) (v,update S (.reg r) (un0 (k+1))):=by
 simpa [pInc,hr,un0,List.replicate_succ] using Prog.Exec.push (.reg r) (fun _=>some true) v S
lemma epDe (r : Fin 14) (k : ℕ) (v : RS) (S : Bank→ List Sym)
 (hr : S (.reg r)=un0 (k+1)) :
 PE (pDec r) 1 (v,S) (v,update S (.reg r) (un0 k)):=by
 simpa [pDec,hr,un0,List.replicate_succ] using Prog.Exec.pop (.reg r) (fun st _=>st) v S
lemma epCR {rSrc rDst : Fin 14} (hne : rSrc≠rDst) (k : ℕ)
 (v : RS) (S : Bank→ List Sym) (hr : S (.reg rSrc)=un0 k) :
 ∃ (t : ℕ) (v' : RS),t≤ 9*k+3*(S (.reg rDst)).length+3*(S (.arr 9)).length+10 ∧v'.f1=v.f1∧v'.f2=v.f2 ∧PE (pCopyReg rSrc rDst) t (v,S)
  (v',update (update S (.reg rDst) (un0 k)) (.arr 9) []):=by
 obtain ⟨t,v',ht,hf1,hf2,hex⟩:=epCS (src:=.reg rSrc) (dst:=.reg rDst) (tmp:=.arr 9)
  (fun h=>hne (Bank.reg.inj h)) (reg_ne_arr rSrc 9) (reg_ne_arr rDst 9) v S
 rw [hr,unL] at ht
 rw [hr] at hex
 exact ⟨t,v',ht,hf1,hf2,hex⟩
def pDoubleReg (r : Fin 14) : MProg :=
 pClear (.arr 9) ^ pRevTransfer (.reg r) (.arr 9) ^ pk (.arr 9) (fun st o=>{ st with s1:=o }) ^ wh (fun st=>st.s1.isSome) (
  po (.arr 9) (fun st _=>st) ^ pu (.reg r) (fun _=>some true) ^ pu (.reg r) (fun _=>some true) ^ pk (.arr 9) (fun st o=>{ st with s1:=o })
 )
lemma exec_pDoubleReg (r : Fin 14) (k : ℕ) (v : RS) (S : Bank→ List Sym)
 (hr : S (.reg r)=un0 k) :
 ∃ (t : ℕ) (v' : RS),t≤ 9*k+3*(S (.arr 9)).length+8 ∧v'.f1=v.f1∧v'.f2=v.f2 ∧PE (pDoubleReg r) t (v,S)
  (v',update (update S (.reg r) (un0 (2*k))) (.arr 9) []):=by
 obtain ⟨t1,v1,ht1,hf11,hf21,he1⟩:=epCl (.arr 9) v S
 let S1:=update S (.arr 9) []
 obtain ⟨t2,v2,ht2,hf12,hf22,he2⟩:=exec_pRevTransfer (reg_ne_arr r 9) v1 S1
 let S2:=update (update S1 (.reg r) []) (.arr 9) ((S1 (.reg r)).reverse++S1 (.arr 9))
 have hS1_r : S1 (.reg r)=un0 k:=by simp [S1,hr]
 have hS2_a9 : S2 (.arr 9)=un0 k:=by
  simp only [S2,uSf,hS1_r,S1,List.append_nil,unary_reverse]
 have hS2_r : S2 (.reg r)=[]:=by simp [S2]
 have hloop : ∀ (n0 m0 : ℕ) (va : RS) (Sa : Bank→ List Sym),Sa (.arr 9)=un0 n0→ Sa (.reg r)=un0 m0→ va.s1=(un0 n0).head? → ∃ (t : ℕ) (vb : RS),t≤ 5*n0+1 ∧vb.f1=va.f1∧vb.f2=va.f2 ∧PE (wh (fun st=>st.s1.isSome) (
  po (.arr 9) (fun st _=>st) ^ pu (.reg r) (fun _=>some true) ^ pu (.reg r) (fun _=>some true) ^ pk (.arr 9) (fun st o=>{ st with s1:=o })))
  t (va,Sa)
  (vb,update (update Sa (.arr 9) []) (.reg r) (un0 (2*n0+m0))):=by
  intro n0
  induction n0 with
  | zero =>
   intro m0 va Sa ha hm hs1
   refine ⟨1,va,by omega,rfl,rfl,?_⟩
   have hupd : update (update Sa (.arr 9) []) (.reg r) (un0 (2*0+m0))=Sa:=by
    funext j
    by_cases hjr : j=.reg r
    · subst hjr; simp [hm]
    · by_cases hj9 : j=.arr 9
      · subst hj9; simp [hjr,ha,un0]
      · simp [hjr,hj9]
   rw [hupd]
   exact Prog.Exec.while_false (by simp [hs1,un0])
  | succ n0 ih =>
   intro m0 va Sa ha hm hs1
   let Sa1:=update Sa (.arr 9) (un0 n0)
   let Sa2:=update Sa1 (.reg r) (un0 (m0+1))
   let Sa3:=update Sa2 (.reg r) (un0 (m0+2))
   let va1 : RS:={ va with s1:=(un0 n0).head? }
   have p1 : PE (po (.arr 9) (fun st _=>st)) 1 (va,Sa) (va,Sa1):=by
    simpa [Sa1,ha,un0,List.replicate_succ] using Prog.Exec.pop (.arr 9) (fun st _=>st) va Sa
   have p2 : PE (pu (.reg r) (fun _=>some true)) 1 (va,Sa1) (va,Sa2):=by
    have : Sa1 (.reg r)=un0 m0:=by simp [Sa1,hm]
    simpa [Sa2,this,un0,List.replicate_succ] using Prog.Exec.push (.reg r) (fun _=>some true) va Sa1
   have p3 : PE (pu (.reg r) (fun _=>some true)) 1 (va,Sa2) (va,Sa3):=by
    have : Sa2 (.reg r)=un0 (m0+1):=by simp [Sa2]
    simpa [Sa3,this,un0,List.replicate_succ] using Prog.Exec.push (.reg r) (fun _=>some true) va Sa2
   have p4 : PE (pk (.arr 9) (fun st o=>{ st with s1:=o })) 1 (va,Sa3) (va1,Sa3):=by
    have : Sa3 (.arr 9)=un0 n0:=by simp [Sa3,Sa2,Sa1]
    simpa [va1,this] using Prog.Exec.peek (.arr 9) (fun st o=>{ st with s1:=o }) va Sa3
   have hbody : PE _ 4 (va,Sa) (va1,Sa3) :=
    pS p1 (pS p2 (pS p3 p4))
   obtain ⟨t',vb,ht',hf1',hf2',hrest⟩:=ih (m0+2) va1 Sa3 (by simp [Sa3,Sa2,Sa1]) (by simp [Sa3]) rfl
   have hupd : update (update Sa3 (.arr 9) []) (.reg r) (un0 (2*n0+(m0+2))) =
    update (update Sa (.arr 9) []) (.reg r) (un0 (2*(n0+1)+m0)):=by
    have hnum : 2*n0+(m0+2)=2*(n0+1)+m0:=by omega
    rw [hnum]
    funext j
    by_cases hjr : j=.reg r
    · subst hjr; simp
    · by_cases hj9 : j=.arr 9
      · subst hj9; simp [hjr]
      · simp [hjr,hj9,Sa3,Sa2,Sa1]
   rw [hupd] at hrest
   refine ⟨1+4+t',vb,by omega,hf1',hf2',?_⟩
   exact Prog.Exec.while_true (by simp [hs1,un0]) hbody hrest
 obtain ⟨t3,v3,ht3,hf13,hf23,he3⟩:=hloop k 0 { v2 with s1:=(un0 k).head? } S2 hS2_a9 hS2_r rfl
 have hfinal : update (update S2 (.arr 9) []) (.reg r) (un0 (2*k+0)) =
  update (update S (.reg r) (un0 (2*k))) (.arr 9) []:=by
  funext j
  by_cases hj9 : j=.arr 9
  · subst hj9; simp
  · by_cases hjr : j=.reg r
    · subst hjr; simp [hj9]
    · simp [hj9,hjr,S2,S1]
 rw [hfinal] at he3
 rw [hS1_r,unL] at ht2
 refine ⟨t1+(t2+(1+t3)),v3,by omega,by rw [hf13,hf12,hf11],by rw [hf23,hf22,hf21],?_⟩
 exact pS he1 (pS he2
  (pS (by simpa [hS2_a9] using Prog.Exec.peek (.arr 9) (fun st o=>{ st with s1:=o }) v2 S2) he3))
def aB (a : Fin 8) : Bank:=.arr ⟨a.val,by omega⟩
lemma aN8 (a : Fin 8) : aB a≠.arr 8:=by
 intro h; have:=congrArg Fin.val (Bank.arr.inj h); dsimp at this; have:=a.isLt; omega
lemma aN9 (a : Fin 8) : aB a≠.arr 9:=by
 intro h; have:=congrArg Fin.val (Bank.arr.inj h); dsimp at this; have:=a.isLt; omega
lemma rNA (r : Fin 14) (a : Fin 8) : Bank.reg r≠aB a:=fun h=>by cases h
lemma aNR (a : Fin 8) (r : Fin 14) : aB a≠Bank.reg r:=fun h=>by cases h
lemma arrEnc_append (L₁ L₂ : List ℕ) : aE (L₁++L₂)=aE L₁++aE L₂:=by
 induction L₁ with
 | nil=>rfl
 | cons x xs ih=>simp [aE,ih,append_assoc]
lemma aELL (L : List ℕ) (B : ℕ) (hB : ∀ x ∈ L,x≤ B) :
 (aE L).length≤ L.length*(B+1):=by
 induction L with
 | nil=>simp [aE]
 | cons x xs ih =>
  have hx : x≤ B:=hB x (by simp)
  have hxs:=ih fun y hy=>hB y (by simp [hy])
  simp only [aE,length_append,unL,List.length_cons,length_nil]
  nlinarith
def pAppendArr (a : Fin 8) (rVal : Fin 14) : MProg :=
 pClear (.arr 8) ^ pRevTransfer (aB a) (.arr 8) ^ pu (aB a) (fun _=>none) ^ pCopyOnto (.reg rVal) (aB a) (.arr 9) ^ pRevTransfer (.arr 8) (aB a)
lemma epAA (a : Fin 8) (rVal : Fin 14) (L : List ℕ) (val : ℕ)
 (v : RS) (S : Bank→ List Sym)
 (ha : S (aB a)=aE L) (hr : S (.reg rVal)=un0 val) :
 ∃ (t : ℕ) (v' : RS),t≤ 8*(aE L).length+9*val+3*(S (.arr 8)).length+3*(S (.arr 9)).length+18 ∧v'.f1=v.f1∧v'.f2=v.f2 ∧PE (pAppendArr a rVal) t (v,S)
  (v',update (update (update S
   (aB a) (aE (L++[val]))) (.arr 8) []) (.arr 9) []):=by
 have h8 : aB a≠.arr 8:=aN8 a
 have h9 : aB a≠.arr 9:=aN9 a
 obtain ⟨t1,v1,ht1,hf11,hf21,he1⟩:=epCl (.arr 8) v S
 let S1:=update S (.arr 8) []
 obtain ⟨t2,v2,ht2,hf12,hf22,he2⟩:=exec_pRevTransfer h8 v1 S1
 let S2:=update (update S1 (aB a) []) (.arr 8) ((S1 (aB a)).reverse++S1 (.arr 8))
 let S3:=update S2 (aB a) (none :: S2 (aB a))
 have hp3 : PE (pu (aB a) (fun _=>none)) 1 (v2,S2) (v2,S3) :=
  Prog.Exec.push (aB a) (fun _=>none) v2 S2
 obtain ⟨t4,v4,ht4,hf14,hf24,he4⟩:=exec_pCopyOnto
  (rNA rVal a) (reg_ne_arr rVal 9) h9 v2 S3
 let S4:=update (update S3 (aB a) (S3 (.reg rVal)++S3 (aB a))) (.arr 9) []
 obtain ⟨t5,v5,ht5,hf15,hf25,he5⟩:=exec_pRevTransfer h8.symm v4 S4
 have hS1_a : S1 (aB a)=aE L:=by simp [S1,h8,ha]
 have hS2_a : S2 (aB a)=[]:=by simp [S2,h8]
 have hS2_8 : S2 (.arr 8)=(aE L).reverse:=by simp [S2,S1,hS1_a]
 have hS3_r : S3 (.reg rVal)=un0 val:=by
  simp only [S3,S2,S1,uNe (rNA rVal a),uNe (reg_ne_arr rVal 8),hr]
 have hS3_9 : S3 (.arr 9)=S (.arr 9):=by simp [S3,S2,S1,h9.symm]
 have hS4_8 : S4 (.arr 8)=(aE L).reverse:=by simp [S4,S3,h8.symm,hS2_8]
 have hS4_a : S4 (aB a)=un0 val++[none]:=by
  simp only [S4,uNe h9,uSf,hS3_r]
  simp [S3,hS2_a]
 have hfinal : update (update S4 (.arr 8) []) (aB a) ((S4 (.arr 8)).reverse++S4 (aB a)) =
  update (update (update S (aB a) (aE (L++[val]))) (.arr 8) []) (.arr 9) []:=by
  funext j
  by_cases hj9 : j=.arr 9
  · subst hj9; simp [h9.symm,S4]
  · by_cases hj8 : j=.arr 8
    · subst hj8; simp [h8.symm]
    · by_cases hja : j=aB a
      · subst hja; simp [hj9,hj8,hS4_8,hS4_a,arrEnc_append,aE]
      · simp [hj9,hj8,hja,S4,S3,S2,S1]
 rw [hfinal] at he5
 rw [hS1_a] at ht2
 rw [hS3_r,unL,hS3_9] at ht4
 rw [hS4_8,length_reverse] at ht5
 refine ⟨t1+(t2+(1+(t4+t5))),v5,by omega,
  by rw [hf15,hf14,hf12,hf11],by rw [hf25,hf24,hf22,hf21],?_⟩
 exact pS he1 (pS he2 (pS hp3 (pS he4 he5)))
def pSkipOneBlock (a : Fin 8) : MProg :=
 pk (aB a) (fun st o=>{ st with s1:=o }) ^ wh (fun st=>st.s1 == some (some true)) (
  po (aB a) (fun st _=>st) ^ pu (.arr 8) (fun _=>some true) ^ pk (aB a) (fun st o=>{ st with s1:=o })
 ) ^ po (aB a) (fun st _=>st) ^ pu (.arr 8) (fun _=>none)
lemma exec_pSkipOneBlock (a : Fin 8) (x : ℕ) (tail : List Sym)
 (v : RS) (S : Bank→ List Sym)
 (ha : S (aB a)=un0 x++[none]++tail) :
 ∃ (t : ℕ) (v' : RS),t≤ 4*x+5 ∧v'.f1=v.f1∧v'.f2=v.f2 ∧PE (pSkipOneBlock a) t (v,S)
  (v',update (update S (aB a) tail)
   (.arr 8) ((un0 x++[none]).reverse++S (.arr 8))):=by
 have h8 : aB a≠.arr 8:=aN8 a
 have hloop : ∀ (k : ℕ) (va : RS) (Sa : Bank→ List Sym),Sa (aB a)=un0 k++[none]++tail → va.s1=(un0 k++[none]++tail).head? → ∃ (t : ℕ) (vb : RS),t≤ 4*k+1 ∧vb.f1=va.f1∧vb.f2=va.f2 ∧PE (wh (fun st=>st.s1 == some (some true)) (
  po (aB a) (fun st _=>st) ^ pu (.arr 8) (fun _=>some true) ^ pk (aB a) (fun st o=>{ st with s1:=o })))
  t (va,Sa)
  (vb,update (update Sa (aB a) (none :: tail))
   (.arr 8) (un0 k++Sa (.arr 8))):=by
  intro k
  induction k with
  | zero =>
   intro va Sa hSa hs1
   refine ⟨1,va,by omega,rfl,rfl,?_⟩
   have hupd : update (update Sa (aB a) (none :: tail))
    (.arr 8) (un0 0++Sa (.arr 8))=Sa:=by
    funext j
    by_cases hj8 : j=.arr 8
    · subst hj8; simp [un0]
    · by_cases hja : j=aB a
      · subst hja; simp [hj8,hSa,un0]
      · simp [hj8,hja]
   rw [hupd]
   exact Prog.Exec.while_false (by simp [hs1,un0])
  | succ k ih =>
   intro va Sa hSa hs1
   let Sa1:=update Sa (aB a) (un0 k++[none]++tail)
   let Sa2:=update Sa1 (.arr 8) (some true :: Sa (.arr 8))
   let va1 : RS:={ va with s1:=(un0 k++[none]++tail).head? }
   have hSa_cons : Sa (aB a)=some true :: (un0 k++[none]++tail):=by
    simpa [un0,List.replicate_succ,List.cons_append] using hSa
   have p1 : PE (po (aB a) (fun st _=>st)) 1 (va,Sa) (va,Sa1):=by
    simpa [Sa1,hSa_cons] using Prog.Exec.pop (aB a) (fun st _=>st) va Sa
   have p2 : PE (pu (.arr 8) (fun _=>some true)) 1 (va,Sa1) (va,Sa2):=by
    have : Sa1 (.arr 8)=Sa (.arr 8):=by simp [Sa1,h8.symm]
    simpa [Sa2,this] using Prog.Exec.push (.arr 8) (fun _=>some true) va Sa1
   have p3 : PE (pk (aB a) (fun st o=>{ st with s1:=o })) 1 (va,Sa2) (va1,Sa2):=by
    have : Sa2 (aB a)=un0 k++[none]++tail:=by simp [Sa2,Sa1,h8]
    simpa [va1,this] using Prog.Exec.peek (aB a) (fun st o=>{ st with s1:=o }) va Sa2
   have hbody : PE _ 3 (va,Sa) (va1,Sa2):=pS p1 (pS p2 p3)
   obtain ⟨t',vb,ht',hf1',hf2',hrest⟩:=ih va1 Sa2 (by simp [Sa2,Sa1,h8]) rfl
   have hupd : update (update Sa2 (aB a) (none :: tail))
    (.arr 8) (un0 k++Sa2 (.arr 8)) =
    update (update Sa (aB a) (none :: tail))
     (.arr 8) (un0 (k+1)++Sa (.arr 8)):=by
    funext j
    by_cases hj8 : j=.arr 8
    · subst hj8; simp [Sa2,un0,List.replicate_succ',append_assoc]
    · by_cases hja : j=aB a
      · subst hja; simp [hj8]
      · simp [hj8,hja,Sa2,Sa1]
   rw [hupd] at hrest
   refine ⟨1+3+t',vb,by omega,hf1',hf2',?_⟩
   exact Prog.Exec.while_true (by simp [hs1,un0,List.replicate_succ]) hbody hrest
 obtain ⟨t1,v1,ht1,hf11,hf21,he1⟩:=hloop x { v with s1:=(un0 x++[none]++tail).head? } S ha rfl
 let S1:=update (update S (aB a) (none :: tail)) (.arr 8) (un0 x++S (.arr 8))
 let S2:=update S1 (aB a) tail
 let S3:=update S2 (.arr 8) (none :: S1 (.arr 8))
 have hp_init : PE (pk (aB a) (fun st o=>{ st with s1:=o })) 1
  (v,S) ({ v with s1:=(un0 x++[none]++tail).head? },S):=by
  simpa [ha] using Prog.Exec.peek (aB a) (fun st o=>{ st with s1:=o }) v S
 have hp_pop : PE (po (aB a) (fun st _=>st)) 1 (v1,S1) (v1,S2):=by
  have : S1 (aB a)=none :: tail:=by simp [S1,h8]
  simpa [S2,this] using Prog.Exec.pop (aB a) (fun st _=>st) v1 S1
 have hp_push : PE (pu (.arr 8) (fun _=>none)) 1 (v1,S2) (v1,S3):=by
  have : S2 (.arr 8)=S1 (.arr 8):=by simp [S2,h8.symm]
  simpa [S3,this] using Prog.Exec.push (.arr 8) (fun _=>none) v1 S2
 have hfinal : S3=update (update S (aB a) tail)
  (.arr 8) ((un0 x++[none]).reverse++S (.arr 8)):=by
  funext j
  by_cases hj8 : j=.arr 8
  · subst hj8; simp [S3,S1,List.reverse_append,unary_reverse]
  · by_cases hja : j=aB a
    · subst hja; simp [S3,S2,hj8]
    · simp [S3,S2,S1,hj8,hja]
 rw [hfinal] at hp_push
 refine ⟨1+(t1+(1+1)),v1,by omega,hf11,hf21,?_⟩
 exact pS hp_init (pS he1 (pS hp_pop hp_push))
def pSkipBlocks (a : Fin 8) (rIdx : Fin 14) : MProg :=
 pClear (.arr 8) ^ pClear (.arr 9) ^ pk (.reg rIdx) (fun st o=>{ st with s1:=o }) ^ wh (fun st=>st.s1.isSome) (
  po (.reg rIdx) (fun st _=>st) ^ pu (.arr 9) (fun _=>some true) ^ pSkipOneBlock a ^ pk (.reg rIdx) (fun st o=>{ st with s1:=o })
 ) ^ pRevTransfer (.arr 9) (.reg rIdx)
lemma exec_pSkipBlocks (a : Fin 8) (rIdx : Fin 14) (L₁ L₂ : List ℕ)
 (v : RS) (S : Bank→ List Sym)
 (ha : S (aB a)=aE (L₁++L₂))
 (hr : S (.reg rIdx)=un0 L₁.length) :
 ∃ (t : ℕ) (v' : RS),t≤ 9*(aE L₁).length+10*L₁.length+3*(S (.arr 8)).length+3*(S (.arr 9)).length+12 ∧v'.f1=v.f1∧v'.f2=v.f2 ∧PE (pSkipBlocks a rIdx) t (v,S)
  (v',update (update (update S
   (aB a) (aE L₂)) (.arr 8) (aE L₁).reverse) (.arr 9) []):=by
 have h8 : aB a≠.arr 8:=aN8 a
 have h9 : aB a≠.arr 9:=aN9 a
 obtain ⟨t1,v1,ht1,hf11,hf21,he1⟩:=epCl (.arr 8) v S
 let S1:=update S (.arr 8) []
 obtain ⟨t2,v2,ht2,hf12,hf22,he2⟩:=epCl (.arr 9) v1 S1
 let S2:=update S1 (.arr 9) []
 have hS2_a : S2 (aB a)=aE (L₁++L₂):=by simp [S2,S1,h9,h8,ha]
 have hS2_r : S2 (.reg rIdx)=un0 L₁.length:=by simp [S2,S1,hr]
 have hloop : ∀ (P : List ℕ) (va : RS) (Sa : Bank→ List Sym),Sa (aB a)=aE (P++L₂) → Sa (.reg rIdx)=un0 P.length → va.s1=(un0 P.length).head? → ∃ (t : ℕ) (vb : RS),t≤ 4*(aE P).length+6*P.length+1 ∧vb.f1=va.f1∧vb.f2=va.f2 ∧PE (wh (fun st=>st.s1.isSome) (
  po (.reg rIdx) (fun st _=>st) ^ pu (.arr 9) (fun _=>some true) ^ pSkipOneBlock a ^ pk (.reg rIdx) (fun st o=>{ st with s1:=o })))
  t (va,Sa)
  (vb,update (update (update (update Sa
   (.reg rIdx) []) (.arr 9) (un0 P.length++Sa (.arr 9)))
   (aB a) (aE L₂)) (.arr 8) ((aE P).reverse++Sa (.arr 8))):=by
  intro P
  induction P with
  | nil =>
   intro va Sa hSa hSr hs1
   refine ⟨1,va,by omega,rfl,rfl,?_⟩
   simp only [length_nil] at hSr hs1 ⊢
   have hupd : update (update (update (update Sa
    (.reg rIdx) []) (.arr 9) (un0 0++Sa (.arr 9)))
    (aB a) (aE L₂)) (.arr 8) ((aE []).reverse++Sa (.arr 8))=Sa:=by
    funext j
    by_cases hj8 : j=.arr 8
    · subst hj8; simp [aE]
    · by_cases hja : j=aB a
      · subst hja; simp [hj8,hSa]
      · by_cases hj9 : j=.arr 9
        · subst hj9; simp [hj8,hja,un0]
        · by_cases hjr : j=.reg rIdx
          · subst hjr; simp [hj8,hja,hj9,hSr,un0]
          · simp [hj8,hja,hj9,hjr]
   rw [hupd]
   exact Prog.Exec.while_false (by simp [hs1,un0])
  | cons x rest ih =>
   intro va Sa hSa hSr hs1
   let Sa1:=update Sa (.reg rIdx) (un0 rest.length)
   let Sa2:=update Sa1 (.arr 9) (some true :: Sa (.arr 9))
   have p1 : PE (po (.reg rIdx) (fun st _=>st)) 1 (va,Sa) (va,Sa1):=by
    simpa [Sa1,hSr,un0,List.replicate_succ] using Prog.Exec.pop (.reg rIdx) (fun st _=>st) va Sa
   have p2 : PE (pu (.arr 9) (fun _=>some true)) 1 (va,Sa1) (va,Sa2):=by
    have : Sa1 (.arr 9)=Sa (.arr 9):=by simp [Sa1]
    simpa [Sa2,this] using Prog.Exec.push (.arr 9) (fun _=>some true) va Sa1
   have hSa2_a : Sa2 (aB a)=un0 x++[none]++aE (rest++L₂):=by
    have : Sa2 (aB a)=Sa (aB a):=by
     simp [Sa2,Sa1,h9,aNR a rIdx]
    rw [this,hSa]; simp [aE,append_assoc]
   obtain ⟨ts,vs,hts,hf1s,hf2s,hes⟩:=exec_pSkipOneBlock a x (aE (rest++L₂)) va Sa2 hSa2_a
   let Sa3:=update (update Sa2 (aB a) (aE (rest++L₂)))
    (.arr 8) ((un0 x++[none]).reverse++Sa2 (.arr 8))
   let va2 : RS:={ vs with s1:=(un0 rest.length).head? }
   have hSa3_r : Sa3 (.reg rIdx)=un0 rest.length:=by
    simp [Sa3,Sa2,Sa1,rNA rIdx a]
   have p4 : PE (pk (.reg rIdx) (fun st o=>{ st with s1:=o })) 1 (vs,Sa3) (va2,Sa3):=by
    simpa [va2,hSa3_r] using Prog.Exec.peek (.reg rIdx) (fun st o=>{ st with s1:=o }) vs Sa3
   have hbody : PE _ (1+(1+(ts+1))) (va,Sa) (va2,Sa3) :=
    pS p1 (pS p2 (pS hes p4))
   obtain ⟨t',vb,ht',hf1',hf2',hrest⟩:=ih va2 Sa3 (by simp [Sa3,h8]) hSa3_r rfl
   have hSa2_8 : Sa2 (.arr 8)=Sa (.arr 8):=by simp [Sa2,Sa1]
   have hSa3_9 : Sa3 (.arr 9)=some true :: Sa (.arr 9):=by simp [Sa3,Sa2,h9.symm]
   have hupd : update (update (update (update Sa3
    (.reg rIdx) []) (.arr 9) (un0 rest.length++Sa3 (.arr 9)))
    (aB a) (aE L₂)) (.arr 8) ((aE rest).reverse++Sa3 (.arr 8)) =
    update (update (update (update Sa
     (.reg rIdx) []) (.arr 9) (un0 (x :: rest).length++Sa (.arr 9)))
     (aB a) (aE L₂)) (.arr 8) ((aE (x :: rest)).reverse++Sa (.arr 8)):=by
    funext j
    by_cases hj8 : j=.arr 8
    · subst hj8
      simp only [uSf,Sa3,hSa2_8,aE,List.reverse_append,append_assoc]
    · by_cases hja : j=aB a
      · subst hja; simp [hj8]
      · by_cases hj9 : j=.arr 9
        · subst hj9; simp [hj8,hja,hSa3_9,un0,List.replicate_succ',append_assoc]
        · by_cases hjr : j=.reg rIdx
          · subst hjr; simp [hj8,hja,hj9]
          · simp [hj8,hja,hj9,hjr,Sa3,Sa2,Sa1]
   rw [hupd] at hrest
   have hlen_cons : (aE (x :: rest)).length=x+1+(aE rest).length:=by
    simp [aE,unL]; omega
   refine ⟨1+(1+(1+(ts+1)))+t',vb,by simp only [List.length_cons]; omega,hf1'.trans hf1s,hf2'.trans hf2s,?_⟩
   exact Prog.Exec.while_true (by simp [hs1,un0,List.replicate_succ]) hbody hrest
 obtain ⟨t3,v3,ht3,hf13,hf23,he3⟩:=hloop L₁ { v2 with s1:=(un0 L₁.length).head? } S2 hS2_a hS2_r rfl
 let S3:=update (update (update (update S2
  (.reg rIdx) []) (.arr 9) (un0 L₁.length++S2 (.arr 9)))
  (aB a) (aE L₂)) (.arr 8) ((aE L₁).reverse++S2 (.arr 8))
 obtain ⟨t4,v4,ht4,hf14,hf24,he4⟩:=exec_pRevTransfer (arr_ne_reg 9 rIdx) v3 S3
 have hS3_9 : S3 (.arr 9)=un0 L₁.length:=by simp [S3,S2,h9.symm]
 have hS3_r : S3 (.reg rIdx)=[]:=by simp [S3,rNA rIdx a]
 have hS2_8 : S2 (.arr 8)=[]:=by simp [S2,S1]
 have hfinal : update (update S3 (.arr 9) []) (.reg rIdx) ((S3 (.arr 9)).reverse++S3 (.reg rIdx)) =
  update (update (update S
   (aB a) (aE L₂)) (.arr 8) (aE L₁).reverse) (.arr 9) []:=by
  funext j
  by_cases hj9 : j=.arr 9
  · subst hj9; simp
  · by_cases hj8 : j=.arr 8
    · subst hj8; simp [hj9,S3,hS2_8]
    · by_cases hja : j=aB a
      · subst hja; simp [hj9,hj8,S3,aNR a rIdx]
      · by_cases hjr : j=.reg rIdx
        · subst hjr; simp [hj9,hj8,hja,hS3_9,hS3_r,unary_reverse,hr]
        · simp [hj9,hj8,hja,hjr,S3,S2,S1]
 rw [hfinal] at he4
 have hS1_9 : S1 (.arr 9)=S (.arr 9):=by simp [S1]
 rw [hS1_9] at ht2
 rw [hS3_9,unL] at ht4
 refine ⟨t1+(t2+(1+(t3+t4))),v4,by omega,
  by rw [hf14,hf13,hf12,hf11],by rw [hf24,hf23,hf22,hf21],?_⟩
 exact pS he1 (pS he2
  (pS (by simpa [hS2_r] using Prog.Exec.peek (.reg rIdx) (fun st o=>{ st with s1:=o }) v2 S2)
   (pS he3 he4)))
def pGetArr (a : Fin 8) (rIdx rDst : Fin 14) : MProg :=
 pClear (.reg rDst) ^ pSkipBlocks a rIdx ^ pk (aB a) (fun st o=>{ st with s1:=o }) ^ wh (fun st=>st.s1 == some (some true)) (
  po (aB a) (fun st _=>st) ^ pu (.arr 8) (fun _=>some true) ^ pu (.reg rDst) (fun _=>some true) ^ pk (aB a) (fun st o=>{ st with s1:=o })
 ) ^ pRevTransfer (.arr 8) (aB a)
lemma epGA (a : Fin 8) {rIdx rDst : Fin 14} (hne : rIdx≠rDst)
 (L : List ℕ) (idx : ℕ) (hidx : idx < L.length)
 (v : RS) (S : Bank→ List Sym)
 (ha : S (aB a)=aE L) (hr : S (.reg rIdx)=un0 idx) :
 ∃ (t : ℕ) (v' : RS),t≤ 18*(aE L).length+10*L.length+3*(S (.reg rDst)).length +3*(S (.arr 8)).length+3*(S (.arr 9)).length+25 ∧v'.f1=v.f1∧v'.f2=v.f2 ∧PE (pGetArr a rIdx rDst) t (v,S)
  (v',update (update (update S
   (.reg rDst) (un0 L[idx])) (.arr 8) []) (.arr 9) []):=by
 have h8 : aB a≠.arr 8:=aN8 a
 have h9 : aB a≠.arr 9:=aN9 a
 let L₁:=L.take idx
 let val:=L[idx]
 let L₂:=L.drop (idx+1)
 have hL_split : L=L₁++(val :: L₂):=by
  have h1:=(List.take_append_drop idx L).symm
  have h2 : L.drop idx=val :: L₂:=List.drop_eq_getElem_cons hidx
  rw [h1,h2]
 have hL₁_len : L₁.length=idx:=List.length_take_of_le (le_of_lt hidx)
 obtain ⟨t1,v1,ht1,hf11,hf21,he1⟩:=epCl (.reg rDst) v S
 let S1:=update S (.reg rDst) []
 have hS1_a : S1 (aB a)=aE (L₁++(val :: L₂)):=by
  rw [← hL_split]; simp [S1,aNR a rDst,ha]
 have hS1_r : S1 (.reg rIdx)=un0 L₁.length:=by
  rw [hL₁_len]; simp [S1,hne,hr]
 obtain ⟨t2,v2,ht2,hf12,hf22,he2⟩:=exec_pSkipBlocks a rIdx L₁ (val :: L₂) v1 S1 hS1_a hS1_r
 let S2:=update (update (update S1
  (aB a) (aE (val :: L₂))) (.arr 8) (aE L₁).reverse) (.arr 9) []
 have hS2_a : S2 (aB a)=un0 val++[none]++aE L₂:=by
  simp [S2,h9,h8,aE,append_assoc]
 have hS2_d : S2 (.reg rDst)=[]:=by
  simp [S2,S1,rNA rDst a]
 have hloop : ∀ (k m0 : ℕ) (va : RS) (Sa : Bank→ List Sym),Sa (aB a)=un0 k++[none]++aE L₂ → Sa (.reg rDst)=un0 m0 → va.s1=(un0 k++[none]++aE L₂).head? → ∃ (t : ℕ) (vb : RS),t≤ 5*k+1 ∧vb.f1=va.f1∧vb.f2=va.f2 ∧PE (wh (fun st=>st.s1 == some (some true)) (
  po (aB a) (fun st _=>st) ^ pu (.arr 8) (fun _=>some true) ^ pu (.reg rDst) (fun _=>some true) ^ pk (aB a) (fun st o=>{ st with s1:=o })))
  t (va,Sa)
  (vb,update (update (update Sa
   (aB a) (none :: aE L₂)) (.arr 8) (un0 k++Sa (.arr 8)))
   (.reg rDst) (un0 (k+m0))):=by
  intro k
  induction k with
  | zero =>
   intro m0 va Sa hSa hSd hs1
   refine ⟨1,va,by omega,rfl,rfl,?_⟩
   have hupd : update (update (update Sa
    (aB a) (none :: aE L₂)) (.arr 8) (un0 0++Sa (.arr 8)))
    (.reg rDst) (un0 (0+m0))=Sa:=by
    funext j
    by_cases hjd : j=.reg rDst
    · subst hjd; simp [hSd]
    · by_cases hj8 : j=.arr 8
      · subst hj8; simp [hjd,un0]
      · by_cases hja : j=aB a
        · subst hja; simp [hjd,hj8,hSa,un0]
        · simp [hjd,hj8,hja]
   rw [hupd]
   exact Prog.Exec.while_false (by simp [hs1,un0])
  | succ k ih =>
   intro m0 va Sa hSa hSd hs1
   let Sa1:=update Sa (aB a) (un0 k++[none]++aE L₂)
   let Sa2:=update Sa1 (.arr 8) (some true :: Sa (.arr 8))
   let Sa3:=update Sa2 (.reg rDst) (un0 (m0+1))
   let va1 : RS:={ va with s1:=(un0 k++[none]++aE L₂).head? }
   have hSa_cons : Sa (aB a)=some true :: (un0 k++[none]++aE L₂):=by
    simpa [un0,List.replicate_succ,List.cons_append] using hSa
   have p1 : PE (po (aB a) (fun st _=>st)) 1 (va,Sa) (va,Sa1):=by
    simpa [Sa1,hSa_cons] using Prog.Exec.pop (aB a) (fun st _=>st) va Sa
   have p2 : PE (pu (.arr 8) (fun _=>some true)) 1 (va,Sa1) (va,Sa2):=by
    have : Sa1 (.arr 8)=Sa (.arr 8):=by simp [Sa1,h8.symm]
    simpa [Sa2,this] using Prog.Exec.push (.arr 8) (fun _=>some true) va Sa1
   have p3 : PE (pu (.reg rDst) (fun _=>some true)) 1 (va,Sa2) (va,Sa3):=by
    have : Sa2 (.reg rDst)=un0 m0:=by simp [Sa2,Sa1,hSd,rNA rDst a]
    simpa [Sa3,this,un0,List.replicate_succ] using Prog.Exec.push (.reg rDst) (fun _=>some true) va Sa2
   have p4 : PE (pk (aB a) (fun st o=>{ st with s1:=o })) 1 (va,Sa3) (va1,Sa3):=by
    have : Sa3 (aB a)=un0 k++[none]++aE L₂:=by
     simp [Sa3,Sa2,Sa1,h8,aNR a rDst]
    simpa [va1,this] using Prog.Exec.peek (aB a) (fun st o=>{ st with s1:=o }) va Sa3
   have hbody : PE _ 4 (va,Sa) (va1,Sa3) :=
    pS p1 (pS p2 (pS p3 p4))
   obtain ⟨t',vb,ht',hf1',hf2',hrest⟩:=ih (m0+1) va1 Sa3
    (by simp [Sa3,Sa2,Sa1,h8,aNR a rDst]) (by simp [Sa3]) rfl
   have hupd : update (update (update Sa3
    (aB a) (none :: aE L₂)) (.arr 8) (un0 k++Sa3 (.arr 8)))
    (.reg rDst) (un0 (k+(m0+1))) =
    update (update (update Sa
     (aB a) (none :: aE L₂)) (.arr 8) (un0 (k+1)++Sa (.arr 8)))
     (.reg rDst) (un0 (k+1+m0)):=by
    have hnum : k+(m0+1)=k+1+m0:=by omega
    rw [hnum]
    funext j
    by_cases hjd : j=.reg rDst
    · subst hjd; simp
    · by_cases hj8 : j=.arr 8
      · subst hj8; simp [hjd,Sa3,Sa2,un0,List.replicate_succ',append_assoc]
      · by_cases hja : j=aB a
        · subst hja; simp [hjd,hj8]
        · simp [hjd,hj8,hja,Sa3,Sa2,Sa1]
   rw [hupd] at hrest
   refine ⟨1+4+t',vb,by omega,hf1',hf2',?_⟩
   exact Prog.Exec.while_true (by simp [hs1,un0,List.replicate_succ]) hbody hrest
 obtain ⟨t3,v3,ht3,hf13,hf23,he3⟩:=hloop val 0 { v2 with s1:=(un0 val++[none]++aE L₂).head? }
  S2 hS2_a hS2_d rfl
 let S3:=update (update (update S2
  (aB a) (none :: aE L₂)) (.arr 8) (un0 val++S2 (.arr 8)))
  (.reg rDst) (un0 (val+0))
 obtain ⟨t4,v4,ht4,hf14,hf24,he4⟩:=exec_pRevTransfer h8.symm v3 S3
 have hS3_8 : S3 (.arr 8)=un0 val++(aE L₁).reverse:=by simp [S3,S2]
 have hS3_a : S3 (aB a)=none :: aE L₂:=by
  simp [S3,h8,aNR a rDst]
 have hfinal : update (update S3 (.arr 8) []) (aB a) ((S3 (.arr 8)).reverse++S3 (aB a)) =
  update (update (update S (.reg rDst) (un0 val)) (.arr 8) []) (.arr 9) []:=by
  funext j
  by_cases hj9 : j=.arr 9
  · subst hj9; simp [h9.symm,S3,S2]
  · by_cases hj8 : j=.arr 8
    · subst hj8; simp [h8.symm]
    · by_cases hja : j=aB a
      · subst hja
        rw [uSf,hS3_8,hS3_a,List.reverse_append,List.reverse_reverse,unary_reverse,uNe h9,uNe h8,uNe (aNR a rDst),ha,hL_split,arrEnc_append]
        simp [aE,append_assoc]
      · by_cases hjd : j=.reg rDst
        · subst hjd; simp [hj9,hj8,hja,S3]
        · simp [hj9,hj8,hja,hjd,S3,S2,S1]
 rw [hfinal] at he4
 have hS1_8 : S1 (.arr 8)=S (.arr 8):=by simp [S1]
 have hS1_9 : S1 (.arr 9)=S (.arr 9):=by simp [S1]
 have hlen_split : (aE L).length=(aE L₁).length+val+1+(aE L₂).length:=by
  rw [hL_split,arrEnc_append]; simp [aE,unL]; omega
 rw [hS1_8,hS1_9,hL₁_len] at ht2
 rw [hS3_8,length_append,unL,length_reverse] at ht4
 refine ⟨t1+(t2+(1+(t3+t4))),v4,by omega,
  by rw [hf14,hf13,hf12,hf11],by rw [hf24,hf23,hf22,hf21],?_⟩
 exact pS he1 (pS he2
  (pS (by simpa [hS2_a] using Prog.Exec.peek (aB a) (fun st o=>{ st with s1:=o }) v2 S2)
   (pS he3 he4)))
def pSetArr (a : Fin 8) (rIdx rVal : Fin 14) : MProg :=
 pSkipBlocks a rIdx ^ pk (aB a) (fun st o=>{ st with s1:=o }) ^ wh (fun st=>st.s1 == some (some true)) (
  po (aB a) (fun st _=>st) ^ pk (aB a) (fun st o=>{ st with s1:=o })
 ) ^ pCopyOnto (.reg rVal) (aB a) (.arr 9) ^ pRevTransfer (.arr 8) (aB a)
lemma epSA (a : Fin 8) {rIdx rVal : Fin 14} (_hne : rIdx≠rVal)
 (L : List ℕ) (idx val : ℕ) (hidx : idx < L.length)
 (v : RS) (S : Bank→ List Sym)
 (ha : S (aB a)=aE L) (hr : S (.reg rIdx)=un0 idx) (hv : S (.reg rVal)=un0 val) :
 ∃ (t : ℕ) (v' : RS),t≤ 16*(aE L).length+10*L.length+9*val +3*(S (.arr 8)).length+3*(S (.arr 9)).length+28 ∧v'.f1=v.f1∧v'.f2=v.f2 ∧PE (pSetArr a rIdx rVal) t (v,S)
  (v',update (update (update S
   (aB a) (aE (L.set idx val))) (.arr 8) []) (.arr 9) []):=by
 have h8 : aB a≠.arr 8:=aN8 a
 have h9 : aB a≠.arr 9:=aN9 a
 let L₁:=L.take idx
 let oldVal:=L[idx]
 let L₂:=L.drop (idx+1)
 have hL_split : L=L₁++(oldVal :: L₂):=by
  have h1:=(List.take_append_drop idx L).symm
  have h2 : L.drop idx=oldVal :: L₂:=List.drop_eq_getElem_cons hidx
  rw [h1,h2]
 have hL_set : L.set idx val=L₁++(val :: L₂):=by
  have hL₁_len0 : L₁.length=idx:=List.length_take_of_le (le_of_lt hidx)
  apply List.ext_getElem
  · simp [L₁,L₂,hL₁_len0]; omega
  · intro i h1 h2
    simp only [List.length_set] at h1
    by_cases hi : i < idx
    · rw [List.getElem_set_ne (by omega),List.getElem_append_left (by omega)]
      simp [L₁]
    · by_cases heq : i=idx
      · subst heq
        rw [List.getElem_set_self,List.getElem_append_right (by omega)]
        simp [hL₁_len0]
      · rw [List.getElem_set_ne (by omega),List.getElem_append_right (by omega)]
        have hget : (val :: L₂)[i - L₁.length]'(by simp [L₂,hL₁_len0]; omega) =
         L₂[i - idx - 1]'(by simp [L₂]; omega):=by
         have hpos : i - L₁.length=(i - idx - 1)+1:=by omega
         simp only [hpos,List.getElem_cons_succ]
        rw [hget]
        simp only [L₂,List.getElem_drop]
        congr 1; omega
 have hL₁_len : L₁.length=idx:=List.length_take_of_le (le_of_lt hidx)
 obtain ⟨t1,v1,ht1,hf11,hf21,he1⟩:=exec_pSkipBlocks a rIdx L₁ (oldVal :: L₂) v S
  (by rw [← hL_split]; exact ha) (by rw [hL₁_len]; exact hr)
 let S1:=update (update (update S
  (aB a) (aE (oldVal :: L₂))) (.arr 8) (aE L₁).reverse) (.arr 9) []
 have hS1_a : S1 (aB a)=un0 oldVal++[none]++aE L₂:=by
  simp [S1,h9,h8,aE,append_assoc]
 have hdrop : ∀ (k : ℕ) (va : RS) (Sa : Bank→ List Sym),Sa (aB a)=un0 k++[none]++aE L₂ → va.s1=(un0 k++[none]++aE L₂).head? → ∃ (t : ℕ) (vb : RS),t≤ 3*k+1 ∧vb.f1=va.f1∧vb.f2=va.f2 ∧PE (wh (fun st=>st.s1 == some (some true)) (
  po (aB a) (fun st _=>st) ^ pk (aB a) (fun st o=>{ st with s1:=o })))
  t (va,Sa) (vb,update Sa (aB a) (none :: aE L₂)):=by
  intro k
  induction k with
  | zero =>
   intro va Sa hSa hs1
   refine ⟨1,va,by omega,rfl,rfl,?_⟩
   have hupd : update Sa (aB a) (none :: aE L₂)=Sa:=by
    funext j; by_cases hja : j=aB a
    · subst hja; simp [hSa,un0]
    · simp [hja]
   rw [hupd]
   exact Prog.Exec.while_false (by simp [hs1,un0])
  | succ k ih =>
   intro va Sa hSa hs1
   let Sa1:=update Sa (aB a) (un0 k++[none]++aE L₂)
   let va1 : RS:={ va with s1:=(un0 k++[none]++aE L₂).head? }
   have hSa_cons : Sa (aB a)=some true :: (un0 k++[none]++aE L₂):=by
    simpa [un0,List.replicate_succ,List.cons_append] using hSa
   have p1 : PE (po (aB a) (fun st _=>st)) 1 (va,Sa) (va,Sa1):=by
    simpa [Sa1,hSa_cons] using Prog.Exec.pop (aB a) (fun st _=>st) va Sa
   have p2 : PE (pk (aB a) (fun st o=>{ st with s1:=o })) 1 (va,Sa1) (va1,Sa1):=by
    simpa [va1,Sa1] using Prog.Exec.peek (aB a) (fun st o=>{ st with s1:=o }) va Sa1
   obtain ⟨t',vb,ht',hf1',hf2',hrest⟩:=ih va1 Sa1 (by simp [Sa1]) rfl
   have hupd : update Sa1 (aB a) (none :: aE L₂) =
    update Sa (aB a) (none :: aE L₂):=by
    funext j; by_cases hja : j=aB a <;> simp [Sa1,hja]
   rw [hupd] at hrest
   refine ⟨1+2+t',vb,by omega,hf1',hf2',?_⟩
   exact Prog.Exec.while_true (by simp [hs1,un0,List.replicate_succ]) (pS p1 p2) hrest
 obtain ⟨t2,v2,ht2,hf12,hf22,he2⟩:=hdrop oldVal { v1 with s1:=(un0 oldVal++[none]++aE L₂).head? } S1 hS1_a rfl
 let S2:=update S1 (aB a) (none :: aE L₂)
 obtain ⟨t3,v3,ht3,hf13,hf23,he3⟩:=exec_pCopyOnto
  (rNA rVal a) (reg_ne_arr rVal 9) h9 v2 S2
 let S3:=update (update S2 (aB a) (S2 (.reg rVal)++S2 (aB a))) (.arr 9) []
 obtain ⟨t4,v4,ht4,hf14,hf24,he4⟩:=exec_pRevTransfer h8.symm v3 S3
 have hS2_v : S2 (.reg rVal)=un0 val:=by
  simp only [S2,S1,uNe (rNA rVal a),uNe (reg_ne_arr rVal 9),uNe (reg_ne_arr rVal 8),hv]
 have hS2_9 : S2 (.arr 9)=[]:=by simp [S2,S1,h9.symm]
 have hS3_8 : S3 (.arr 8)=(aE L₁).reverse:=by simp [S3,S2,S1,h8.symm]
 have hS3_a : S3 (aB a)=un0 val++[none]++aE L₂:=by
  simp [S3,S2,h9,hS2_v,append_assoc]
 have hfinal : update (update S3 (.arr 8) []) (aB a) ((S3 (.arr 8)).reverse++S3 (aB a)) =
  update (update (update S (aB a) (aE (L.set idx val))) (.arr 8) []) (.arr 9) []:=by
  funext j
  by_cases hj9 : j=.arr 9
  · subst hj9; simp [h9.symm,S3]
  · by_cases hj8 : j=.arr 8
    · subst hj8; simp [h8.symm]
    · by_cases hja : j=aB a
      · subst hja
        rw [uSf,hS3_8,hS3_a,List.reverse_reverse,uNe h9,uNe h8,uSf,hL_set,arrEnc_append]
        simp [aE,append_assoc]
      · simp [hj9,hj8,hja,S3,S2,S1]
 rw [hfinal] at he4
 have hlen_split : (aE L).length=(aE L₁).length+oldVal+1+(aE L₂).length:=by
  rw [hL_split,arrEnc_append]; simp [aE,unL]; omega
 rw [hL₁_len] at ht1
 rw [hS2_v,unL,hS2_9] at ht3
 rw [hS3_8,length_reverse] at ht4
 simp only [length_nil] at ht3
 refine ⟨t1+(1+(t2+(t3+t4))),v4,by omega,
  by rw [hf14,hf13,hf12,hf11],by rw [hf24,hf23,hf22,hf21],?_⟩
 exact pS he1 (pS
  (by simpa [hS1_a] using Prog.Exec.peek (aB a) (fun st o=>{ st with s1:=o }) v1 S1)
  (pS he2 (pS he3 he4)))
def rBk (k : ℕ) : List Sym :=
 (encodeNat k).map some++[none]
def hornerBits (acc : ℕ) : List Bool→ ℕ
 | []=>acc
 | b :: rest=>hornerBits (2*acc+if b then 1 else 0) rest
lemma hornerBits_append (acc : ℕ) (L₁ L₂ : List Bool) :
 hornerBits acc (L₁++L₂)=hornerBits (hornerBits acc L₁) L₂:=by
 induction L₁ generalizing acc with
 | nil=>rfl
 | cons b rest ih=>exact ih _
lemma hornerBits_ge (acc : ℕ) (L : List Bool) : acc≤ hornerBits acc L:=by
 induction L generalizing acc with
 | nil=>exact le_rfl
 | cons b rest ih=>exact (by omega : acc≤ 2*acc+if b then 1 else 0).trans (ih _)
lemma hornerBits_encodePosNum (p : PosNum) :
 hornerBits 0 (Computability.encodePosNum p).reverse=(p : ℕ):=by
 induction p with
 | one=>rfl
 | bit0 p ih =>
  rw [Computability.encodePosNum.eq_2,List.reverse_cons,hornerBits_append,ih]
  simp only [hornerBits,PosNum.cast_bit0,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
  omega
 | bit1 p ih =>
  rw [Computability.encodePosNum.eq_3,List.reverse_cons,hornerBits_append,ih]
  simp only [hornerBits,PosNum.cast_bit1,↓reduceIte]
  omega
lemma hornerBits_encodeNat (n : ℕ) :
 hornerBits 0 (encodeNat n).reverse=n:=by
 change hornerBits 0 (Computability.encodeNum (n : Num)).reverse=n
 cases h : (n : Num) with
 | zero =>
  have hn0 : n=0:=by
   have:=congrArg (fun x : Num=>(x : ℕ)) h
   simpa using this
  subst hn0; rfl
 | pos p =>
  have hpn : (p : ℕ)=n:=by
   have:=congrArg (fun x : Num=>(x : ℕ)) h
   simpa using this.symm
  rw [← hpn]
  exact hornerBits_encodePosNum p
lemma encodeNat_injective : Function.Injective encodeNat:=by
 intro a b h
 rw [← hornerBits_encodeNat a,← hornerBits_encodeNat b,h]
def pCopyRawBlock (src dst : Bank) : MProg :=
 pk src (fun st o=>{ st with s1:=o }) ^ wh (fun st=>st.s1 == some (some false) || st.s1 == some (some true)) (
  po src (fun st o=>{ st with s1:=o }) ^ pu dst (fun st=>st.s1.getD none) ^ pk src (fun st o=>{ st with s1:=o })
 ) ^ po src (fun st _=>st) ^ pu dst (fun _=>none)
lemma epCpR {src dst : Bank} (hne : src≠dst) (bs : List Bool) (tail : List Sym)
 (v : RS) (S : Bank→ List Sym)
 (hs : S src=bs.map some++[none]++tail) :
 ∃ (t : ℕ) (v' : RS),t≤ 4*bs.length+5 ∧v'.f1=v.f1∧v'.f2=v.f2 ∧PE (pCopyRawBlock src dst) t (v,S)
  (v',update (update S src tail)
   dst ((bs.map some++[none]).reverse++S dst)):=by
 have hloop : ∀ (L : List Bool) (va : RS) (Sa : Bank→ List Sym),Sa src=L.map some++[none]++tail → va.s1=(L.map some++[none]++tail).head? → ∃ (t : ℕ) (vb : RS),t≤ 4*L.length+1 ∧vb.f1=va.f1∧vb.f2=va.f2 ∧PE (wh (fun st=>st.s1 == some (some false) || st.s1 == some (some true)) (
  po src (fun st o=>{ st with s1:=o }) ^ pu dst (fun st=>st.s1.getD none) ^ pk src (fun st o=>{ st with s1:=o })))
  t (va,Sa)
  (vb,update (update Sa src (none :: tail))
   dst ((L.map some).reverse++Sa dst)):=by
  intro L
  induction L with
  | nil =>
   intro va Sa hSa hs1
   refine ⟨1,va,by omega,rfl,rfl,?_⟩
   have hupd : update (update Sa src (none :: tail))
    dst ((List.map some ([] : List Bool)).reverse++Sa dst)=Sa:=by
    funext j
    by_cases hjd : j=dst
    · subst hjd; simp
    · by_cases hjs : j=src
      · subst hjs; simp [hjd,hSa]
      · simp [hjd,hjs]
   rw [hupd]
   exact Prog.Exec.while_false (by simp [hs1])
  | cons b rest ih =>
   intro va Sa hSa hs1
   let Sa1:=update Sa src (rest.map some++[none]++tail)
   let va1 : RS:={ va with s1:=some (some b) }
   let Sa2:=update Sa1 dst (some b :: Sa dst)
   let va2 : RS:={ va1 with s1:=(rest.map some++[none]++tail).head? }
   have hSa_cons : Sa src=some b :: (rest.map some++[none]++tail):=by
    simpa [List.cons_append] using hSa
   have p1 : PE (po src (fun st o=>{ st with s1:=o })) 1 (va,Sa) (va1,Sa1):=by
    simpa [va1,Sa1,hSa_cons] using Prog.Exec.pop src (fun st o=>{ st with s1:=o }) va Sa
   have p2 : PE (pu dst (fun st=>st.s1.getD none)) 1 (va1,Sa1) (va1,Sa2):=by
    have : Sa1 dst=Sa dst:=by simp [Sa1,hne.symm]
    simpa [Sa2,va1,this] using Prog.Exec.push dst (fun st=>st.s1.getD none) va1 Sa1
   have p3 : PE (pk src (fun st o=>{ st with s1:=o })) 1 (va1,Sa2) (va2,Sa2):=by
    have : Sa2 src=rest.map some++[none]++tail:=by simp [Sa2,Sa1,hne]
    simpa [va2,this] using Prog.Exec.peek src (fun st o=>{ st with s1:=o }) va1 Sa2
   have hbody : PE _ 3 (va,Sa) (va2,Sa2):=pS p1 (pS p2 p3)
   obtain ⟨t',vb,ht',hf1',hf2',hrest⟩:=ih va2 Sa2 (by simp [Sa2,Sa1,hne]) rfl
   have hupd : update (update Sa2 src (none :: tail))
    dst ((rest.map some).reverse++Sa2 dst) =
    update (update Sa src (none :: tail))
     dst (((b :: rest).map some).reverse++Sa dst):=by
    funext j
    by_cases hjd : j=dst
    · subst hjd; simp [Sa2,List.reverse_cons,append_assoc]
    · by_cases hjs : j=src
      · subst hjs; simp [hjd]
      · simp [hjd,hjs,Sa2,Sa1]
   rw [hupd] at hrest
   have hcond : (va.s1 == some (some false) || va.s1 == some (some true))=true:=by
    cases b <;> simp [hs1]
   refine ⟨1+3+t',vb,by simp; omega,hf1',hf2',?_⟩
   exact Prog.Exec.while_true hcond hbody hrest
 obtain ⟨t1,v1,ht1,hf11,hf21,he1⟩:=hloop bs { v with s1:=(bs.map some++[none]++tail).head? } S hs rfl
 let S1:=update (update S src (none :: tail)) dst ((bs.map some).reverse++S dst)
 let S2:=update S1 src tail
 let S3:=update S2 dst (none :: S1 dst)
 have hp_init : PE (pk src (fun st o=>{ st with s1:=o })) 1
  (v,S) ({ v with s1:=(bs.map some++[none]++tail).head? },S):=by
  simpa [hs] using Prog.Exec.peek src (fun st o=>{ st with s1:=o }) v S
 have hp_pop : PE (po src (fun st _=>st)) 1 (v1,S1) (v1,S2):=by
  have : S1 src=none :: tail:=by simp [S1,hne]
  simpa [S2,this] using Prog.Exec.pop src (fun st _=>st) v1 S1
 have hp_push : PE (pu dst (fun _=>none)) 1 (v1,S2) (v1,S3):=by
  have : S2 dst=S1 dst:=by simp [S2,hne.symm]
  simpa [S3,this] using Prog.Exec.push dst (fun _=>none) v1 S2
 have hfinal : S3=update (update S src tail)
  dst ((bs.map some++[none]).reverse++S dst):=by
  funext j
  by_cases hjd : j=dst
  · subst hjd; simp [S3,S1,List.reverse_append]
  · by_cases hjs : j=src
    · subst hjs; simp [S3,S2,hjd]
    · simp [S3,S2,S1,hjd,hjs]
 rw [hfinal] at hp_push
 refine ⟨1+(t1+(1+1)),v1,by omega,hf11,hf21,?_⟩
 exact pS hp_init (pS he1 (pS hp_pop hp_push))
def pReadRawBlock (src dst : Bank) : MProg :=
 pClear dst ^ pk src (fun st o=>{ st with s1:=o }) ^ wh (fun st=>st.s1 == some (some false) || st.s1 == some (some true)) (
  po src (fun st o=>{ st with s1:=o }) ^ pu dst (fun st=>st.s1.getD none) ^ pk src (fun st o=>{ st with s1:=o })
 ) ^ po src (fun st _=>st)
lemma epRR {src dst : Bank} (hne : src≠dst) (bs : List Bool) (tail : List Sym)
 (v : RS) (S : Bank→ List Sym)
 (hs : S src=bs.map some++[none]++tail) :
 ∃ (t : ℕ) (v' : RS),t≤ 3*(S dst).length+4*bs.length+7 ∧v'.f1=v.f1∧v'.f2=v.f2 ∧PE (pReadRawBlock src dst) t (v,S)
  (v',update (update S src tail) dst (bs.map some).reverse):=by
 obtain ⟨t0,v0,ht0,hf10,hf20,he0⟩:=epCl dst v S
 let S0:=update S dst []
 have hS0_src : S0 src=bs.map some++[none]++tail:=by simp [S0,hne,hs]
 have hloop : ∀ (L : List Bool) (va : RS) (Sa : Bank→ List Sym),Sa src=L.map some++[none]++tail → va.s1=(L.map some++[none]++tail).head? → ∃ (t : ℕ) (vb : RS),t≤ 4*L.length+1 ∧vb.f1=va.f1∧vb.f2=va.f2 ∧PE (wh (fun st=>st.s1 == some (some false) || st.s1 == some (some true)) (
  po src (fun st o=>{ st with s1:=o }) ^ pu dst (fun st=>st.s1.getD none) ^ pk src (fun st o=>{ st with s1:=o })))
  t (va,Sa)
  (vb,update (update Sa src (none :: tail))
   dst ((L.map some).reverse++Sa dst)):=by
  intro L
  induction L with
  | nil =>
   intro va Sa hSa hs1
   refine ⟨1,va,by omega,rfl,rfl,?_⟩
   have hupd : update (update Sa src (none :: tail))
    dst ((List.map some ([] : List Bool)).reverse++Sa dst)=Sa:=by
    funext j
    by_cases hjd : j=dst
    · subst hjd; simp
    · by_cases hjs : j=src
      · subst hjs; simp [hjd,hSa]
      · simp [hjd,hjs]
   rw [hupd]
   exact Prog.Exec.while_false (by simp [hs1])
  | cons b rest ih =>
   intro va Sa hSa hs1
   let Sa1:=update Sa src (rest.map some++[none]++tail)
   let va1 : RS:={ va with s1:=some (some b) }
   let Sa2:=update Sa1 dst (some b :: Sa dst)
   let va2 : RS:={ va1 with s1:=(rest.map some++[none]++tail).head? }
   have hSa_cons : Sa src=some b :: (rest.map some++[none]++tail):=by
    simpa [List.cons_append] using hSa
   have p1 : PE (po src (fun st o=>{ st with s1:=o })) 1 (va,Sa) (va1,Sa1):=by
    simpa [va1,Sa1,hSa_cons] using Prog.Exec.pop src (fun st o=>{ st with s1:=o }) va Sa
   have p2 : PE (pu dst (fun st=>st.s1.getD none)) 1 (va1,Sa1) (va1,Sa2):=by
    have : Sa1 dst=Sa dst:=by simp [Sa1,hne.symm]
    simpa [Sa2,va1,this] using Prog.Exec.push dst (fun st=>st.s1.getD none) va1 Sa1
   have p3 : PE (pk src (fun st o=>{ st with s1:=o })) 1 (va1,Sa2) (va2,Sa2):=by
    have : Sa2 src=rest.map some++[none]++tail:=by simp [Sa2,Sa1,hne]
    simpa [va2,this] using Prog.Exec.peek src (fun st o=>{ st with s1:=o }) va1 Sa2
   have hbody : PE _ 3 (va,Sa) (va2,Sa2):=pS p1 (pS p2 p3)
   obtain ⟨t',vb,ht',hf1',hf2',hrest⟩:=ih va2 Sa2 (by simp [Sa2,Sa1,hne]) rfl
   have hupd : update (update Sa2 src (none :: tail))
    dst ((rest.map some).reverse++Sa2 dst) =
    update (update Sa src (none :: tail))
     dst (((b :: rest).map some).reverse++Sa dst):=by
    funext j
    by_cases hjd : j=dst
    · subst hjd; simp [Sa2,List.reverse_cons,append_assoc]
    · by_cases hjs : j=src
      · subst hjs; simp [hjd]
      · simp [hjd,hjs,Sa2,Sa1]
   rw [hupd] at hrest
   have hcond : (va.s1 == some (some false) || va.s1 == some (some true))=true:=by
    cases b <;> simp [hs1]
   refine ⟨1+3+t',vb,by simp; omega,hf1',hf2',?_⟩
   exact Prog.Exec.while_true hcond hbody hrest
 obtain ⟨t1,v1,ht1,hf11,hf21,he1⟩:=hloop bs { v0 with s1:=(bs.map some++[none]++tail).head? } S0 hS0_src rfl
 let S1:=update (update S0 src (none :: tail)) dst ((bs.map some).reverse++S0 dst)
 let S2:=update S1 src tail
 have hp_init : PE (pk src (fun st o=>{ st with s1:=o })) 1
  (v0,S0) ({ v0 with s1:=(bs.map some++[none]++tail).head? },S0):=by
  simpa [hS0_src] using Prog.Exec.peek src (fun st o=>{ st with s1:=o }) v0 S0
 have hp_pop : PE (po src (fun st _=>st)) 1 (v1,S1) (v1,S2):=by
  have : S1 src=none :: tail:=by simp [S1,hne]
  simpa [S2,this] using Prog.Exec.pop src (fun st _=>st) v1 S1
 have hfinal : S2=update (update S src tail) dst (bs.map some).reverse:=by
  funext j
  by_cases hjd : j=dst
  · subst hjd; simp [S2,S1,S0,hne.symm]
  · by_cases hjs : j=src
    · subst hjs; simp [S2,hjd]
    · simp [S2,S1,S0,hjd,hjs]
 rw [hfinal] at hp_pop
 refine ⟨t0+(1+(t1+1)),v1,by omega,hf11.trans hf10,hf21.trans hf20,?_⟩
 exact pS he0 (pS hp_init (pS he1 hp_pop))
def pEqBitStack : MProg :=
 ld (fun st=>{ st with f1:=true }) ^ pk .bA (fun st o=>{ st with s1:=o }) ^ pk .bB (fun st o=>{ st with s2:=o }) ^ wh (fun st=>st.s1.isSome && st.s2.isSome) (
  po .bA (fun st o=>{ st with s1:=o }) ^ po .bB (fun st o=>{ st with s2:=o }) ^ ld (fun st=>{ st with f1:=st.f1 && (st.s1 == st.s2) }) ^ pk .bA (fun st o=>{ st with s1:=o }) ^ pk .bB (fun st o=>{ st with s2:=o })
 ) ^ ld (fun st=>{ st with f1:=st.f1 && (!st.s1.isSome) && (!st.s2.isSome) }) ^ pClear .bA ^ pClear .bB
lemma exec_pEqBitStack (v : RS) (S : Bank→ List Sym) :
 ∃ (t : ℕ) (v' : RS),t≤ 10*((S .bA).length+(S .bB).length)+12 ∧v'.f1=decide (S .bA=S .bB) ∧PE pEqBitStack t (v,S)
  (v',update (update S .bA []) .bB []):=by
 have hloop : ∀ (L₁ L₂ : List Sym) (va : RS) (Sa : Bank→ List Sym),Sa .bA=L₁→ Sa .bB=L₂ → va.s1=L₁.head?→ va.s2=L₂.head? → ∃ (t : ℕ) (vb : RS) (R₁ R₂ : List Sym),t≤ 6*(L₁.length+L₂.length)+1 ∧R₁.length≤ L₁.length∧R₂.length≤ L₂.length ∧(vb.f1 && (!vb.s1.isSome) && (!vb.s2.isSome))=(va.f1 && decide (L₁=L₂)) ∧PE (wh (fun st=>st.s1.isSome && st.s2.isSome) (
  po .bA (fun st o=>{ st with s1:=o }) ^ po .bB (fun st o=>{ st with s2:=o }) ^ ld (fun st=>{ st with f1:=st.f1 && (st.s1 == st.s2) }) ^ pk .bA (fun st o=>{ st with s1:=o }) ^ pk .bB (fun st o=>{ st with s2:=o })))
  t (va,Sa) (vb,update (update Sa .bA R₁) .bB R₂):=by
  intro L₁
  induction L₁ with
  | nil =>
   intro L₂ va Sa hA hB hs1 hs2
   refine ⟨1,va,[],L₂,by omega,le_rfl,le_rfl,?_,?_⟩
   · cases L₂ <;> simp [hs1,hs2]
   · have hupd : update (update Sa .bA []) .bB L₂=Sa:=by
      funext j
      by_cases hB' : j=.bB
      · subst hB'; simp [hB]
      · by_cases hA' : j=.bA
        · subst hA'; simp [hB',hA]
        · simp [hB',hA']
     rw [hupd]
     exact Prog.Exec.while_false (by simp [hs1])
  | cons a r₁ ih =>
   intro L₂ va Sa hA hB hs1 hs2
   cases L₂ with
   | nil =>
    refine ⟨1,va,a :: r₁,[],by omega,le_rfl,le_rfl,?_,?_⟩
    · simp [hs1,hs2]
    · have hupd : update (update Sa .bA (a :: r₁)) .bB []=Sa:=by
       funext j
       by_cases hB' : j=.bB
       · subst hB'; simp [hB]
       · by_cases hA' : j=.bA
         · subst hA'; simp [hB',hA]
         · simp [hB',hA']
      rw [hupd]
      exact Prog.Exec.while_false (by simp [hs2])
   | cons b r₂ =>
    let Sa1:=update Sa .bA r₁
    let va1 : RS:={ va with s1:=some a }
    let Sa2:=update Sa1 .bB r₂
    let va2 : RS:={ va1 with s2:=some b }
    let va3 : RS:={ va2 with f1:=va2.f1 && (va2.s1 == va2.s2) }
    let va4 : RS:={ va3 with s1:=r₁.head? }
    let va5 : RS:={ va4 with s2:=r₂.head? }
    have p1 : PE (po .bA (fun st o=>{ st with s1:=o })) 1 (va,Sa) (va1,Sa1):=by
     simpa [va1,Sa1,hA] using Prog.Exec.pop .bA (fun st o=>{ st with s1:=o }) va Sa
    have p2 : PE (po .bB (fun st o=>{ st with s2:=o })) 1 (va1,Sa1) (va2,Sa2):=by
     have : Sa1 .bB=b :: r₂:=by simp [Sa1,hB]
     simpa [va2,Sa2,this] using Prog.Exec.pop .bB (fun st o=>{ st with s2:=o }) va1 Sa1
    have p3 : PE (ld (fun st=>{ st with f1:=st.f1 && (st.s1 == st.s2) })) 1 (va2,Sa2) (va3,Sa2) :=
     Prog.Exec.load _ va2 Sa2
    have p4 : PE (pk .bA (fun st o=>{ st with s1:=o })) 1 (va3,Sa2) (va4,Sa2):=by
     have : Sa2 .bA=r₁:=by simp [Sa2,Sa1]
     simpa [va4,this] using Prog.Exec.peek .bA (fun st o=>{ st with s1:=o }) va3 Sa2
    have p5 : PE (pk .bB (fun st o=>{ st with s2:=o })) 1 (va4,Sa2) (va5,Sa2):=by
     have : Sa2 .bB=r₂:=by simp [Sa2]
     simpa [va5,this] using Prog.Exec.peek .bB (fun st o=>{ st with s2:=o }) va4 Sa2
    have hbody : PE _ 5 (va,Sa) (va5,Sa2) :=
     pS p1 (pS p2 (pS p3 (pS p4 p5)))
    obtain ⟨t',vb,R₁,R₂,ht',hR1,hR2,hres,hrest⟩:=ih r₂ va5 Sa2 (by simp [Sa2,Sa1]) (by simp [Sa2]) rfl rfl
    have hupd : update (update Sa2 .bA R₁) .bB R₂ =
     update (update Sa .bA R₁) .bB R₂:=by
     funext j; by_cases hB' : j=.bB <;> by_cases hA' : j=.bA <;> simp [Sa2,Sa1,hB',hA']
    rw [hupd] at hrest
    have hres' : (vb.f1 && (!vb.s1.isSome) && (!vb.s2.isSome)) =
     (va.f1 && decide (a :: r₁=b :: r₂)):=by
     rw [hres]
     dsimp only [va5,va4,va3,va2,va1]
     by_cases hab : a=b
     · subst hab; simp
     · simp [hab]
    refine ⟨1+5+t',vb,R₁,R₂,by simp; omega,by simp; omega,by simp; omega,hres',?_⟩
    exact Prog.Exec.while_true (by simp [hs1,hs2]) hbody hrest
 let v1 : RS:={ v with f1:=true }
 let v2 : RS:={ v1 with s1:=(S .bA).head? }
 let v3 : RS:={ v2 with s2:=(S .bB).head? }
 obtain ⟨t1,v4,R₁,R₂,ht1,hR1,hR2,hres,he1⟩:=hloop (S .bA) (S .bB) v3 S rfl rfl rfl rfl
 let S1:=update (update S .bA R₁) .bB R₂
 let v5 : RS:={ v4 with f1:=v4.f1 && (!v4.s1.isSome) && (!v4.s2.isSome) }
 obtain ⟨t2,v6,ht2,hf16,_,he2⟩:=epCl .bA v5 S1
 let S2:=update S1 .bA []
 obtain ⟨t3,v7,ht3,hf17,_,he3⟩:=epCl .bB v6 S2
 have hS1_A : S1 .bA=R₁:=by simp [S1]
 have hS2_B : S2 .bB=R₂:=by simp [S2,S1]
 rw [hS1_A] at ht2
 rw [hS2_B] at ht3
 have hfinal : update S2 .bB []=update (update S .bA []) .bB []:=by
  funext j; by_cases hB' : j=.bB <;> by_cases hA' : j=.bA <;> simp [S2,S1,hB',hA']
 rw [hfinal] at he3
 have hv5f1 : v5.f1=decide (S .bA=S .bB):=by
  dsimp only [v5]; rw [hres]; simp [v3,v2,v1]
 refine ⟨1+(1+(1+(t1+(1+(t2+t3))))),v7,by omega,by rw [hf17,hf16,hv5f1],?_⟩
 exact pS (Prog.Exec.load _ v S) (pS
  (Prog.Exec.peek .bA (fun st o=>{ st with s1:=o }) v1 S) (pS
  (Prog.Exec.peek .bB (fun st o=>{ st with s2:=o }) v2 S) (pS he1
  (pS (Prog.Exec.load _ v4 S1) (pS he2 he3)))))
def pDecodeCapped (rCap rDst : Fin 14) : MProg :=
 pClear (.reg rDst) ^ pClear (.arr 8) ^ pClear (.arr 9) ^ ld (fun st=>{ st with f1:=true }) ^ pk .bA (fun st o=>{ st with s1:=o }) ^ wh (fun st=>st.s1.isSome) (
  po .bA (fun st o=>{ st with s1:=o }) ^ cd (fun st=>st.f1) (
   ld (fun st=>{ st with f2:=(st.s1 == some (some true)) }) ^ pDoubleReg rDst ^ cd (fun st=>st.f2) (pInc rDst) pSk ^ pCmpReg rDst rCap ^ ld (fun st=>{ st with f1:=st.f1 || st.f2 })
  ) pSk ^ pk .bA (fun st o=>{ st with s1:=o })
 )
lemma epDC {rCap rDst : Fin 14} (hne : rCap≠rDst) (bits : List Bool) (cap : ℕ)
 (v : RS) (S : Bank→ List Sym)
 (hA : S .bA=bits.map some) (hCap : S (.reg rCap)=un0 cap) :
 ∃ (t : ℕ) (v' : RS) (res : ℕ),t≤ (70*cap+60)*bits.length+3*(S (.reg rDst)).length +3*(S (.arr 8)).length+3*(S (.arr 9)).length+25 ∧v'.f1=decide (hornerBits 0 bits≤ cap) ∧res≤ 2*cap+1 ∧(hornerBits 0 bits≤ cap→ res=hornerBits 0 bits) ∧PE (pDecodeCapped rCap rDst) t (v,S)
  (v',update (update (update (update S
   .bA []) (.reg rDst) (un0 res)) (.arr 8) []) (.arr 9) []):=by
 obtain ⟨t1,v1,ht1,_,_,he1⟩:=epCl (.reg rDst) v S
 let S1:=update S (.reg rDst) []
 obtain ⟨t2,v2,ht2,_,_,he2⟩:=epCl (.arr 8) v1 S1
 let S2:=update S1 (.arr 8) []
 obtain ⟨t3,v3,ht3,_,_,he3⟩:=epCl (.arr 9) v2 S2
 let S3:=update S2 (.arr 9) []
 have hS3_A : S3 .bA=bits.map some:=by simp [S3,S2,S1,hA]
 have hS3_Cap : S3 (.reg rCap)=un0 cap:=by simp [S3,S2,S1,hne,hCap]
 have hS3_Dst : S3 (.reg rDst)=un0 0:=by simp [S3,S2,S1,un0]
 have hS3_8 : S3 (.arr 8)=[]:=by simp [S3,S2]
 have hS3_9 : S3 (.arr 9)=[]:=by simp [S3]
 have hloop : ∀ (L : List Bool) (acc : ℕ) (ok : Bool) (va : RS) (Sa : Bank→ List Sym),Sa .bA=L.map some→ Sa (.reg rCap)=un0 cap→ Sa (.reg rDst)=un0 acc → Sa (.arr 8)=[]→ Sa (.arr 9)=[] → va.s1=(L.map some).head?→ va.f1=ok → (ok=true→ acc≤ cap)→ acc≤ 2*cap+1 → ∃ (t : ℕ) (vb : RS) (res : ℕ),t≤ (70*cap+60)*L.length+1 ∧vb.f1=(ok && decide (hornerBits acc L≤ cap)) ∧res≤ 2*cap+1 ∧(ok=true→ hornerBits acc L≤ cap→ res=hornerBits acc L) ∧PE (wh (fun st=>st.s1.isSome) (
  po .bA (fun st o=>{ st with s1:=o }) ^ cd (fun st=>st.f1) (
   ld (fun st=>{ st with f2:=(st.s1 == some (some true)) }) ^ pDoubleReg rDst ^ cd (fun st=>st.f2) (pInc rDst) pSk ^ pCmpReg rDst rCap ^ ld (fun st=>{ st with f1:=st.f1 || st.f2 })
  ) pSk ^ pk .bA (fun st o=>{ st with s1:=o })))
  t (va,Sa)
  (vb,update (update (update (update Sa
   .bA []) (.reg rDst) (un0 res)) (.arr 8) []) (.arr 9) []):=by
  intro L
  induction L with
  | nil =>
   intro acc ok va Sa hSaA hSaC hSaD hSa8 hSa9 hs1 hf1 hok hacc
   refine ⟨1,va,acc,by omega,?_,hacc,fun _ _=>rfl,?_⟩
   · cases ok
     · simp [hf1]
     · simp [hf1,hornerBits,hok rfl]
   · have hupd : update (update (update (update Sa
      .bA []) (.reg rDst) (un0 acc)) (.arr 8) []) (.arr 9) []=Sa:=by
      funext j
      by_cases h9 : j=.arr 9
      · subst h9; simp [hSa9]
      · by_cases h8 : j=.arr 8
        · subst h8; simp [h9,hSa8]
        · by_cases hd : j=.reg rDst
          · subst hd; simp [h9,h8,hSaD]
          · by_cases hA' : j=.bA
            · subst hA'; simp [h9,h8,hd,hSaA]
            · simp [h9,h8,hd,hA']
     rw [hupd]
     exact Prog.Exec.while_false (by simp [hs1])
  | cons b rest ih =>
   intro acc ok va Sa hSaA hSaC hSaD hSa8 hSa9 hs1 hf1 hok hacc
   let Sa1:=update Sa .bA (rest.map some)
   let va1 : RS:={ va with s1:=some (some b) }
   have p1 : PE (po .bA (fun st o=>{ st with s1:=o })) 1 (va,Sa) (va1,Sa1):=by
    simpa [va1,Sa1,hSaA] using Prog.Exec.pop .bA (fun st o=>{ st with s1:=o }) va Sa
   let thenProg : MProg :=
    ld (fun st=>{ st with f2:=(st.s1 == some (some true)) }) ^ pDoubleReg rDst ^ cd (fun st=>st.f2) (pInc rDst) pSk ^ pCmpReg rDst rCap ^ ld (fun st=>{ st with f1:=st.f1 || st.f2 })
   cases ok with
   | false =>
    have hbr : PE (cd (fun st=>st.f1) thenProg pSk) 2 (va1,Sa1) (va1,Sa1) :=
     cond_false (by simp [va1,hf1]) (Prog.Exec.skip (va1,Sa1))
    let va2 : RS:={ va1 with s1:=(rest.map some).head? }
    have p3 : PE (pk .bA (fun st o=>{ st with s1:=o })) 1 (va1,Sa1) (va2,Sa1):=by
     simpa [va2,Sa1] using Prog.Exec.peek .bA (fun st o=>{ st with s1:=o }) va1 Sa1
    have hbody : PE _ 4 (va,Sa) (va2,Sa1) :=
     pS p1 (pS hbr p3)
    obtain ⟨t',vb,res,ht',hf1',hres,hval,hrest⟩:=ih acc false va2 Sa1
     (by simp [Sa1]) (by simp [Sa1,hSaC]) (by simp [Sa1,hSaD])
     (by simp [Sa1,hSa8]) (by simp [Sa1,hSa9]) rfl (by simp [va2,va1,hf1])
     (fun h=>by cases h) hacc
    have hupd : update (update (update (update Sa1
     .bA []) (.reg rDst) (un0 res)) (.arr 8) []) (.arr 9) [] =
     update (update (update (update Sa
      .bA []) (.reg rDst) (un0 res)) (.arr 8) []) (.arr 9) []:=by
     funext j; by_cases h9 : j=.arr 9 <;> by_cases h8 : j=.arr 8 <;>
      by_cases hd : j=.reg rDst <;> by_cases hA' : j=.bA <;> simp [Sa1,h9,h8,hd,hA']
    rw [hupd] at hrest
    refine ⟨1+4+t',vb,res,by simp; nlinarith,by simpa using hf1',hres,(fun h=>by cases h),?_⟩
    exact Prog.Exec.while_true (by simp [hs1]) hbody hrest
   | true =>
    have hacc_le : acc≤ cap:=hok rfl
    let va2 : RS:={ va1 with f2:=(va1.s1 == some (some true)) }
    have pload1 : PE (ld (fun st=>{ st with f2:=(st.s1 == some (some true)) }))
     1 (va1,Sa1) (va2,Sa1):=Prog.Exec.load _ va1 Sa1
    have hSa1_D : Sa1 (.reg rDst)=un0 acc:=by simp [Sa1,hSaD]
    have hSa1_9 : Sa1 (.arr 9)=[]:=by simp [Sa1,hSa9]
    obtain ⟨td,vd,htd,_,hf2d,hed⟩:=exec_pDoubleReg rDst acc va2 Sa1 hSa1_D
    let Sa2:=update (update Sa1 (.reg rDst) (un0 (2*acc))) (.arr 9) []
    let newAcc:=2*acc+if b then 1 else 0
    have hvd_f2 : vd.f2=b:=by rw [hf2d]; cases b <;> simp [va2,va1]
    let Sa3:=update Sa2 (.reg rDst) (un0 newAcc)
    have hinc : ∃ ti,ti≤ 2∧PE (cd (fun st=>st.f2) (pInc rDst) pSk) ti (vd,Sa2) (vd,Sa3):=by
     cases b with
     | true =>
      refine ⟨1+1,le_rfl,cond_true (c:=fun (st : RS)=>st.f2) hvd_f2 ?_⟩
      have hSa2_D : Sa2 (.reg rDst)=un0 (2*acc):=by simp [Sa2]
      simpa [Sa3,newAcc] using epIn rDst (2*acc) vd Sa2 hSa2_D
     | false =>
      refine ⟨1+1,le_rfl,cond_false (c:=fun (st : RS)=>st.f2) hvd_f2 ?_⟩
      have hSa3_eq : Sa3=Sa2:=by
       funext j; by_cases hd : j=.reg rDst
       · subst hd; simp [Sa3,Sa2,newAcc]
       · simp [Sa3,hd]
      rw [hSa3_eq]; exact Prog.Exec.skip (vd,Sa2)
    obtain ⟨ti,hti,hei⟩:=hinc
    have hSa3_D : Sa3 (.reg rDst)=un0 newAcc:=by simp [Sa3]
    have hSa3_C : Sa3 (.reg rCap)=un0 cap:=by simp [Sa3,Sa2,Sa1,hne,hSaC]
    have hSa3_8 : Sa3 (.arr 8)=[]:=by simp [Sa3,Sa2,Sa1,hSa8]
    have hSa3_9 : Sa3 (.arr 9)=[]:=by simp [Sa3,Sa2]
    obtain ⟨tc,vc,htc,hf1c,hf2c,hec⟩:=epCm hne.symm newAcc cap vd Sa3 hSa3_D hSa3_C
    let Sa4:=update (update Sa3 (.arr 8) []) (.arr 9) []
    let vc2 : RS:={ vc with f1:=vc.f1 || vc.f2 }
    have pload2 : PE (ld (fun st=>{ st with f1:=st.f1 || st.f2 })) 1 (vc,Sa4) (vc2,Sa4) :=
     Prog.Exec.load _ vc Sa4
    have hvc2_f1 : vc2.f1=decide (newAcc≤ cap):=by
     dsimp only [vc2]; rw [hf1c,hf2c]
     by_cases hle : newAcc≤ cap
     · rcases Nat.eq_or_lt_of_le hle with rfl | hlt
       · simp
       · simp [hle,hlt]
     · have h1 : newAcc≠cap:=by omega
       have h2 : ¬ newAcc < cap:=by omega
       simp [hle,h1,h2]
    have hthen : PE _ (1+(td+(ti+(tc+1)))) (va1,Sa1) (vc2,Sa4) :=
     pS pload1 (pS hed (pS hei (pS hec pload2)))
    have hbr : PE (cd (fun st=>st.f1) _ pSk) (1+(1+(td+(ti+(tc+1)))))
     (va1,Sa1) (vc2,Sa4) :=
     cond_true (by simp [va1,hf1]) hthen
    let vc3 : RS:={ vc2 with s1:=(rest.map some).head? }
    have hSa4_A : Sa4 .bA=rest.map some:=by simp [Sa4,Sa3,Sa2,Sa1]
    have p3 : PE (pk .bA (fun st o=>{ st with s1:=o })) 1 (vc2,Sa4) (vc3,Sa4):=by
     simpa [vc3,hSa4_A] using Prog.Exec.peek .bA (fun st o=>{ st with s1:=o }) vc2 Sa4
    have hbody : PE _ (1+(1+(1+(td+(ti+(tc+1))))+1)) (va,Sa) (vc3,Sa4) :=
     pS p1 (pS hbr p3)
    have hnew_le : newAcc≤ 2*cap+1:=by dsimp only [newAcc]; split_ifs <;> omega
    obtain ⟨t',vb,res,ht',hf1',hres,hval,hrest⟩:=ih newAcc (decide (newAcc≤ cap)) vc3 Sa4
     hSa4_A (by simp [Sa4,hSa3_C]) (by simp [Sa4,hSa3_D]) (by simp [Sa4]) (by simp [Sa4])
     rfl (by simpa [vc3] using hvc2_f1) (fun h=>of_decide_eq_true h) hnew_le
    have hupd : update (update (update (update Sa4
     .bA []) (.reg rDst) (un0 res)) (.arr 8) []) (.arr 9) [] =
     update (update (update (update Sa
      .bA []) (.reg rDst) (un0 res)) (.arr 8) []) (.arr 9) []:=by
     funext j; by_cases h9 : j=.arr 9 <;> by_cases h8 : j=.arr 8 <;>
      by_cases hd : j=.reg rDst <;> by_cases hA' : j=.bA <;> simp [Sa4,Sa3,Sa2,Sa1,h9,h8,hd,hA']
    rw [hupd] at hrest
    rw [hSa1_9] at htd
    rw [hSa3_8,hSa3_9] at htc
    have hf1_eq : vb.f1=(true && decide (hornerBits acc (b :: rest)≤ cap)):=by
     rw [hf1']
     change (decide (newAcc≤ cap) && decide (hornerBits newAcc rest≤ cap)) =
      (true && decide (hornerBits newAcc rest≤ cap))
     have hge : newAcc≤ hornerBits newAcc rest:=hornerBits_ge newAcc rest
     by_cases h1 : hornerBits newAcc rest≤ cap
     · have h2 : newAcc≤ cap:=hge.trans h1
       simp [h1,h2]
     · simp [h1]
    have hval' : true=true→ hornerBits acc (b :: rest)≤ cap→ res=hornerBits acc (b :: rest):=by
     intro _ hle
     change hornerBits newAcc rest≤ cap at hle
     have h2 : newAcc≤ cap:=(hornerBits_ge newAcc rest).trans hle
     exact hval (decide_eq_true h2) hle
    refine ⟨1+(1+(1+(1+(td+(ti+(tc+1))))+1))+t',vb,res,?_,hf1_eq,hres,hval',?_⟩
    · simp only [List.length_cons,length_nil] at ht' htd htc ⊢
      nlinarith
    · exact Prog.Exec.while_true (by simp [hs1]) hbody hrest
 let v4 : RS:={ v3 with f1:=true }
 let v5 : RS:={ v4 with s1:=(bits.map some).head? }
 obtain ⟨t4,v6,res,ht4,hf16,hres,hval,he4⟩:=hloop bits 0 true v5 S3
  hS3_A hS3_Cap hS3_Dst hS3_8 hS3_9 rfl rfl (fun _=>Nat.zero_le _) (by omega)
 have hS1_8 : S1 (.arr 8)=S (.arr 8):=by simp [S1]
 have hS2_9 : S2 (.arr 9)=S (.arr 9):=by simp [S2,S1]
 rw [hS1_8] at ht2
 rw [hS2_9] at ht3
 have hfinal : update (update (update (update S3
  .bA []) (.reg rDst) (un0 res)) (.arr 8) []) (.arr 9) [] =
  update (update (update (update S
   .bA []) (.reg rDst) (un0 res)) (.arr 8) []) (.arr 9) []:=by
  funext j; by_cases h9 : j=.arr 9 <;> by_cases h8 : j=.arr 8 <;>
   by_cases hd : j=.reg rDst <;> by_cases hA' : j=.bA <;> simp [S3,S2,S1,h9,h8,hd,hA']
 rw [hfinal] at he4
 refine ⟨t1+(t2+(t3+(1+(1+t4)))),v6,res,by omega,by simpa using hf16,hres,hval rfl,?_⟩
 exact pS he1 (pS he2 (pS he3
  (pS (Prog.Exec.load _ v3 S3)
   (pS (by simpa [v5,hS3_A] using Prog.Exec.peek .bA (fun st o=>{ st with s1:=o }) v4 S3) he4))))
def pClearList : List Bank→ MProg
 | []=>pSk
 | k :: ks=>pClear k ^ pClearList ks
lemma exec_pClearList (ks : List Bank) (v : RS) (S : Bank→ List Sym) :
 ∃ (t : ℕ) (v' : RS),t≤ 3*(ks.map fun k=>(S k).length).sum+2*ks.length+1 ∧PE (pClearList ks) t (v,S)
  (v',fun j=>if j ∈ ks then [] else S j):=by
 induction ks generalizing v S with
 | nil =>
  refine ⟨1,v,by omega,?_⟩
  change PE pSk 1 (v,S) (v,fun j=>if j ∈ ([] : List Bank) then [] else S j)
  have hfn : (fun j : Bank=>if j ∈ ([] : List Bank) then [] else S j)=S:=by
   funext j; simp
  rw [hfn]
  exact Prog.Exec.skip (v,S)
 | cons k rest ih =>
  obtain ⟨t1,v1,ht1,_,_,he1⟩:=epCl k v S
  let S1:=update S k []
  obtain ⟨t2,v2,ht2,he2⟩:=ih v1 S1
  have hsum_le : (rest.map fun j=>(S1 j).length).sum≤ (rest.map fun j=>(S j).length).sum:=by
   have hpt : ∀ j,(S1 j).length≤ (S j).length:=fun j=>by
    by_cases hjk : j=k
    · subst hjk; simp [S1]
    · simp [S1,hjk]
   clear he1 he2 ht1 ht2 ih
   induction rest with
   | nil=>simp
   | cons a rs ihr=>simp only [List.map_cons,List.sum_cons]; have:=hpt a; omega
  have hfinal : (fun j=>if j ∈ rest then [] else S1 j) =
   (fun j=>if j ∈ k :: rest then [] else S j):=by
   funext j
   by_cases hjr : j ∈ rest
   · simp [hjr]
   · by_cases hjk : j=k
     · subst hjk; simp [S1,hjr]
     · simp [S1,hjr,hjk]
  rw [hfinal] at he2
  refine ⟨t1+t2,v2,by simp only [List.map_cons,List.sum_cons,List.length_cons]; omega,?_⟩
  exact pS he1 he2
def nonOutBanks : List Bank :=
 [.inp,.raw,.rTm,.bA,.bB,.bTm,.oRv] ++(List.finRange 14).map Bank.reg ++(List.finRange 10).map Bank.arr
lemma mem_nonOutBanks_iff (j : Bank) : j ∈ nonOutBanks↔j≠.out:=by
 cases j <;> simp [nonOutBanks,List.mem_finRange]
def pClearAllExceptOut : MProg :=
 pClearList nonOutBanks ^ ld (fun _=>initRegState)
lemma exec_pClearAllExceptOut (v : RS) (S : Bank→ List Sym) (B : ℕ)
 (hB : ∀ k : Bank,k≠.out→ (S k).length≤ B) :
 ∃ t : ℕ,t≤ 93*B+65 ∧PE pClearAllExceptOut t (v,S)
  (initRegState,fun j=>if j=.out then S .out else []):=by
 obtain ⟨t1,v1,ht1,he1⟩:=exec_pClearList nonOutBanks v S
 have hlen : nonOutBanks.length=31:=by decide
 have hsum : (nonOutBanks.map fun k=>(S k).length).sum≤ 31*B:=by
  have hbound : ∀ L : List Bank,(∀ k ∈ L,(S k).length≤ B) → (L.map fun k=>(S k).length).sum≤ L.length*B:=by
   intro L
   induction L with
   | nil=>intro _; simp
   | cons a rs ih =>
    intro h
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    have h1:=h a (by simp)
    have h2:=ih fun k hk=>h k (by simp [hk])
    nlinarith
  have h1:=hbound nonOutBanks fun k hk=>hB k ((mem_nonOutBanks_iff k).mp hk)
  rw [hlen] at h1
  omega
 have hfn : (fun j=>if j ∈ nonOutBanks then [] else S j) =
  (fun j=>if j=.out then S .out else []):=by
  funext j
  by_cases hj : j=.out
  · subst hj
    have hnot : Bank.out ∉ nonOutBanks:=by simp [mem_nonOutBanks_iff]
    simp [hnot]
  · have hmem : j ∈ nonOutBanks:=(mem_nonOutBanks_iff j).mpr hj
    simp [hmem,hj]
 rw [hfn] at he1
 refine ⟨t1+1,by omega,pS he1 (Prog.Exec.load (fun _=>initRegState) v1 _)⟩
abbrev rN    : Fin 14:=0
abbrev rM    : Fin 14:=1
abbrev rIter : Fin 14:=⟨2,by decide⟩
abbrev rI    : Fin 14:=⟨3,by decide⟩
abbrev rJ    : Fin 14:=⟨4,by decide⟩
abbrev rA    : Fin 14:=⟨5,by decide⟩
abbrev rB    : Fin 14:=⟨6,by decide⟩
abbrev rC    : Fin 14:=⟨7,by decide⟩
abbrev rD    : Fin 14:=⟨8,by decide⟩
abbrev rE    : Fin 14:=⟨9,by decide⟩
abbrev rF    : Fin 14:=⟨10,by decide⟩
abbrev rG    : Fin 14:=⟨11,by decide⟩
abbrev rH    : Fin 14:=⟨12,by decide⟩
abbrev rK    : Fin 14:=⟨13,by decide⟩
abbrev aU      : Fin 8:=0
abbrev aV      : Fin 8:=1
abbrev aC      : Fin 8:=⟨2,by decide⟩
abbrev aI      : Fin 8:=⟨3,by decide⟩
abbrev aCp   : Fin 8:=⟨4,by decide⟩
abbrev aCN : Fin 8:=⟨5,by decide⟩
abbrev aDs   : Fin 8:=⟨6,by decide⟩
abbrev aPr    : Fin 8:=⟨7,by decide⟩
@[simp] lemma aBI (a b : Fin 8) : (aB a=aB b)↔(a=b) :=
 ⟨fun h=>Fin.ext (Fin.mk.inj (Bank.arr.inj h)),fun h=>congrArg aB h⟩
@[simp] lemma fin_zero_eq_mk {n : ℕ} [NeZero n] (k : ℕ) (hk : k < n) : ((0 : Fin n)=⟨k,hk⟩)↔(0=k):=Fin.ext_iff
@[simp] lemma fin_mk_eq_zero {n : ℕ} [NeZero n] (k : ℕ) (hk : k < n) : (⟨k,hk⟩=(0 : Fin n))↔(k=0):=Fin.ext_iff
@[simp] lemma fin_one_eq_mk {n : ℕ} [NeZero n] (k : ℕ) (hk : k < n) : ((1 : Fin n)=⟨k,hk⟩)↔(1 % n=k):=by
 simp [Fin.ext_iff]
@[simp] lemma fin_mk_eq_one {n : ℕ} [NeZero n] (k : ℕ) (hk : k < n) : (⟨k,hk⟩=(1 : Fin n))↔(k=1 % n):=by
 simp [Fin.ext_iff]
def bLs {m : ℕ} (inI : Fin m→ Bool) : List ℕ :=
 List.ofFn fun i : Fin m=>if inI i then 1 else 0
lemma bLL {m : ℕ} (inI : Fin m→ Bool) : (bLs inI).length=m:=by
 simp [bLs]
lemma boolList_getElem {m : ℕ} (inI : Fin m→ Bool) (i : ℕ) (hi : i < m) :
 (bLs inI)[i]'(by simp [bLs,hi])=if inI ⟨i,hi⟩ then 1 else 0:=by
 simp [bLs]
lemma boolList_set {m : ℕ} (inI : Fin m→ Bool) (u : Fin m) (b : Bool) :
 (bLs inI).set u.val (if b then 1 else 0) =
 bLs (fun x=>if x=u then b else inI x):=by
 apply List.ext_getElem
 · simp [bLs]
 · intro i h1 h2
   simp only [bLs,List.length_set,List.length_ofFn] at h1 h2
   by_cases hiu : i=u.val
   · subst hiu
     have hfin : (⟨u.val,h2⟩ : Fin m)=u:=Fin.ext rfl
     simp [bLs,hfin]
   · have hfin : (⟨i,h2⟩ : Fin m)≠u:=fun h=>hiu (congrArg Fin.val h)
     simp only [bLs]
     rw [List.getElem_set_ne (Ne.symm hiu)]
     simp [hfin]
lemma ofFn_set {k : ℕ} (f : Fin k→ ℕ) (u : Fin k) (val : ℕ) :
 (List.ofFn f).set u.val val=List.ofFn (fun x : Fin k=>if x=u then val else f x):=by
 apply List.ext_getElem
 · simp
 · intro i h1 h2
   simp only [List.length_set,List.length_ofFn] at h1 h2
   by_cases hiu : i=u.val
   · subst hiu
     have hfin : (⟨u.val,h2⟩ : Fin k)=u:=Fin.ext rfl
     simp [hfin]
   · have hfin : (⟨i,h2⟩ : Fin k)≠u:=fun h=>hiu (congrArg Fin.val h)
     rw [List.getElem_set_ne (Ne.symm hiu)]
     simp [hfin]
lemma arrEnc_ofFn_length_le {k : ℕ} (f : Fin k→ ℕ) (B : ℕ) (hf : ∀ i : Fin k,f i≤ B) :
 (aE (List.ofFn f)).length≤ k*(B+1):=by
 have h:=aELL (List.ofFn f) B fun x hx=>by
  rw [List.mem_ofFn] at hx; rcases hx with ⟨i,rfl⟩; exact hf i
 simpa using h
lemma arrEnc_boolList_length_le {m : ℕ} (inI : Fin m→ Bool) :
 (aE (bLs inI)).length≤ 2*m:=by
 have h:=arrEnc_ofFn_length_le (fun i : Fin m=>if inI i then 1 else 0) 1 fun i=>by
  cases inI i <;> decide
 simpa [bLs,Nat.mul_comm] using h
def pFor (rIdx rLim : Fin 14) (body : MProg) : MProg :=
 pSetZero rIdx ^ pCmpReg rIdx rLim ^ wh (fun st=>st.f2) (
  body ^ pInc rIdx ^ pCmpReg rIdx rLim
 )
lemma epFor {rIdx rLim : Fin 14} (hne : rIdx≠rLim) (body : MProg) (lim B : ℕ)
 (Inv : ℕ→ (Bank→ List Sym)→ Prop)
 (v : RS) (S : Bank→ List Sym)
 (hLim : S (.reg rLim)=un0 lim)
 (hInit : Inv 0 (update (update (update S
  (.reg rIdx) (un0 0)) (.arr 8) []) (.arr 9) []))
 (hStep : ∀ (k : ℕ) (_hk : k < lim) (vk : RS) (Sk : Bank→ List Sym),Inv k Sk → Sk (.reg rIdx)=un0 k→ Sk (.reg rLim)=un0 lim → Sk (.arr 8)=[]→ Sk (.arr 9)=[] → ∃ (tb : ℕ) (vb : RS) (Sb : Bank→ List Sym),tb≤ B ∧Sb (.reg rIdx)=un0 k∧Sb (.reg rLim)=un0 lim ∧Sb (.arr 8)=[]∧Sb (.arr 9)=[] ∧Inv (k+1) (update Sb (.reg rIdx) (un0 (k+1))) ∧PE body tb (vk,Sk) (vb,Sb)) :
 ∃ (t : ℕ) (v' : RS) (S' : Bank→ List Sym),t≤ lim*(B+30*lim+25)+15*lim +3*(S (.reg rIdx)).length+3*(S (.arr 8)).length+3*(S (.arr 9)).length+30 ∧Inv lim S' ∧S' (.reg rIdx)=un0 lim∧S' (.reg rLim)=un0 lim ∧S' (.arr 8)=[]∧S' (.arr 9)=[] ∧PE (pFor rIdx rLim body) t (v,S) (v',S'):=by
 obtain ⟨t0,v0,ht0,_,_,he0⟩:=epSZ rIdx v S
 let S0:=update S (.reg rIdx) (un0 0)
 have hS0_i : S0 (.reg rIdx)=un0 0:=by simp [S0]
 have hS0_l : S0 (.reg rLim)=un0 lim:=by simp [S0,hne.symm,hLim]
 obtain ⟨t1,v1,ht1,_,hf21,he1⟩:=epCm hne 0 lim v0 S0 hS0_i hS0_l
 let S1:=update (update S0 (.arr 8) []) (.arr 9) []
 have hS1_i : S1 (.reg rIdx)=un0 0:=by simp [S1,S0]
 have hS1_l : S1 (.reg rLim)=un0 lim:=by simp [S1,S0,hne.symm,hLim]
 have hS1_8 : S1 (.arr 8)=[]:=by simp [S1]
 have hS1_9 : S1 (.arr 9)=[]:=by simp [S1]
 have hloop : ∀ (rem : ℕ) (k : ℕ) (hk : k+rem=lim) (vk : RS) (Sk : Bank→ List Sym),Inv k Sk → Sk (.reg rIdx)=un0 k→ Sk (.reg rLim)=un0 lim → Sk (.arr 8)=[]→ Sk (.arr 9)=[] → vk.f2=decide (k < lim) → ∃ (tw : ℕ) (vw : RS) (Sw : Bank→ List Sym),tw≤ rem*(B+30*lim+25)+1 ∧Inv lim Sw ∧Sw (.reg rIdx)=un0 lim∧Sw (.reg rLim)=un0 lim ∧Sw (.arr 8)=[]∧Sw (.arr 9)=[] ∧PE (wh (fun st=>st.f2) (body ^ pInc rIdx ^ pCmpReg rIdx rLim))
  tw (vk,Sk) (vw,Sw):=by
  intro rem
  induction rem with
  | zero =>
   intro k hk vk Sk hInv hki hkl hk8 hk9 hkf2
   have hkeq : k=lim:=by omega
   subst hkeq
   refine ⟨1,vk,Sk,by omega,hInv,hki,hkl,hk8,hk9,?_⟩
   exact Prog.Exec.while_false (by simp [hkf2])
  | succ rem ih =>
   intro k hk vk Sk hInv hki hkl hk8 hk9 hkf2
   have hklt : k < lim:=by omega
   obtain ⟨tb,vb,Sb,htb,hbi,hbl,hb8,hb9,hInv',heb⟩ :=
    hStep k hklt vk Sk hInv hki hkl hk8 hk9
   let Sb1:=update Sb (.reg rIdx) (un0 (k+1))
   have heinc : PE (pInc rIdx) 1 (vb,Sb) (vb,Sb1) :=
    epIn rIdx k vb Sb hbi
   have hSb1_i : Sb1 (.reg rIdx)=un0 (k+1):=by simp [Sb1]
   have hSb1_l : Sb1 (.reg rLim)=un0 lim:=by simp [Sb1,hne.symm,hbl]
   have hSb1_8 : Sb1 (.arr 8)=[]:=by simp [Sb1,hb8]
   have hSb1_9 : Sb1 (.arr 9)=[]:=by simp [Sb1,hb9]
   obtain ⟨tc,vc,htc,_,hf2c,hec⟩:=epCm hne (k+1) lim vb Sb1 hSb1_i hSb1_l
   have hSb1_eq : update (update Sb1 (.arr 8) []) (.arr 9) []=Sb1:=by
    funext j
    by_cases h9 : j=.arr 9
    · subst h9; simp [hSb1_9]
    · by_cases h8 : j=.arr 8
      · subst h8; simp [h9,hSb1_8]
      · simp [h9,h8]
   rw [hSb1_eq] at hec
   rw [hSb1_8,hSb1_9] at htc
   obtain ⟨tw,vw,Sw,htw,hInvW,hwi,hwl,hw8,hw9,hew⟩ :=
    ih (k+1) (by omega) vc Sb1 hInv' hSb1_i hSb1_l hSb1_8 hSb1_9 hf2c
   have hbody : PE (body ^ pInc rIdx ^ pCmpReg rIdx rLim) (tb+(1+tc)) (vk,Sk) (vc,Sb1) :=
    pS heb (pS heinc hec)
   refine ⟨1+(tb+(1+tc))+tw,vw,Sw,?_,hInvW,hwi,hwl,hw8,hw9,?_⟩
   · simp only [length_nil] at htc
     have h1 : k+1+lim≤ 2*lim:=by omega
     nlinarith
   · exact Prog.Exec.while_true (by simp [hkf2,hklt]) hbody hew
 obtain ⟨tw,vw,Sw,htw,hInvW,hwi,hwl,hw8,hw9,hew⟩ :=
  hloop lim 0 (Nat.zero_add lim) v1 S1 hInit hS1_i hS1_l hS1_8 hS1_9 hf21
 have hS0_8 : S0 (.arr 8)=S (.arr 8):=by simp [S0]
 have hS0_9 : S0 (.arr 9)=S (.arr 9):=by simp [S0]
 rw [hS0_8,hS0_9] at ht1
 refine ⟨t0+(t1+tw),vw,Sw,by omega,hInvW,hwi,hwl,hw8,hw9,pS he0 (pS he1 hew)⟩
def pIsNonZero (r : Fin 14) : MProg :=
 pk (.reg r) (fun st o=>{ st with f1:=o.isSome })
lemma epNZ (r : Fin 14) (k : ℕ) (v : RS) (S : Bank→ List Sym)
 (hr : S (.reg r)=un0 k) :
 ∃ v' : RS,v'.f1=decide (k≠0) ∧PE (pIsNonZero r) 1 (v,S) (v',S):=by
 refine ⟨{ v with f1:=(S (.reg r)).head?.isSome },?_,?_⟩
 · cases k <;> simp [hr,un0]
 · unfold pIsNonZero
   exact Prog.Exec.peek (.reg r) (fun st o=>{ st with f1:=o.isSome }) v S
def pInitArrConst (a : Fin 8) (rIdx rLen rVal : Fin 14) : MProg :=
 pClear (aB a) ^ pFor rIdx rLen (pAppendArr a rVal)
lemma exec_pInitArrConst (a : Fin 8) {rIdx rLen rVal : Fin 14}
 (h1 : rIdx≠rLen) (h2 : rIdx≠rVal)
 (len val : ℕ) (v : RS) (S : Bank→ List Sym)
 (hLen : S (.reg rLen)=un0 len) (hVal : S (.reg rVal)=un0 val) :
 ∃ (t : ℕ) (v' : RS) (S' : Bank→ List Sym),t≤ len*(8*len*(val+1)+9*val+30*len+45) +15*len+3*(S (aB a)).length+3*(S (.reg rIdx)).length +3*(S (.arr 8)).length+3*(S (.arr 9)).length+35 ∧S' (aB a)=aE (List.replicate len val) ∧S' (.reg rIdx)=un0 len∧S' (.arr 8)=[]∧S' (.arr 9)=[] ∧(∀ j,j≠aB a→ j≠.reg rIdx→ j≠.arr 8→ j≠.arr 9→ S' j=S j) ∧PE (pInitArrConst a rIdx rLen rVal) t (v,S) (v',S'):=by
 obtain ⟨tc,vc,htc,_,_,hec⟩:=epCl (aB a) v S
 let Sc:=update S (aB a) []
 let Inv : ℕ→ (Bank→ List Sym)→ Prop:=fun k Sk =>
  Sk (aB a)=aE (List.replicate k val) ∧(∀ j,j≠aB a→ j≠.reg rIdx→ j≠.arr 8→ j≠.arr 9→ Sk j=S j)
 have hSc_len : Sc (.reg rLen)=un0 len:=by simp [Sc,rNA rLen a,hLen]
 have hInit : Inv 0 (update (update (update Sc
  (.reg rIdx) (un0 0)) (.arr 8) []) (.arr 9) []):=by
  refine ⟨?_,fun j ja ji j8 j9=>by simp [Sc,ja,ji,j8,j9]⟩
  simp [Sc,aN8 a,aN9 a,aNR a rIdx,aE]
 obtain ⟨tf,vf,Sf,htf,hInvF,hfi,_,hf8,hf9,hef⟩:=epFor h1 (pAppendArr a rVal) len
  (8*len*(val+1)+9*val+18) Inv vc Sc hSc_len hInit (by
   intro k hk vk Sk hInv hki hkl hk8 hk9
   have hSk_a : Sk (aB a)=aE (List.replicate k val):=hInv.1
   have hSk_v : Sk (.reg rVal)=un0 val:=by
    rw [hInv.2 (.reg rVal) (rNA rVal a) (fun h=>h2 (Bank.reg.inj h).symm)
     (reg_ne_arr rVal 8) (reg_ne_arr rVal 9),hVal]
   obtain ⟨ta,va,hta,_,_,hea⟩:=epAA a rVal (List.replicate k val) val vk Sk hSk_a hSk_v
   let Sa:=update (update (update Sk
    (aB a) (aE (List.replicate k val++[val]))) (.arr 8) []) (.arr 9) []
   have hlen_le : (aE (List.replicate k val)).length≤ len*(val+1):=by
    have hle1:=aELL (List.replicate k val) val fun x hx=>by
     rw [List.mem_replicate] at hx; exact le_of_eq hx.2
    simp only [List.length_replicate] at hle1
    have : k*(val+1)≤ len*(val+1):=nMR _ (le_of_lt hk)
    exact hle1.trans this
   rw [hk8,hk9] at hta
   simp only [length_nil] at hta
   have h8mul : 8*(len*(val+1))=8*len*(val+1):=by ring
   refine ⟨ta,va,Sa,by omega,
    by simp [Sa,rNA rIdx a,hki],
    by simp [Sa,rNA rLen a,hkl],
    by simp [Sa],by simp [Sa],?_,hea⟩
   refine ⟨?_,fun j ja ji j8 j9=>by simp [Sa,ja,ji,j8,j9,hInv.2 j ja ji j8 j9]⟩
   simp only [uNe (aNR a rIdx),Sa,uNe (aN9 a),uNe (aN8 a),uSf]
   rw [← List.replicate_succ'])
 have hSc_i : Sc (.reg rIdx)=S (.reg rIdx):=by simp [Sc,rNA rIdx a]
 have hSc_8 : Sc (.arr 8)=S (.arr 8):=by simp [Sc,(aN8 a).symm]
 have hSc_9 : Sc (.arr 9)=S (.arr 9):=by simp [Sc,(aN9 a).symm]
 rw [hSc_i,hSc_8,hSc_9] at htf
 have hmul : len*(8*len*(val+1)+9*val+18+30*len+25) ≤
  len*(8*len*(val+1)+9*val+30*len+45):=Nat.mul_le_mul_left len (by omega)
 exact ⟨tc+tf,vf,Sf,by omega,hInvF.1,hfi,hf8,hf9,hInvF.2,pS hec hef⟩
def pInitArrId (a : Fin 8) (rIdx rLen : Fin 14) : MProg :=
 pClear (aB a) ^ pFor rIdx rLen (pAppendArr a rIdx)
lemma exec_pInitArrId (a : Fin 8) {rIdx rLen : Fin 14} (h1 : rIdx≠rLen)
 (len : ℕ) (v : RS) (S : Bank→ List Sym)
 (hLen : S (.reg rLen)=un0 len) :
 ∃ (t : ℕ) (v' : RS) (S' : Bank→ List Sym),t≤ len*(8*len*(len+1)+39*len+45) +15*len+3*(S (aB a)).length+3*(S (.reg rIdx)).length +3*(S (.arr 8)).length+3*(S (.arr 9)).length+35 ∧S' (aB a)=aE (List.range len) ∧S' (.reg rIdx)=un0 len∧S' (.arr 8)=[]∧S' (.arr 9)=[] ∧(∀ j,j≠aB a→ j≠.reg rIdx→ j≠.arr 8→ j≠.arr 9→ S' j=S j) ∧PE (pInitArrId a rIdx rLen) t (v,S) (v',S'):=by
 obtain ⟨tc,vc,htc,_,_,hec⟩:=epCl (aB a) v S
 let Sc:=update S (aB a) []
 let Inv : ℕ→ (Bank→ List Sym)→ Prop:=fun k Sk =>
  Sk (aB a)=aE (List.range k) ∧(∀ j,j≠aB a→ j≠.reg rIdx→ j≠.arr 8→ j≠.arr 9→ Sk j=S j)
 have hSc_len : Sc (.reg rLen)=un0 len:=by simp [Sc,rNA rLen a,hLen]
 have hInit : Inv 0 (update (update (update Sc
  (.reg rIdx) (un0 0)) (.arr 8) []) (.arr 9) []):=by
  refine ⟨?_,fun j ja ji j8 j9=>by simp [Sc,ja,ji,j8,j9]⟩
  simp [Sc,aN8 a,aN9 a,aNR a rIdx,aE]
 obtain ⟨tf,vf,Sf,htf,hInvF,hfi,_,hf8,hf9,hef⟩:=epFor h1 (pAppendArr a rIdx) len
  (8*len*(len+1)+9*len+18) Inv vc Sc hSc_len hInit (by
   intro k hk vk Sk hInv hki hkl hk8 hk9
   obtain ⟨ta,va,hta,_,_,hea⟩:=epAA a rIdx (List.range k) k vk Sk hInv.1 hki
   let Sa:=update (update (update Sk
    (aB a) (aE (List.range k++[k]))) (.arr 8) []) (.arr 9) []
   have hlen_le : (aE (List.range k)).length≤ len*(len+1):=by
    have hle1:=aELL (List.range k) len fun x hx=>by
     rw [List.mem_range] at hx; omega
    simp only [List.length_range] at hle1
    have : k*(len+1)≤ len*(len+1):=nMR _ (le_of_lt hk)
    exact hle1.trans this
   rw [hk8,hk9] at hta
   simp only [length_nil] at hta
   have h8mul : 8*(len*(len+1))=8*len*(len+1):=by ring
   refine ⟨ta,va,Sa,by omega,
    by simp [Sa,rNA rIdx a,hki],
    by simp [Sa,rNA rLen a,hkl],
    by simp [Sa],by simp [Sa],?_,hea⟩
   refine ⟨?_,fun j ja ji j8 j9=>by simp [Sa,ja,ji,j8,j9,hInv.2 j ja ji j8 j9]⟩
   simp only [uNe (aNR a rIdx),Sa,uNe (aN9 a),uNe (aN8 a),uSf]
   rw [← List.range_succ])
 have hSc_i : Sc (.reg rIdx)=S (.reg rIdx):=by simp [Sc,rNA rIdx a]
 have hSc_8 : Sc (.arr 8)=S (.arr 8):=by simp [Sc,(aN8 a).symm]
 have hSc_9 : Sc (.arr 9)=S (.arr 9):=by simp [Sc,(aN9 a).symm]
 rw [hSc_i,hSc_8,hSc_9] at htf
 have hmul : len*(8*len*(len+1)+9*len+18+30*len+25) ≤
  len*(8*len*(len+1)+39*len+45):=Nat.mul_le_mul_left len (by omega)
 exact ⟨tc+tf,vf,Sf,by omega,hInvF.1,hfi,hf8,hf9,hInvF.2,pS hec hef⟩
def pRelaxEdge (dAr : Fin 8) : MProg :=
 pGetArr aI rJ rA ^ pIsNonZero rA ^ cd (fun st=>st.f1) (
  pGetArr aU rJ rB ^ pGetArr aV rJ rC ^ pGetArr dAr rB rD ^ pGetArr dAr rC rE ^ pCmpReg rD rE ^ cd (fun st=>st.f2)
   (pSetArr dAr rC rD)
   (pSetArr dAr rB rE)
 ) pSk
def pCompId (dAr : Fin 8) : MProg :=
 pInitArrId dAr rF rN ^ pFor rF rN (pFor rJ rM (pRelaxEdge dAr))
def compIdPreserved (dAr : Fin 8) (j : Bank) : Prop :=
 j≠aB dAr∧j≠.arr 8∧j≠.arr 9 ∧j≠.reg rF∧j≠.reg rJ∧j≠.reg rA∧j≠.reg rB ∧j≠.reg rC∧j≠.reg rD∧j≠.reg rE
def compRegsBounded (S : Bank→ List Sym) (B : ℕ) : Prop :=
 (S (.reg rF)).length≤ B∧(S (.reg rJ)).length≤ B ∧(S (.reg rA)).length≤ B∧(S (.reg rB)).length≤ B ∧(S (.reg rC)).length≤ B∧(S (.reg rD)).length≤ B ∧(S (.reg rE)).length≤ B
lemma exec_pRelaxEdge {dAr : Fin 8} (hdU : dAr≠aU) (hdV : dAr≠aV) (hdI : dAr≠aI)
 {n m : ℕ} {U V : Fin m→ ℕ} (hUV : ∀ i : Fin m,U i < n∧V i < n)
 (inI : Fin m→ Bool) (comp : Fin n→ ℕ) (hcomp : ∀ w : Fin n,comp w < n)
 (j : Fin m) (B : ℕ) (hBn : n≤ B) (hBm : m≤ B)
 (v : RS) (S : Bank→ List Sym)
 (hSU : S (aB aU)=aE (List.ofFn U))
 (hSV : S (aB aV)=aE (List.ofFn V))
 (hSI : S (aB aI)=aE (bLs inI))
 (hSD : S (aB dAr)=aE (List.ofFn comp))
 (hSJ : S (.reg rJ)=un0 j.val)
 (hS8 : S (.arr 8)=[]) (hS9 : S (.arr 9)=[])
 (hReg : compRegsBounded S B) :
 ∃ (t : ℕ) (v' : RS) (S' : Bank→ List Sym),t≤ 150*B*(B+1)+250*B+200 ∧S' (aB dAr)=aE (List.ofFn (relaxEdge n U V inI j comp)) ∧S' (.reg rF)=S (.reg rF) ∧S' (.reg rJ)=un0 j.val∧S' (.arr 8)=[]∧S' (.arr 9)=[] ∧compRegsBounded S' B ∧(∀ k,compIdPreserved dAr k→ S' k=S k) ∧PE (pRelaxEdge dAr) t (v,S) (v',S'):=by
 have hdBankU : aB dAr≠aB aU:=fun h=>hdU (Fin.ext (Fin.mk.inj (Bank.arr.inj h)))
 have hdBankV : aB dAr≠aB aV:=fun h=>hdV (Fin.ext (Fin.mk.inj (Bank.arr.inj h)))
 have hdBankI : aB dAr≠aB aI:=fun h=>hdI (Fin.ext (Fin.mk.inj (Bank.arr.inj h)))
 have hlenI : (aE (bLs inI)).length≤ 2*B :=
  (arrEnc_boolList_length_le inI).trans (by omega)
 have hlenU : (aE (List.ofFn U)).length≤ B*(B+1) :=
  (arrEnc_ofFn_length_le U B fun i=>le_of_lt ((hUV i).1.trans_le hBn)).trans
   (nMR _ hBm)
 have hlenV : (aE (List.ofFn V)).length≤ B*(B+1) :=
  (arrEnc_ofFn_length_le V B fun i=>le_of_lt ((hUV i).2.trans_le hBn)).trans
   (nMR _ hBm)
 have hlenC : (aE (List.ofFn comp)).length≤ B*(B+1) :=
  (arrEnc_ofFn_length_le comp B fun w=>le_of_lt ((hcomp w).trans_le hBn)).trans
   (nMR _ hBn)
 obtain ⟨t1,v1,ht1,_,_,he1⟩:=epGA aI (by decide : rJ≠rA)
  (bLs inI) j.val (by simp [bLs]) v S hSI hSJ
 let S1:=update (update (update S
  (.reg rA) (un0 (if inI j then 1 else 0))) (.arr 8) []) (.arr 9) []
 have hS1_eq : update (update (update S
  (.reg rA) (un0 ((bLs inI)[j.val]'(by simp [bLs])))) (.arr 8) []) (.arr 9) []=S1:=by
  simp [S1,boolList_getElem]
 rw [hS1_eq] at he1
 rw [hS8,hS9] at ht1
 simp only [length_nil,bLL] at ht1
 obtain ⟨v2,hf12,he2⟩:=epNZ rA (if inI j then 1 else 0) v1 S1 (by simp [S1])
 cases hjI : inI j with
 | false =>
  have hf1_false : v2.f1=false:=by simp [hf12,hjI]
  have hrel : relaxEdge n U V inI j comp=comp:=by unfold relaxEdge; simp [hjI]
  refine ⟨t1+(1+(1+1)),v2,S1,?_,?_,by simp [S1],by simp [S1,hSJ],by simp [S1],by simp [S1],?_,?_,?_⟩
  · have:=hReg.2.2.1; omega
  · rw [hrel]; simp [S1,aN9 dAr,aN8 dAr,aNR dAr rA,hSD]
  · refine ⟨by simp [S1,hReg.1],by simp [S1,hReg.2.1],by simp [S1,hjI,un0],
     by simp [S1,hReg.2.2.2.1],by simp [S1,hReg.2.2.2.2.1],
     by simp [S1,hReg.2.2.2.2.2.1],by simp [S1,hReg.2.2.2.2.2.2]⟩
  · intro k hk; simp [S1,hk.2.1,hk.2.2.1,hk.2.2.2.2.2.1]
  · exact pS he1 (pS he2 (cond_false hf1_false (Prog.Exec.skip (v2,S1))))
 | true =>
  have hf1_true : v2.f1=true:=by simp [hf12,hjI]
  have hUj : U j < n:=(hUV j).1
  have hVj : V j < n:=(hUV j).2
  have hS1_U : S1 (aB aU)=aE (List.ofFn U):=by
   simp only [S1,uNe (aN9 aU),uNe (aN8 aU),uNe (aNR aU rA),hSU]
  have hS1_J : S1 (.reg rJ)=un0 j.val:=by simp [S1,hSJ]
  obtain ⟨t3,v3,ht3,_,_,he3⟩:=epGA aU (by decide : rJ≠rB)
   (List.ofFn U) j.val (by simp) v2 S1 hS1_U hS1_J
  let S2:=update (update (update S1
   (.reg rB) (un0 (U j))) (.arr 8) []) (.arr 9) []
  have hS2_eq : update (update (update S1
   (.reg rB) (un0 ((List.ofFn U)[j.val]'(by simp)))) (.arr 8) []) (.arr 9) []=S2:=by simp [S2]
  rw [hS2_eq] at he3
  have hS2_V : S2 (aB aV)=aE (List.ofFn V):=by
   simp only [S2,S1,uNe (aN9 aV),uNe (aN8 aV),uNe (aNR aV rB),uNe (aNR aV rA),hSV]
  obtain ⟨t4,v4,ht4,_,_,he4⟩:=epGA aV (by decide : rJ≠rC)
   (List.ofFn V) j.val (by simp) v3 S2 hS2_V (by simp [S2,S1,hSJ])
  let S3:=update (update (update S2
   (.reg rC) (un0 (V j))) (.arr 8) []) (.arr 9) []
  have hS3_eq : update (update (update S2
   (.reg rC) (un0 ((List.ofFn V)[j.val]'(by simp)))) (.arr 8) []) (.arr 9) []=S3:=by simp [S3]
  rw [hS3_eq] at he4
  have hS3_D : S3 (aB dAr)=aE (List.ofFn comp):=by
   simp [S3,S2,S1,aN9 dAr,aN8 dAr,aNR dAr rC,aNR dAr rB,aNR dAr rA,hSD]
  obtain ⟨t5,v5,ht5,_,_,he5⟩:=epGA dAr (by decide : rB≠rD)
   (List.ofFn comp) (U j) (by simp [hUj]) v4 S3 hS3_D (by simp [S3,S2])
  let cu:=comp ⟨U j,hUj⟩
  let S4:=update (update (update S3
   (.reg rD) (un0 cu)) (.arr 8) []) (.arr 9) []
  have hS4_eq : update (update (update S3
   (.reg rD) (un0 ((List.ofFn comp)[U j]'(by simp [hUj])))) (.arr 8) []) (.arr 9) []=S4:=by
   simp [S4,cu]
  rw [hS4_eq] at he5
  have hS4_D : S4 (aB dAr)=aE (List.ofFn comp):=by
   simp [S4,aN9 dAr,aN8 dAr,aNR dAr rD,hS3_D]
  obtain ⟨t6,v6,ht6,_,_,he6⟩:=epGA dAr (by decide : rC≠rE)
   (List.ofFn comp) (V j) (by simp [hVj]) v5 S4 hS4_D (by simp [S4,S3])
  let cv:=comp ⟨V j,hVj⟩
  let S5:=update (update (update S4
   (.reg rE) (un0 cv)) (.arr 8) []) (.arr 9) []
  have hS5_eq : update (update (update S4
   (.reg rE) (un0 ((List.ofFn comp)[V j]'(by simp [hVj])))) (.arr 8) []) (.arr 9) []=S5:=by
   simp [S5,cv]
  rw [hS5_eq] at he6
  obtain ⟨t7,v7,ht7,_,hf27,he7⟩:=epCm (by decide : rD≠rE) cu cv v6 S5
   (by simp [S5,S4]) (by simp [S5])
  have hS5_89 : update (update S5 (.arr 8) []) (.arr 9) []=S5:=by
   funext k; by_cases h9 : k=.arr 9
   · subst h9; simp [S5]
   · by_cases h8 : k=.arr 8
     · subst h8; simp [S5,h9]
     · simp [h9,h8]
  rw [hS5_89] at he7
  have hS5_D : S5 (aB dAr)=aE (List.ofFn comp):=by
   simp [S5,aN9 dAr,aN8 dAr,aNR dAr rE,hS4_D]
  have hcu_le : cu≤ B:=le_of_lt ((hcomp ⟨U j,hUj⟩).trans_le hBn)
  have hcv_le : cv≤ B:=le_of_lt ((hcomp ⟨V j,hVj⟩).trans_le hBn)
  have hU_le : U j≤ B:=le_of_lt (hUj.trans_le hBn)
  have hV_le : V j≤ B:=le_of_lt (hVj.trans_le hBn)
  have hbranch : ∃ (t8 : ℕ) (v8 : RS) (S6 : Bank→ List Sym),t8≤ 16*(aE (List.ofFn comp)).length+10*n+9*B+30 ∧S6 (aB dAr)=aE (List.ofFn (relaxEdge n U V inI j comp)) ∧(∀ k,k≠aB dAr→ k≠.arr 8→ k≠.arr 9→ S6 k=S5 k) ∧S6 (.arr 8)=[]∧S6 (.arr 9)=[] ∧PE (cd (fun st=>st.f2) (pSetArr dAr rC rD) (pSetArr dAr rB rE))
   t8 (v7,S5) (v8,S6):=by
   by_cases hlt : cu < cv
   · have hf2t : v7.f2=true:=by simp [hf27,hlt]
     obtain ⟨t8,v8,ht8,_,_,he8⟩:=epSA dAr (by decide : rC≠rD)
      (List.ofFn comp) (V j) cu (by simp [hVj]) v7 S5 hS5_D (by simp [S5,S4,S3]) (by simp [S5,S4])
     let S6:=update (update (update S5
      (aB dAr) (aE ((List.ofFn comp).set (V j) cu))) (.arr 8) []) (.arr 9) []
     have hset_eq : (List.ofFn comp).set (V j) cu=List.ofFn (relaxEdge n U V inI j comp):=by
      rw [ofFn_set comp ⟨V j,hVj⟩ cu]
      congr 1; funext w
      dsimp only [relaxEdge]
      simp only [hjI,hUj,hVj,↓reduceIte,↓reduceDIte]
      have hmin : min (comp ⟨U j,hUj⟩) (comp ⟨V j,hVj⟩)=cu:=min_eq_left (le_of_lt hlt)
      by_cases hwV : w.val=V j
      · have hw : w=⟨V j,hVj⟩:=Fin.ext hwV
        simp [hw,hmin]
      · have hw : w≠⟨V j,hVj⟩:=fun h=>hwV (congrArg Fin.val h)
        by_cases hwU : w.val=U j
        · have hw' : w=⟨U j,hUj⟩:=Fin.ext hwU
          simp [hw',hmin,cu]
        · simp [hw,hwU,hwV]
     have hS5_8 : S5 (.arr 8)=[]:=by simp [S5]
     have hS5_9 : S5 (.arr 9)=[]:=by simp [S5]
     rw [hS5_8,hS5_9] at ht8
     simp only [length_nil,List.length_ofFn] at ht8
     refine ⟨1+t8,v8,S6,by omega,by simp [S6,aN8 dAr,aN9 dAr,hset_eq],
      fun k kd k8 k9=>by simp [S6,kd,k8,k9],by simp [S6],by simp [S6],cond_true hf2t he8⟩
   · have hf2f : v7.f2=false:=by simp [hf27,hlt]
     obtain ⟨t8,v8,ht8,_,_,he8⟩:=epSA dAr (by decide : rB≠rE)
      (List.ofFn comp) (U j) cv (by simp [hUj]) v7 S5 hS5_D (by simp [S5,S4,S3,S2]) (by simp [S5])
     let S6:=update (update (update S5
      (aB dAr) (aE ((List.ofFn comp).set (U j) cv))) (.arr 8) []) (.arr 9) []
     have hset_eq : (List.ofFn comp).set (U j) cv=List.ofFn (relaxEdge n U V inI j comp):=by
      rw [ofFn_set comp ⟨U j,hUj⟩ cv]
      congr 1; funext w
      dsimp only [relaxEdge]
      simp only [hjI,hUj,hVj,↓reduceIte,↓reduceDIte]
      have hmin : min (comp ⟨U j,hUj⟩) (comp ⟨V j,hVj⟩)=cv:=min_eq_right (le_of_not_gt hlt)
      by_cases hwU : w.val=U j
      · have hw : w=⟨U j,hUj⟩:=Fin.ext hwU
        simp [hw,hmin]
      · have hw : w≠⟨U j,hUj⟩:=fun h=>hwU (congrArg Fin.val h)
        by_cases hwV : w.val=V j
        · have hw' : w=⟨V j,hVj⟩:=Fin.ext hwV
          simp [hw',hmin,cv]
        · simp [hw,hwU,hwV]
     have hS5_8 : S5 (.arr 8)=[]:=by simp [S5]
     have hS5_9 : S5 (.arr 9)=[]:=by simp [S5]
     rw [hS5_8,hS5_9] at ht8
     simp only [length_nil,List.length_ofFn] at ht8
     refine ⟨1+t8,v8,S6,by omega,by simp [S6,aN8 dAr,aN9 dAr,hset_eq],
      fun k kd k8 k9=>by simp [S6,kd,k8,k9],by simp [S6],by simp [S6],cond_false hf2f he8⟩
  obtain ⟨t8,v8,S6,ht8,hS6_D,hS6_fr,hS6_8,hS6_9,he8⟩:=hbranch
  have hS1_B : S1 (.reg rB)=S (.reg rB):=by simp [S1]
  have hS2_C : S2 (.reg rC)=S (.reg rC):=by simp [S2,S1]
  have hS3_rD : S3 (.reg rD)=S (.reg rD):=by simp [S3,S2,S1]
  have hS4_rE : S4 (.reg rE)=S (.reg rE):=by simp [S4,S3,S2,S1]
  have hS1_8 : S1 (.arr 8)=[]:=by simp [S1]
  have hS1_9 : S1 (.arr 9)=[]:=by simp [S1]
  have hS2_8 : S2 (.arr 8)=[]:=by simp [S2]
  have hS2_9 : S2 (.arr 9)=[]:=by simp [S2]
  have hS3_8 : S3 (.arr 8)=[]:=by simp [S3]
  have hS3_9 : S3 (.arr 9)=[]:=by simp [S3]
  have hS4_8 : S4 (.arr 8)=[]:=by simp [S4]
  have hS4_9 : S4 (.arr 9)=[]:=by simp [S4]
  have hS5_8 : S5 (.arr 8)=[]:=by simp [S5]
  have hS5_9 : S5 (.arr 9)=[]:=by simp [S5]
  rw [hS1_B,hS1_8,hS1_9] at ht3
  rw [hS2_C,hS2_8,hS2_9] at ht4
  rw [hS3_rD,hS3_8,hS3_9] at ht5
  rw [hS4_rE,hS4_8,hS4_9] at ht6
  rw [hS5_8,hS5_9] at ht7
  simp only [length_nil,List.length_ofFn] at ht3 ht4 ht5 ht6 ht7
  have hB1 : 1≤ B:=by have:=Nat.zero_lt_of_lt hUj; omega
  have hReg6 : compRegsBounded S6 B:=by
   refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
   · rw [hS6_fr (.reg rF) (rNA rF dAr) d0 d0]; simp [S5,S4,S3,S2,S1,hReg.1]
   · rw [hS6_fr (.reg rJ) (rNA rJ dAr) d0 d0]; simp [S5,S4,S3,S2,S1,hReg.2.1]
   · rw [hS6_fr (.reg rA) (rNA rA dAr) d0 d0]; simp [S5,S4,S3,S2,S1,hjI,unL]; omega
   · rw [hS6_fr (.reg rB) (rNA rB dAr) d0 d0]; simp [S5,S4,S3,S2,unL,hU_le]
   · rw [hS6_fr (.reg rC) (rNA rC dAr) d0 d0]; simp [S5,S4,S3,unL,hV_le]
   · rw [hS6_fr (.reg rD) (rNA rD dAr) d0 d0]; simp [S5,S4,unL,hcu_le]
   · rw [hS6_fr (.reg rE) (rNA rE dAr) d0 d0]; simp [S5,unL,hcv_le]
  have hFr6 : ∀ k,compIdPreserved dAr k→ S6 k=S k:=by
   intro k hk
   rw [hS6_fr k hk.1 hk.2.1 hk.2.2.1]
   simp [S5,S4,S3,S2,S1,hk.2.1,hk.2.2.1,hk.2.2.2.2.2.1,hk.2.2.2.2.2.2.1,hk.2.2.2.2.2.2.2.1,hk.2.2.2.2.2.2.2.2.1,hk.2.2.2.2.2.2.2.2.2]
  have hS6_F : S6 (.reg rF)=S (.reg rF):=by
   rw [hS6_fr (.reg rF) (rNA rF dAr) d0 d0]; simp [S5,S4,S3,S2,S1]
  have hS6_J : S6 (.reg rJ)=un0 j.val:=by
   rw [hS6_fr (.reg rJ) (rNA rJ dAr) d0 d0]; simp [S5,S4,S3,S2,S1,hSJ]
  have hthen:=pS he3 (pS he4 (pS he5 (pS he6 (pS he7 he8))))
  have htot : t1+(1+(1+(t3+(t4+(t5+(t6+(t7+t8)))))))≤ 150*B*(B+1)+250*B+200:=by
   have:=hReg.2.2.1; have:=hReg.2.2.2.1; have:=hReg.2.2.2.2.1
   have:=hReg.2.2.2.2.2.1; have:=hReg.2.2.2.2.2.2
   have h150 : 150*(B*(B+1))=150*B*(B+1):=by ring
   omega
  exact ⟨t1+(1+(1+(t3+(t4+(t5+(t6+(t7+t8))))))),v8,S6,htot,hS6_D,hS6_F,hS6_J,hS6_8,hS6_9,hReg6,hFr6,pS he1 (pS he2 (cond_true hf1_true hthen))⟩
lemma exec_pCompId {dAr : Fin 8} (hdU : dAr≠aU) (hdV : dAr≠aV) (hdI : dAr≠aI)
 {n m : ℕ} {U V : Fin m→ ℕ} (hUV : ∀ i : Fin m,U i < n∧V i < n)
 (inI : Fin m→ Bool) (B : ℕ) (hBn : n≤ B) (hBm : m≤ B)
 (v : RS) (S : Bank→ List Sym)
 (hSN : S (.reg rN)=un0 n) (hSM : S (.reg rM)=un0 m)
 (hSU : S (aB aU)=aE (List.ofFn U))
 (hSV : S (aB aV)=aE (List.ofFn V))
 (hSI : S (aB aI)=aE (bLs inI))
 (hSD_len : (S (aB dAr)).length≤ B*(B+1))
 (hS8 : S (.arr 8)=[]) (hS9 : S (.arr 9)=[])
 (hReg : compRegsBounded S B) :
 ∃ (t : ℕ) (v' : RS) (S' : Bank→ List Sym),t≤ 160*(B+1) ^ 4+500*(B+1) ^ 3 ∧S' (aB dAr)=aE (List.ofFn (cId n U V inI)) ∧S' (.arr 8)=[]∧S' (.arr 9)=[] ∧compRegsBounded S' B ∧(∀ k,compIdPreserved dAr k→ S' k=S k) ∧PE (pCompId dAr) t (v,S) (v',S'):=by
 have hpres_U : compIdPreserved dAr (aB aU) :=
  ⟨fun h=>hdU (Fin.ext (Fin.mk.inj (Bank.arr.inj h))).symm,(aN8 aU),(aN9 aU),
   by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hpres_V : compIdPreserved dAr (aB aV) :=
  ⟨fun h=>hdV (Fin.ext (Fin.mk.inj (Bank.arr.inj h))).symm,(aN8 aV),(aN9 aV),
   by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hpres_I : compIdPreserved dAr (aB aI) :=
  ⟨fun h=>hdI (Fin.ext (Fin.mk.inj (Bank.arr.inj h))).symm,(aN8 aI),(aN9 aI),
   by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hpres_N : compIdPreserved dAr (.reg rN) :=
  ⟨rNA rN dAr,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hpres_M : compIdPreserved dAr (.reg rM) :=
  ⟨rNA rM dAr,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 obtain ⟨t1,v1,S1,ht1,hS1_D,hS1_F,hS1_8,hS1_9,hS1_fr,he1⟩ :=
  exec_pInitArrId dAr (by decide : rF≠rN) n v S hSN
 have hrange_eq : List.range n=List.ofFn (fun w : Fin n=>w.val):=by
  apply List.ext_getElem <;> simp
 have hcomp_lt : ∀ r (w : Fin n),(relaxPass n U V inI)^[r] (fun z : Fin n=>z.val) w < n:=by
  intro r w
  exact lt_of_le_of_lt (relaxPass_iter_le U V inI r (fun z : Fin n=>z.val) w) w.isLt
 let OuterInv : ℕ→ (Bank→ List Sym)→ Prop:=fun r Sr =>
  Sr (aB dAr)=aE (List.ofFn ((relaxPass n U V inI)^[r] (fun w : Fin n=>w.val))) ∧compRegsBounded Sr B ∧(∀ k,compIdPreserved dAr k→ Sr k=S k)
 let InnerStepB:=150*B*(B+1)+250*B+200
 let PassB:=B*(InnerStepB+30*B+25)+18*B+30
 have hS1_N : S1 (.reg rN)=un0 n:=by
  rw [hS1_fr (.reg rN) (rNA rN dAr) d0 d0 d0,hSN]
 have hOuterInit : OuterInv 0 (update (update (update S1
  (.reg rF) (un0 0)) (.arr 8) []) (.arr 9) []):=by
  refine ⟨?_,?_,?_⟩
  · simp [aN8 dAr,aN9 dAr,aNR dAr rF,hS1_D,hrange_eq]
  · refine ⟨by simp [un0],
     by simp [hS1_fr (.reg rJ) (rNA rJ dAr) d0 d0 d0,hReg.2.1],
     by simp [hS1_fr (.reg rA) (rNA rA dAr) d0 d0 d0,hReg.2.2.1],
     by simp [hS1_fr (.reg rB) (rNA rB dAr) d0 d0 d0,hReg.2.2.2.1],
     by simp [hS1_fr (.reg rC) (rNA rC dAr) d0 d0 d0,hReg.2.2.2.2.1],
     by simp [hS1_fr (.reg rD) (rNA rD dAr) d0 d0 d0,hReg.2.2.2.2.2.1],
     by simp [hS1_fr (.reg rE) (rNA rE dAr) d0 d0 d0,hReg.2.2.2.2.2.2]⟩
  · intro k hk
    simp [hk.2.1,hk.2.2.1,hk.2.2.2.1,hS1_fr k hk.1 hk.2.2.2.1 hk.2.1 hk.2.2.1]
 obtain ⟨t2,v2,S2,ht2,hOuterF,_,_,hS2_8,hS2_9,he2⟩ :=
  epFor (by decide : rF≠rN) (pFor rJ rM (pRelaxEdge dAr)) n PassB OuterInv v1 S1 hS1_N hOuterInit (by
   intro r hr vr Sr hInvR hri hrn hr8 hr9
   let c0:=(relaxPass n U V inI)^[r] (fun w : Fin n=>w.val)
   have hSr_M : Sr (.reg rM)=un0 m:=by rw [hInvR.2.2 _ hpres_M,hSM]
   let InnerInv : ℕ→ (Bank→ List Sym)→ Prop:=fun k Sk =>
    Sk (aB dAr)=aE (List.ofFn
     (((List.finRange m).take k).foldl (fun c i=>relaxEdge n U V inI i c) c0)) ∧
    Sk (.reg rF)=un0 r ∧compRegsBounded Sk B ∧(∀ k',compIdPreserved dAr k'→ Sk k'=S k')
   have hInnerInit : InnerInv 0 (update (update (update Sr
    (.reg rJ) (un0 0)) (.arr 8) []) (.arr 9) []):=by
    refine ⟨?_,by simp [hri],?_,?_⟩
    · simp [aN8 dAr,aN9 dAr,aNR dAr rJ,hInvR.1,c0]
    · refine ⟨by simp [hInvR.2.1.1],by simp [un0],
       by simp [hInvR.2.1.2.2.1],by simp [hInvR.2.1.2.2.2.1],by simp [hInvR.2.1.2.2.2.2.1],
       by simp [hInvR.2.1.2.2.2.2.2.1],by simp [hInvR.2.1.2.2.2.2.2.2]⟩
    · intro k' hk'; simp [hk'.2.1,hk'.2.2.1,hk'.2.2.2.2.1,hInvR.2.2 k' hk']
   obtain ⟨tp,vp,Sp,htp,hInnerF,_,_,hp8,hp9,hep⟩ :=
    epFor (by decide : rJ≠rM) (pRelaxEdge dAr) m InnerStepB InnerInv vr Sr hSr_M hInnerInit (by
     intro k hk vk Sk hInvK hki hkm hk8 hk9
     let cK:=((List.finRange m).take k).foldl (fun c i=>relaxEdge n U V inI i c) c0
     have hcK_lt : ∀ w : Fin n,cK w < n:=fun w =>
      lt_of_le_of_lt (foldl_relaxEdge_le U V inI _ c0 w) (hcomp_lt r w)
     obtain ⟨te,ve,Se,hte,hSe_D,hSe_F,hSe_J,hSe_8,hSe_9,hSe_Reg,hSe_fr,hee⟩ :=
      exec_pRelaxEdge hdU hdV hdI hUV inI cK hcK_lt ⟨k,hk⟩ B hBn hBm vk Sk
       (by rw [hInvK.2.2.2 _ hpres_U,hSU])
       (by rw [hInvK.2.2.2 _ hpres_V,hSV])
       (by rw [hInvK.2.2.2 _ hpres_I,hSI])
       hInvK.1 hki hk8 hk9 hInvK.2.2.1
     have htake_succ : (List.finRange m).take (k+1)=(List.finRange m).take k++[⟨k,hk⟩]:=by
      have hk_len : k < (List.finRange m).length:=by simp [hk]
      rw [List.take_succ_eq_append_getElem hk_len]
      simp
     have hfold_succ : (((List.finRange m).take (k+1)).foldl (fun c i=>relaxEdge n U V inI i c) c0) =
      relaxEdge n U V inI ⟨k,hk⟩ cK:=by
      rw [htake_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
     have hSe_Fr : Se (.reg rF)=un0 r:=hSe_F.trans hInvK.2.1
     refine ⟨te,ve,Se,hte,hSe_J,by rw [hSe_fr _ hpres_M,hInvK.2.2.2 _ hpres_M,hSM],hSe_8,hSe_9,?_,hee⟩
     refine ⟨?_,by simp [hSe_Fr],?_,fun k' hk'=>by simp [hk'.2.2.2.2.1,hSe_fr k' hk',hInvK.2.2.2 k' hk']⟩
     · simp [aNR dAr rJ,hSe_D,hfold_succ]
     · refine ⟨by simp [hSe_Reg.1],by simp [unL]; omega,
        by simp [hSe_Reg.2.2.1],by simp [hSe_Reg.2.2.2.1],by simp [hSe_Reg.2.2.2.2.1],
        by simp [hSe_Reg.2.2.2.2.2.1],by simp [hSe_Reg.2.2.2.2.2.2]⟩)
   have htake_all : (List.finRange m).take m=List.finRange m:=by
    rw [List.take_of_length_le (by simp)]
   have hpass_eq : (((List.finRange m).take m).foldl (fun c i=>relaxEdge n U V inI i c) c0) =
    (relaxPass n U V inI)^[r+1] (fun w : Fin n=>w.val):=by
    rw [htake_all,Function.iterate_succ_apply']; rfl
   rw [hr8,hr9] at htp
   simp only [length_nil] at htp
   have htp_le : tp≤ PassB:=by
    have:=hInvR.2.1.2.1
    have hmul : m*(InnerStepB+30*m+25)≤ B*(InnerStepB+30*B+25) :=
     Nat.mul_le_mul hBm (by omega)
    dsimp only [PassB]
    omega
   refine ⟨tp,vp,Sp,htp_le,hInnerF.2.1,by rw [hInnerF.2.2.2 _ hpres_N,hSN],hp8,hp9,?_,hep⟩
   refine ⟨?_,?_,fun k' hk'=>by simp [hk'.2.2.2.1,hInnerF.2.2.2 k' hk']⟩
   · simp [aNR dAr rF,hInnerF.1,hpass_eq]
   · refine ⟨by simp [unL]; omega,by simp [hInnerF.2.2.1.2.1],
      by simp [hInnerF.2.2.1.2.2.1],by simp [hInnerF.2.2.1.2.2.2.1],by simp [hInnerF.2.2.1.2.2.2.2.1],
      by simp [hInnerF.2.2.1.2.2.2.2.2.1],by simp [hInnerF.2.2.1.2.2.2.2.2.2]⟩)
 rw [hS8,hS9] at ht1
 rw [hS1_F,hS1_8,hS1_9] at ht2
 simp only [length_nil,unL] at ht1 ht2
 have htot : t1+t2≤ 160*(B+1) ^ 4+500*(B+1) ^ 3:=by
  have hF_le:=hReg.1
  have h1 : n*(8*n*(n+1)+39*n+45)≤ B*(8*B*(B+1)+39*B+45) :=
   Nat.mul_le_mul hBn (by
    have : n*(n+1)≤ B*(B+1):=Nat.mul_le_mul hBn (by omega)
    have : 8*(n*(n+1))=8*n*(n+1):=by ring
    have : 8*(B*(B+1))=8*B*(B+1):=by ring
    omega)
  have h2 : n*(PassB+30*n+25)≤ B*(PassB+30*B+25) :=
   Nat.mul_le_mul hBn (by omega)
  have h3 : B*(8*B*(B+1)+39*B+45)+15*B+3*(B*(B+1))+3*B+35 +(B*(PassB+30*B+25)+15*B+3*B+30)≤ 160*(B+1) ^ 4+500*(B+1) ^ 3:=by
   dsimp only [PassB,InnerStepB]
   have hpoly : 160*(B+1) ^ 4+500*(B+1) ^ 3 =
    160*B ^ 4+1140*B ^ 3+2460*B ^ 2+2140*B+660:=by ring
   have hlhs : B*(8*B*(B+1)+39*B+45)+15*B+3*(B*(B+1))+3*B+35 +(B*(B*(150*B*(B+1)+250*B+200+30*B+25)+18*B+30+30*B+25)+15*B+3*B+30) =
    150*B ^ 4+438*B ^ 3+323*B ^ 2+139*B+65:=by ring
   rw [hpoly,hlhs]
   have : 0≤ B ^ 4:=Nat.zero_le _
   have : 0≤ B ^ 3:=Nat.zero_le _
   have : 0≤ B ^ 2:=Nat.zero_le _
   omega
  omega
 exact ⟨t1+t2,v2,S2,htot,hOuterF.1,hS2_8,hS2_9,hOuterF.2.1,hOuterF.2.2,pS he1 he2⟩
def aRB (S : Bank→ List Sym) (B : ℕ) : Prop :=
 ∀ r : Fin 14,(S (.reg r)).length≤ B
lemma compRegsBounded_of_all {S : Bank→ List Sym} {B : ℕ} (h : aRB S B) :
 compRegsBounded S B :=
 ⟨h rF,h rJ,h rA,h rB,h rC,h rD,h rE⟩
def cSt (k : Bank) : Prop :=
 k≠aB aI∧k≠aB aCp∧k≠aB aCN ∧k≠aB aDs∧k≠aB aPr∧k≠.arr 8∧k≠.arr 9 ∧∀ r : Fin 14,r≠rN→ r≠rM→ k≠.reg r
lemma coreStatic_to_compIdPreserved {dAr : Fin 8} (hd : dAr=aCp∨dAr=aCN)
 {k : Bank} (hk : cSt k) : compIdPreserved dAr k:=by
 refine ⟨?_,hk.2.2.2.2.2.1,hk.2.2.2.2.2.2.1,hk.2.2.2.2.2.2.2 rF d0 d0,hk.2.2.2.2.2.2.2 rJ d0 d0,hk.2.2.2.2.2.2.2 rA d0 d0,hk.2.2.2.2.2.2.2 rB d0 d0,hk.2.2.2.2.2.2.2 rC d0 d0,hk.2.2.2.2.2.2.2 rD d0 d0,hk.2.2.2.2.2.2.2 rE d0 d0⟩
 rcases hd with rfl | rfl
 · exact hk.2.1
 · exact hk.2.2.1
def pBfsInitBody : MProg :=
 pGetArr aI rJ rA ^ pIsNonZero rA ^ cd (fun st=>st.f1)
  (pAppendArr aDs rH)
  (pGetArr aU rJ rB ^ pGetArr aV rJ rC ^ pGetArr aCp rB rD ^ pGetArr aCp rC rE ^ pCmpReg rD rE ^ cd (fun st=>st.f1)
   (pAppendArr aDs rH)
   (pAppendArr aDs rA))
def pBfsInit : MProg :=
 pCopyReg rM rH ^ pInc rH ^ pInitArrConst aPr rJ rM rM ^ pClear (aB aDs) ^ pFor rJ rM pBfsInitBody
lemma exec_pBfsInit {n m : ℕ} {U V : Fin m→ ℕ} (hUV : ∀ i : Fin m,U i < n∧V i < n)
 (inI : Fin m→ Bool) (comp : Fin n→ ℕ) (hcomp : ∀ w : Fin n,comp w < n)
 (hnm : n≤ m+1)
 (v : RS) (S : Bank→ List Sym)
 (_hSN : S (.reg rN)=un0 n) (hSM : S (.reg rM)=un0 m)
 (hSU : S (aB aU)=aE (List.ofFn U))
 (hSV : S (aB aV)=aE (List.ofFn V))
 (hSI : S (aB aI)=aE (bLs inI))
 (hSC : S (aB aCp)=aE (List.ofFn comp))
 (hSD_len : (S (aB aDs)).length≤ (m+1)*(m+2))
 (hSP_len : (S (aB aPr)).length≤ (m+1)*(m+2))
 (hS8 : S (.arr 8)=[]) (hS9 : S (.arr 9)=[])
 (hReg : aRB S (m+1)) :
 ∃ (t : ℕ) (v' : RS) (S' : Bank→ List Sym),t≤ 250*(m+2) ^ 3 ∧S' (aB aDs)=aE (List.ofFn (bfsInit n U V inI comp).1) ∧S' (aB aPr)=aE (List.ofFn (bfsInit n U V inI comp).2) ∧S' (.reg rH)=un0 (m+1) ∧S' (.arr 8)=[]∧S' (.arr 9)=[] ∧aRB S' (m+1) ∧(∀ k,k≠aB aDs→ k≠aB aPr→ k≠.arr 8→ k≠.arr 9 → k≠.reg rH→ k≠.reg rJ→ k≠.reg rA→ k≠.reg rB → k≠.reg rC→ k≠.reg rD→ k≠.reg rE→ S' k=S k) ∧PE pBfsInit t (v,S) (v',S'):=by
 let B:=m+1
 obtain ⟨t1,v1,ht1,_,_,he1⟩:=epCR (by decide : rM≠rH) m v S hSM
 let S1:=update (update S (.reg rH) (un0 m)) (.arr 9) []
 let S2:=update S1 (.reg rH) (un0 (m+1))
 have he2 : PE (pInc rH) 1 (v1,S1) (v1,S2):=epIn rH m v1 S1 (by simp [S1])
 have hS2_M : S2 (.reg rM)=un0 m:=by simp [S2,S1,hSM]
 obtain ⟨t3,v3,S3,ht3,hS3_P,hS3_J,hS3_8,hS3_9,hS3_fr,he3⟩ :=
  exec_pInitArrConst aPr (by decide : rJ≠rM) (by decide : rJ≠rM) m m v1 S2 hS2_M hS2_M
 obtain ⟨t4,v4,ht4,_,_,he4⟩:=epCl (aB aDs) v3 S3
 let S4:=update S3 (aB aDs) []
 have hS4_fr : ∀ k,k≠aB aDs→ k≠aB aPr→ k≠.arr 8→ k≠.arr 9 → k≠.reg rH→ k≠.reg rJ→ S4 k=S k:=by
  intro k hD hP h8 h9 hH hJ
  simp only [S4,uNe hD]
  rw [hS3_fr k hP hJ h8 h9]
  simp [S2,S1,hH,h9]
 have hS4_M : S4 (.reg rM)=un0 m:=by
  rw [hS4_fr (.reg rM) d0 d0 d0 d0 d0 d0,hSM]
 have hS4_H : S4 (.reg rH)=un0 (m+1):=by
  simp only [S4,uNe (show Bank.reg rH≠aB aDs by decide)]
  rw [hS3_fr (.reg rH) d0 d0 d0 d0]
  simp [S2]
 have hS4_P : S4 (aB aPr)=aE (List.replicate m m):=by
  simp [S4,show aB aPr≠aB aDs by decide,hS3_P]
 have hS4_reg : aRB S4 B:=by
  intro r
  by_cases hH : r=rH
  · subst hH; rw [hS4_H,unL]
  · by_cases hJ : r=rJ
    · subst hJ; simp [S4,show Bank.reg rJ≠aB aDs by decide,hS3_J,unL]; omega
    · rw [hS4_fr (.reg r) (rNA r aDs) (rNA r aPr)
       (reg_ne_arr r 8) (reg_ne_arr r 9)
       (fun h=>hH (Bank.reg.inj h)) (fun h=>hJ (Bank.reg.inj h))]
      exact hReg r
 have hlenI : (aE (bLs inI)).length≤ 2*B :=
  (arrEnc_boolList_length_le inI).trans (by omega)
 have hlenU : (aE (List.ofFn U)).length≤ B*(B+1) :=
  (arrEnc_ofFn_length_le U B fun i=>le_of_lt ((hUV i).1.trans_le hnm)).trans
   (nMR _ (by omega))
 have hlenV : (aE (List.ofFn V)).length≤ B*(B+1) :=
  (arrEnc_ofFn_length_le V B fun i=>le_of_lt ((hUV i).2.trans_le hnm)).trans
   (nMR _ (by omega))
 have hlenC : (aE (List.ofFn comp)).length≤ B*(B+1) :=
  (arrEnc_ofFn_length_le comp B fun w=>le_of_lt ((hcomp w).trans_le hnm)).trans
   (nMR _ hnm)
 let initDist:=(bfsInit n U V inI comp).1
 let Inv : ℕ→ (Bank→ List Sym)→ Prop:=fun k Sk =>
  Sk (aB aDs)=aE ((List.ofFn initDist).take k) ∧Sk (aB aPr)=aE (List.replicate m m) ∧Sk (.reg rH)=un0 (m+1) ∧aRB Sk B ∧(∀ j,j≠aB aDs→ j≠aB aPr→ j≠.arr 8→ j≠.arr 9 → j≠.reg rH→ j≠.reg rJ→ j≠.reg rA→ j≠.reg rB → j≠.reg rC→ j≠.reg rD→ j≠.reg rE→ Sk j=S j)
 have hInit : Inv 0 (update (update (update S4
  (.reg rJ) (un0 0)) (.arr 8) []) (.arr 9) []):=by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [S4,aN8 aDs,aN9 aDs,show aB aDs≠.reg rJ by decide,aE]
  · simp [aN8 aPr,aN9 aPr,show aB aPr≠.reg rJ by decide,hS4_P]
  · simp [hS4_H]
  · intro r; by_cases hr : r=rJ
    · subst hr; simp [un0]
    · simp [hr,hS4_reg r]
  · intro j hD hP h8 h9 hH hJ _ _ _ _ _
    simp [h8,h9,hJ,hS4_fr j hD hP h8 h9 hH hJ]
 let StepB:=150*B*(B+1)+200*B+200
 obtain ⟨t5,v5,S5,ht5,hInv5,_,_,hS5_8,hS5_9,he5⟩ :=
  epFor (by decide : rJ≠rM) pBfsInitBody m StepB Inv v4 S4 hS4_M hInit (by
   intro k hk vk Sk hInv hki hkm hk8 hk9
   let pref:=(List.ofFn initDist).take k
   have hlenPref : (aE pref).length≤ B*(B+1):=by
    have h1:=aELL pref B fun x hx=>by
     have hm:=List.mem_of_mem_take hx
     rw [List.mem_ofFn] at hm; rcases hm with ⟨e,rfl⟩
     unfold initDist bfsInit; dsimp only; split_ifs <;> omega
    have h2 : pref.length≤ B:=by simp [pref]; omega
    exact h1.trans (nMR _ h2)
   have hSk_I : Sk (aB aI)=aE (bLs inI):=by
    rw [hInv.2.2.2.2 (aB aI) d0 d0 (aN8 aI) (aN9 aI)
     d0 d0 d0 d0 d0 d0 d0,hSI]
   obtain ⟨ta,va,hta,_,_,hea⟩:=epGA aI (by decide : rJ≠rA)
    (bLs inI) k (by simp [bLs,hk]) vk Sk hSk_I hki
   let e : Fin m:=⟨k,hk⟩
   let Sa:=update (update (update Sk
    (.reg rA) (un0 (if inI e then 1 else 0))) (.arr 8) []) (.arr 9) []
   have hSa_eq : update (update (update Sk
    (.reg rA) (un0 ((bLs inI)[k]'(by simp [bLs,hk])))) (.arr 8) []) (.arr 9) []=Sa:=by
    simp only [Sa,bLs,List.getElem_ofFn,e]
   rw [hSa_eq] at hea
   obtain ⟨vb,hf1b,heb⟩:=epNZ rA (if inI e then 1 else 0) va Sa (by simp [Sa])
   have htake_succ : (List.ofFn initDist).take (k+1)=pref++[initDist e]:=by
    have hk_len : k < (List.ofFn initDist).length:=by simp [hk]
    rw [List.take_succ_eq_append_getElem hk_len]
    simp [pref,e]
   cases heI : inI e with
   | true =>
    have hinit_e : initDist e=m+1:=by
     unfold initDist bfsInit isSource; dsimp only
     simp [heI,(hUV e).1,(hUV e).2]
    have hSa_D : Sa (aB aDs)=aE pref:=by
     simp [Sa,aN8 aDs,aN9 aDs,show aB aDs≠.reg rA by decide,hInv.1,pref]
    have hSa_H : Sa (.reg rH)=un0 (m+1):=by simp [Sa,hInv.2.2.1]
    obtain ⟨tc,vc,htc,_,_,hec⟩:=epAA aDs rH pref (m+1) vb Sa hSa_D hSa_H
    let Sc:=update (update (update Sa
     (aB aDs) (aE (pref++[m+1]))) (.arr 8) []) (.arr 9) []
    rw [hk8,hk9] at hta
    have hSa8 : Sa (.arr 8)=[]:=by simp [Sa]
    have hSa9 : Sa (.arr 9)=[]:=by simp [Sa]
    rw [hSa8,hSa9] at htc
    simp only [length_nil,bLL] at hta htc
    refine ⟨ta+(1+(1+tc)),vc,Sc,?_,
     by simp [Sc,Sa,show Bank.reg rJ≠aB aDs by decide,hki],
     by simp [Sc,Sa,show Bank.reg rM≠aB aDs by decide,hkm],
     by simp [Sc],by simp [Sc],?_,pS hea (pS heb (pCT1 (by simp [hf1b,heI]) hec))⟩
    · have:=hInv.2.2.2.1 rA
      have h150 : 150*(B*(B+1))=150*B*(B+1):=by ring
      dsimp only [StepB]
      omega
    · refine ⟨by simp [Sc,aN8 aDs,aN9 aDs,show aB aDs≠.reg rJ by decide,htake_succ,hinit_e],
       by simp [Sc,Sa,aN8 aPr,aN9 aPr,show aB aPr≠aB aDs by decide,show aB aPr≠.reg rJ by decide,show aB aPr≠.reg rA by decide,hInv.2.1],
       by simp [Sc,Sa,show Bank.reg rH≠aB aDs by decide,hInv.2.2.1],?_,?_⟩
      · intro r
        by_cases hrJ : r=rJ
        · subst hrJ; simp [unL]; omega
        · by_cases hrA : r=rA
          · subst hrA; simp [Sc,Sa,show Bank.reg rA≠aB aDs by decide,heI,unL]; omega
          · simp [Sc,Sa,hrJ,hrA,rNA r aDs,hInv.2.2.2.1 r]
      · intro j hD hP h8 h9 hH hJ hA hB hC hD' hE
        simp [Sc,Sa,hD,h8,h9,hJ,hA,hInv.2.2.2.2 j hD hP h8 h9 hH hJ hA hB hC hD' hE]
   | false =>
    have hUe : U e < n:=(hUV e).1
    have hVe : V e < n:=(hUV e).2
    have hSa_U : Sa (aB aU)=aE (List.ofFn U):=by
     simp only [Sa,uNe (aN9 aU),uNe (aN8 aU),uNe (show aB aU≠.reg rA by decide)]
     rw [hInv.2.2.2.2 (aB aU) d0 d0 (aN8 aU) (aN9 aU)
      d0 d0 d0 d0 d0 d0 d0,hSU]
    have hSa_V : Sa (aB aV)=aE (List.ofFn V):=by
     simp only [Sa,uNe (aN9 aV),uNe (aN8 aV),uNe (show aB aV≠.reg rA by decide)]
     rw [hInv.2.2.2.2 (aB aV) d0 d0 (aN8 aV) (aN9 aV)
      d0 d0 d0 d0 d0 d0 d0,hSV]
    have hSa_C : Sa (aB aCp)=aE (List.ofFn comp):=by
     simp only [Sa,uNe (aN9 aCp),uNe (aN8 aCp),uNe (show aB aCp≠.reg rA by decide)]
     rw [hInv.2.2.2.2 (aB aCp) d0 d0 (aN8 aCp) (aN9 aCp)
      d0 d0 d0 d0 d0 d0 d0,hSC]
    obtain ⟨tu,vu,htu,_,_,heu⟩:=epGA aU (by decide : rJ≠rB)
     (List.ofFn U) k (by simp [hk]) vb Sa hSa_U (by simp [Sa,hki])
    let Sb1:=update (update (update Sa (.reg rB) (un0 (U e))) (.arr 8) []) (.arr 9) []
    have hSb1_eq : update (update (update Sa
     (.reg rB) (un0 ((List.ofFn U)[k]'(by simp [hk])))) (.arr 8) []) (.arr 9) []=Sb1:=by simp [Sb1,e]
    rw [hSb1_eq] at heu
    obtain ⟨tv,vv,htv,_,_,hev⟩:=epGA aV (by decide : rJ≠rC)
     (List.ofFn V) k (by simp [hk]) vu Sb1
     (by simp [Sb1,aN8 aV,aN9 aV,show aB aV≠.reg rB by decide,hSa_V])
     (by simp [Sb1,Sa,hki])
    let Sb2:=update (update (update Sb1 (.reg rC) (un0 (V e))) (.arr 8) []) (.arr 9) []
    have hSb2_eq : update (update (update Sb1
     (.reg rC) (un0 ((List.ofFn V)[k]'(by simp [hk])))) (.arr 8) []) (.arr 9) []=Sb2:=by simp [Sb2,e]
    rw [hSb2_eq] at hev
    have hSb2_C : Sb2 (aB aCp)=aE (List.ofFn comp):=by
     simp [Sb2,Sb1,aN8 aCp,aN9 aCp,show aB aCp≠.reg rC by decide,show aB aCp≠.reg rB by decide,hSa_C]
    obtain ⟨tc1,vc1,htc1,_,_,hec1⟩:=epGA aCp (by decide : rB≠rD)
     (List.ofFn comp) (U e) (by simp [hUe]) vv Sb2 hSb2_C (by simp [Sb2,Sb1])
    let cu:=comp ⟨U e,hUe⟩
    let Sb3:=update (update (update Sb2 (.reg rD) (un0 cu)) (.arr 8) []) (.arr 9) []
    have hSb3_eq : update (update (update Sb2
     (.reg rD) (un0 ((List.ofFn comp)[U e]'(by simp [hUe])))) (.arr 8) []) (.arr 9) []=Sb3:=by
     simp [Sb3,cu]
    rw [hSb3_eq] at hec1
    have hSb3_C : Sb3 (aB aCp)=aE (List.ofFn comp):=by
     simp [Sb3,aN8 aCp,aN9 aCp,show aB aCp≠.reg rD by decide,hSb2_C]
    obtain ⟨tc2,vc2,htc2,_,_,hec2⟩:=epGA aCp (by decide : rC≠rE)
     (List.ofFn comp) (V e) (by simp [hVe]) vc1 Sb3 hSb3_C (by simp [Sb3,Sb2])
    let cv:=comp ⟨V e,hVe⟩
    let Sb4:=update (update (update Sb3 (.reg rE) (un0 cv)) (.arr 8) []) (.arr 9) []
    have hSb4_eq : update (update (update Sb3
     (.reg rE) (un0 ((List.ofFn comp)[V e]'(by simp [hVe])))) (.arr 8) []) (.arr 9) []=Sb4:=by
     simp [Sb4,cv]
    rw [hSb4_eq] at hec2
    obtain ⟨tcmp,vcmp,htcmp,hf1cmp,_,hecmp⟩:=epCm (by decide : rD≠rE) cu cv vc2 Sb4
     (by simp [Sb4,Sb3]) (by simp [Sb4])
    have hSb4_89 : update (update Sb4 (.arr 8) []) (.arr 9) []=Sb4:=by
     funext j; by_cases h9 : j=.arr 9
     · subst h9; simp [Sb4]
     · by_cases h8 : j=.arr 8
       · subst h8; simp [Sb4,h9]
       · simp [h9,h8]
    rw [hSb4_89] at hecmp
    have hSb4_Dist : Sb4 (aB aDs)=aE pref:=by
     simp [Sb4,Sb3,Sb2,Sb1,Sa,aN8 aDs,aN9 aDs,show aB aDs≠.reg rE by decide,show aB aDs≠.reg rD by decide,show aB aDs≠.reg rC by decide,show aB aDs≠.reg rB by decide,show aB aDs≠.reg rA by decide,hInv.1,pref]
    have hSb4_H : Sb4 (.reg rH)=un0 (m+1):=by simp [Sb4,Sb3,Sb2,Sb1,Sa,hInv.2.2.1]
    have hSb4_A : Sb4 (.reg rA)=un0 0:=by simp [Sb4,Sb3,Sb2,Sb1,Sa,heI]
    have hSb4_8 : Sb4 (.arr 8)=[]:=by simp [Sb4]
    have hSb4_9 : Sb4 (.arr 9)=[]:=by simp [Sb4]
    have happ : ∃ (tapp : ℕ) (vapp : RS),tapp≤ 8*(aE pref).length+9*B+20 ∧PE (cd (fun st=>st.f1) (pAppendArr aDs rH) (pAppendArr aDs rA)) tapp (vcmp,Sb4)
     (vapp,update (update (update Sb4
      (aB aDs) (aE (pref++[initDist e]))) (.arr 8) []) (.arr 9) []):=by
     by_cases hceq : cu=cv
     · have hinit_e : initDist e=m+1:=by
        unfold initDist bfsInit isSource; dsimp only
        simp [heI,hUe,hVe,cu,cv] at hceq ⊢; exact hceq
       obtain ⟨tx,vx,htx,_,_,hex⟩:=epAA aDs rH pref (m+1) vcmp Sb4 hSb4_Dist hSb4_H
       rw [hSb4_8,hSb4_9] at htx; simp only [length_nil] at htx
       rw [← hinit_e] at hex
       exact ⟨1+tx,vx,by omega,pCT1 (by simp [hf1cmp,hceq]) hex⟩
     · have hinit_e : initDist e=0:=by
        unfold initDist bfsInit isSource; dsimp only
        simp [heI,hUe,hVe,cu,cv] at hceq ⊢; exact hceq
       obtain ⟨tx,vx,htx,_,_,hex⟩:=epAA aDs rA pref 0 vcmp Sb4 hSb4_Dist hSb4_A
       rw [hSb4_8,hSb4_9] at htx; simp only [length_nil] at htx
       rw [← hinit_e] at hex
       exact ⟨1+tx,vx,by omega,pCF1 (by simp [hf1cmp,hceq]) hex⟩
    obtain ⟨tapp,vapp,htapp,heapp⟩:=happ
    let Sfin:=update (update (update Sb4
     (aB aDs) (aE (pref++[initDist e]))) (.arr 8) []) (.arr 9) []
    have hSa8 : Sa (.arr 8)=[]:=by simp [Sa]
    have hSa9 : Sa (.arr 9)=[]:=by simp [Sa]
    have hSb18 : Sb1 (.arr 8)=[]:=by simp [Sb1]
    have hSb19 : Sb1 (.arr 9)=[]:=by simp [Sb1]
    have hSb28 : Sb2 (.arr 8)=[]:=by simp [Sb2]
    have hSb29 : Sb2 (.arr 9)=[]:=by simp [Sb2]
    have hSb38 : Sb3 (.arr 8)=[]:=by simp [Sb3]
    have hSb39 : Sb3 (.arr 9)=[]:=by simp [Sb3]
    have hSaB : Sa (.reg rB)=Sk (.reg rB):=by simp [Sa]
    have hSb1C : Sb1 (.reg rC)=Sk (.reg rC):=by simp [Sb1,Sa]
    have hSb2D : Sb2 (.reg rD)=Sk (.reg rD):=by simp [Sb2,Sb1,Sa]
    have hSb3E : Sb3 (.reg rE)=Sk (.reg rE):=by simp [Sb3,Sb2,Sb1,Sa]
    rw [hk8,hk9] at hta
    rw [hSaB,hSa8,hSa9] at htu
    rw [hSb1C,hSb18,hSb19] at htv
    rw [hSb2D,hSb28,hSb29] at htc1
    rw [hSb3E,hSb38,hSb39] at htc2
    rw [hSb4_8,hSb4_9] at htcmp
    simp only [length_nil,bLL,List.length_ofFn] at hta htu htv htc1 htc2 htcmp
    have helse:=pS heu (pS hev (pS hec1
     (pS hec2 (pS hecmp heapp))))
    have hcu_le : cu≤ B:=le_of_lt ((hcomp ⟨U e,hUe⟩).trans_le hnm)
    have hcv_le : cv≤ B:=le_of_lt ((hcomp ⟨V e,hVe⟩).trans_le hnm)
    have hUe_le : U e≤ B:=le_of_lt (hUe.trans_le hnm)
    have hVe_le : V e≤ B:=le_of_lt (hVe.trans_le hnm)
    have htot : ta+(1+(1+(tu+(tv+(tc1+(tc2+(tcmp+tapp)))))))≤ StepB:=by
     have:=hInv.2.2.2.1 rA; have:=hInv.2.2.2.1 rB; have:=hInv.2.2.2.1 rC
     have:=hInv.2.2.2.1 rD; have:=hInv.2.2.2.1 rE
     have h150 : 150*(B*(B+1))=150*B*(B+1):=by ring
     dsimp only [StepB]
     omega
    refine ⟨ta+(1+(1+(tu+(tv+(tc1+(tc2+(tcmp+tapp))))))),vapp,Sfin,htot,
     by simp [Sfin,Sb4,Sb3,Sb2,Sb1,Sa,show Bank.reg rJ≠aB aDs by decide,hki],
     by simp [Sfin,Sb4,Sb3,Sb2,Sb1,Sa,show Bank.reg rM≠aB aDs by decide,hkm],
     by simp [Sfin],by simp [Sfin],?_,pS hea (pS heb (pCF1 (by simp [hf1b,heI]) helse))⟩
    refine ⟨by simp [Sfin,aN8 aDs,aN9 aDs,show aB aDs≠.reg rJ by decide,htake_succ],
     by simp [Sfin,Sb4,Sb3,Sb2,Sb1,Sa,aN8 aPr,aN9 aPr,show aB aPr≠aB aDs by decide,show aB aPr≠.reg rJ by decide,show aB aPr≠.reg rE by decide,show aB aPr≠.reg rD by decide,show aB aPr≠.reg rC by decide,show aB aPr≠.reg rB by decide,show aB aPr≠.reg rA by decide,hInv.2.1],
     by simp [Sfin,Sb4,Sb3,Sb2,Sb1,Sa,show Bank.reg rH≠aB aDs by decide,hInv.2.2.1],?_,?_⟩
    · intro r
      by_cases hJ' : r=rJ
      · subst hJ'; simp [unL]; omega
      · by_cases hA' : r=rA
        · subst hA'; simp [Sfin,Sb4,Sb3,Sb2,Sb1,Sa,show Bank.reg rA≠aB aDs by decide,heI,un0]
        · by_cases hB' : r=rB
          · subst hB'; simp [Sfin,Sb4,Sb3,Sb2,Sb1,show Bank.reg rB≠aB aDs by decide,unL,hUe_le]
          · by_cases hC' : r=rC
            · subst hC'; simp [Sfin,Sb4,Sb3,Sb2,show Bank.reg rC≠aB aDs by decide,unL,hVe_le]
            · by_cases hD' : r=rD
              · subst hD'; simp [Sfin,Sb4,Sb3,show Bank.reg rD≠aB aDs by decide,unL,hcu_le]
              · by_cases hE' : r=rE
                · subst hE'; simp [Sfin,Sb4,show Bank.reg rE≠aB aDs by decide,unL,hcv_le]
                · simp [Sfin,Sb4,Sb3,Sb2,Sb1,Sa,hJ',hA',hB',hC',hD',hE',rNA r aDs,hInv.2.2.2.1 r]
    · intro j hD hP h8 h9 hH hJ hA hB hC hD' hE
      simp [Sfin,Sb4,Sb3,Sb2,Sb1,Sa,hD,h8,h9,hJ,hA,hB,hC,hD',hE,hInv.2.2.2.2 j hD hP h8 h9 hH hJ hA hB hC hD' hE])
 have htake_all : (List.ofFn initDist).take m=List.ofFn initDist:=by
  rw [List.take_of_length_le (by simp)]
 have hrep_par : List.replicate m m=List.ofFn (bfsInit n U V inI comp).2:=by
  apply List.ext_getElem <;> simp [bfsInit]
 have hS2_P : S2 (aB aPr)=S (aB aPr):=by
  simp [S2,S1,aN9 aPr,show aB aPr≠.reg rH by decide]
 have hS2_J : S2 (.reg rJ)=S (.reg rJ):=by simp [S2,S1]
 have hS2_8 : S2 (.arr 8)=[]:=by simp [S2,S1,hS8]
 have hS2_9 : S2 (.arr 9)=[]:=by simp [S2,S1]
 have hS3_Dist : S3 (aB aDs)=S (aB aDs):=by
  rw [hS3_fr (aB aDs) d0 d0 (aN8 aDs) (aN9 aDs)]
  simp [S2,S1,aN9 aDs,show aB aDs≠.reg rH by decide]
 have hS4_J : S4 (.reg rJ)=un0 m:=by simp [S4,show Bank.reg rJ≠aB aDs by decide,hS3_J]
 have hS4_8 : S4 (.arr 8)=[]:=by simp [S4,(aN8 aDs).symm,hS3_8]
 have hS4_9 : S4 (.arr 9)=[]:=by simp [S4,(aN9 aDs).symm,hS3_9]
 rw [hS9] at ht1
 rw [hS2_P,hS2_J,hS2_8,hS2_9] at ht3
 rw [hS3_Dist] at ht4
 rw [hS4_J,hS4_8,hS4_9] at ht5
 simp only [length_nil,unL] at ht1 ht3 ht4 ht5
 have htot : t1+(1+(t3+(t4+t5)))≤ 250*(m+2) ^ 3:=by
  have hH:=hReg rH; have hJ:=hReg rJ
  dsimp only [StepB,B] at ht1 ht3 ht4 ht5 hH hJ
  have hm12 : m+1+1=m+2:=by omega
  rw [hm12] at ht5
  have hpoly : m*(150*(m+1)*(m+2)+200*(m+1)+200+30*m+25) +m*(8*m*(m+1)+9*m+30*m+45) +6*((m+1)*(m+2))+50*m+120≤ 250*(m+2) ^ 3:=by
   have h1 : m*(150*(m+1)*(m+2)+200*(m+1)+200+30*m+25) +m*(8*m*(m+1)+9*m+30*m+45) +6*((m+1)*(m+2))+50*m+120=158*m ^ 3+733*m ^ 2+838*m+132:=by ring
   have h2 : 250*(m+2) ^ 3=250*m ^ 3+1500*m ^ 2+3000*m+2000:=by ring
   rw [h1,h2]
   have : 0≤ m ^ 3:=Nat.zero_le _; have : 0≤ m ^ 2:=Nat.zero_le _; omega
  omega
 refine ⟨t1+(1+(t3+(t4+t5))),v5,S5,htot,
  by rw [hInv5.1,htake_all],by rw [hInv5.2.1,hrep_par],hInv5.2.2.1,hS5_8,hS5_9,hInv5.2.2.2.1,hInv5.2.2.2.2,pS he1 (pS he2 (pS he3 (pS he4 he5)))⟩
def pBfsRelaxColorBody : MProg :=
 pGetArr aI rJ rA ^ pIsNonZero rA ^ cd (fun st=>st.f1) (
  pGetArr aC rJ rC ^ pCmpReg rB rC ^ cd (fun st=>st.f1) (
   pGetArr aDs rJ rD ^ pCmpReg rD rH ^ cd (fun st=>st.f1) (
    pSetArr aDs rJ rK ^ pSetArr aPr rJ rI
   ) pSk
  ) pSk
 ) pSk
def pBfsRelaxColor : MProg :=
 pGetArr aC rI rB ^ pFor rJ rM pBfsRelaxColorBody
def pBfsRelaxGraphicInner : MProg :=
 pGetArr aCN rB rD ^ pGetArr aCN rC rE ^ pCmpReg rD rE ^ cd (fun st=>st.f1) pSk (
  pGetArr aDs rJ rD ^ pCmpReg rD rH ^ cd (fun st=>st.f1) (
   pSetArr aDs rJ rK ^ pSetArr aPr rJ rI
  ) pSk
 )
def pBfsRelaxGraphicBody : MProg :=
 pGetArr aI rJ rA ^ pIsNonZero rA ^ cd (fun st=>st.f1) pSk (
  pGetArr aU rJ rB ^ pGetArr aV rJ rC ^ pGetArr aCp rB rD ^ pGetArr aCp rC rE ^ pCmpReg rD rE ^ cd (fun st=>st.f1) pBfsRelaxGraphicInner pSk
 )
def pBfsRelaxGraphic : MProg :=
 pSetZero rA ^ pSetArr aI rI rA ^ pCompId aCN ^ pSetZero rA ^ pInc rA ^ pSetArr aI rI rA ^ pFor rJ rM pBfsRelaxGraphicBody
def pBfsRelaxFrom : MProg :=
 pGetArr aDs rI rA ^ pCmpReg rA rG ^ cd (fun st=>st.f1) (
  pGetArr aI rI rA ^ pIsNonZero rA ^ cd (fun st=>st.f1) pBfsRelaxGraphic pBfsRelaxColor
 ) pSk
def pBfsLevel : MProg :=
 pCopyReg rG rK ^ pInc rK ^ pFor rI rM pBfsRelaxFrom
def pBfsRun : MProg :=
 pBfsInit ^ pFor rG rM pBfsLevel
lemma exec_pBfsRelaxColor {m : ℕ} {C : Fin m→ ℕ} (hC : ∀ i : Fin m,C i < m)
 (inI : Fin m→ Bool) (d : ℕ) (hd : d < m) (u : Fin m)
 (st : (Fin m→ ℕ) × (Fin m→ ℕ))
 (hst1 : ∀ x : Fin m,st.1 x≤ m+1) (hst2 : ∀ x : Fin m,st.2 x≤ m)
 (v : RS) (S : Bank→ List Sym)
 (hSM : S (.reg rM)=un0 m) (hSK : S (.reg rK)=un0 (d+1))
 (hSH : S (.reg rH)=un0 (m+1)) (hSI_reg : S (.reg rI)=un0 u.val)
 (hSC : S (aB aC)=aE (List.ofFn C))
 (hSInI : S (aB aI)=aE (bLs inI))
 (hSDist : S (aB aDs)=aE (List.ofFn st.1))
 (hSPar : S (aB aPr)=aE (List.ofFn st.2))
 (hS8 : S (.arr 8)=[]) (hS9 : S (.arr 9)=[])
 (hReg : aRB S (m+1)) :
 let st':=(List.finRange m).foldl (fun (s : (Fin m→ ℕ) × (Fin m→ ℕ)) a =>
  if inI a=true∧C u=C a∧s.1 a=m+1 then
   (fun x=>if x=a then d+1 else s.1 x,fun x=>if x=a then u.val else s.2 x)
  else s) st
 ∃ (t : ℕ) (v' : RS) (S' : Bank→ List Sym),t≤ 200*(m+2) ^ 4+800*(m+2) ^ 3 ∧S' (aB aDs)=aE (List.ofFn st'.1) ∧S' (aB aPr)=aE (List.ofFn st'.2) ∧S' (.arr 8)=[]∧S' (.arr 9)=[] ∧aRB S' (m+1) ∧(∀ j,j≠aB aDs→ j≠aB aPr→ j≠.arr 8→ j≠.arr 9 → j≠.reg rJ→ j≠.reg rA→ j≠.reg rB→ j≠.reg rC→ j≠.reg rD→ S' j=S j) ∧PE pBfsRelaxColor t (v,S) (v',S'):=by
 intro st'
 let B:=m+1
 have hlenI : (aE (bLs inI)).length≤ 2*B :=
  (arrEnc_boolList_length_le inI).trans (by omega)
 have hlenC : (aE (List.ofFn C)).length≤ B*(B+1) :=
  (arrEnc_ofFn_length_le C B fun i=>le_of_lt ((hC i).trans (Nat.lt_succ_self m))).trans
   (nMR _ (Nat.le_succ m))
 have hlenDist : ∀ (f : Fin m→ ℕ),(∀ x,f x≤ B)→ (aE (List.ofFn f)).length≤ B*(B+1) :=
  fun f hf=>(arrEnc_ofFn_length_le f B hf).trans (nMR _ (Nat.le_succ m))
 obtain ⟨t5,v5,ht5,_,_,he5⟩:=epGA aC (by decide : rI≠rB)
  (List.ofFn C) u.val (by simp) v S hSC hSI_reg
 let S3:=update (update (update S
  (.reg rB) (un0 (C u))) (.arr 8) []) (.arr 9) []
 have hS3_eq : update (update (update S
  (.reg rB) (un0 ((List.ofFn C)[u.val]'(by simp)))) (.arr 8) []) (.arr 9) []=S3:=by simp [S3]
 rw [hS3_eq] at he5
 let stepFn : (Fin m→ ℕ) × (Fin m→ ℕ)→ Fin m→ (Fin m→ ℕ) × (Fin m→ ℕ) :=
  fun s a=>if inI a=true∧C u=C a∧s.1 a=m+1 then
   (fun x=>if x=a then d+1 else s.1 x,fun x=>if x=a then u.val else s.2 x) else s
 have hstep_bnd : ∀ (L : List (Fin m)),
  let s:=L.foldl stepFn st
  (∀ x,s.1 x≤ B)∧(∀ x,s.2 x≤ m):=by
  intro L; induction L using List.reverseRecOn with
  | nil=>exact ⟨hst1,hst2⟩
  | append_singleton L a ih =>
   rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
   dsimp only [stepFn]; split_ifs
   · refine ⟨fun x=>by dsimp only; split_ifs <;> [omega; exact ih.1 x],
      fun x=>by dsimp only; split_ifs <;> [exact le_of_lt u.isLt; exact ih.2 x]⟩
   · exact ih
 let Inv : ℕ→ (Bank→ List Sym)→ Prop:=fun k Sk =>
  let sk:=((List.finRange m).take k).foldl stepFn st
  Sk (aB aDs)=aE (List.ofFn sk.1) ∧Sk (aB aPr)=aE (List.ofFn sk.2) ∧Sk (.reg rB)=un0 (C u) ∧aRB Sk B ∧(∀ j,j≠aB aDs→ j≠aB aPr→ j≠.arr 8→ j≠.arr 9 → j≠.reg rJ→ j≠.reg rA→ j≠.reg rB→ j≠.reg rC→ j≠.reg rD→ Sk j=S j)
 have hS3_M : S3 (.reg rM)=un0 m:=by simp [S3,hSM]
 have hInit : Inv 0 (update (update (update S3
  (.reg rJ) (un0 0)) (.arr 8) []) (.arr 9) []):=by
  refine ⟨by simp [S3,aN8 aDs,aN9 aDs,show aB aDs≠.reg rJ by decide,show aB aDs≠.reg rB by decide,hSDist],
   by simp [S3,aN8 aPr,aN9 aPr,show aB aPr≠.reg rJ by decide,show aB aPr≠.reg rB by decide,hSPar],
   by simp [S3],?_,?_⟩
  · intro r; by_cases hJ : r=rJ
    · subst hJ; simp [un0]
    · by_cases hB : r=rB
      · subst hB; simp [S3,unL]; exact le_of_lt ((hC u).trans (Nat.lt_succ_self m))
      · simp only [uNe (reg_ne_arr r 9),uNe (reg_ne_arr r 8),uNe (fun h=>hJ (Bank.reg.inj h)),S3,uNe (fun h=>hB (Bank.reg.inj h))]
        exact hReg r
  · intro j _ _ h8 h9 hJ _ hB _ _
    simp [S3,h8,h9,hJ,hB]
 let ColStepB:=140*B*(B+1)+200*B+200
 obtain ⟨t6,v6,S6,ht6,hInv6,_,_,hS6_8,hS6_9,he6⟩ :=
  epFor (by decide : rJ≠rM) pBfsRelaxColorBody m ColStepB Inv v5 S3 hS3_M hInit (by
   intro k hk vk Sk hInv hki hkm hk8 hk9
   let sk:=((List.finRange m).take k).foldl stepFn st
   let a : Fin m:=⟨k,hk⟩
   have hsk_bnd:=hstep_bnd ((List.finRange m).take k)
   have htake_succ : ((List.finRange m).take (k+1)).foldl stepFn st=stepFn sk a:=by
    have hk_len : k < (List.finRange m).length:=by simp [hk]
    rw [List.take_succ_eq_append_getElem hk_len,List.foldl_append,List.foldl_cons,List.foldl_nil]
    simp [sk,a]
   have hSk_I : Sk (aB aI)=aE (bLs inI):=by
    rw [hInv.2.2.2.2 _ d0 d0 (aN8 aI) (aN9 aI)
     d0 d0 d0 d0 d0,hSInI]
   obtain ⟨ta,va,hta,_,_,hea⟩:=epGA aI (by decide : rJ≠rA)
    (bLs inI) k (by simp [bLs,hk]) vk Sk hSk_I hki
   let Sa:=update (update (update Sk
    (.reg rA) (un0 (if inI a then 1 else 0))) (.arr 8) []) (.arr 9) []
   have hSa_eq : update (update (update Sk
    (.reg rA) (un0 ((bLs inI)[k]'(by simp [bLs,hk])))) (.arr 8) []) (.arr 9) []=Sa:=by
    simp only [Sa,bLs,List.getElem_ofFn,a]
   rw [hSa_eq] at hea
   obtain ⟨vb,hf1b,heb⟩:=epNZ rA (if inI a then 1 else 0) va Sa (by simp [Sa])
   rw [hk8,hk9] at hta; simp only [length_nil,bLL] at hta
   cases haI : inI a with
   | false =>
    have hstep_no : stepFn sk a=sk:=by dsimp only [stepFn]; simp [haI]
    refine ⟨ta+(1+(1+1)),vb,Sa,?_,by simp [Sa,hki],by simp [Sa,hkm],
     by simp [Sa],by simp [Sa],?_,pS hea (pS heb (pCF1 (by simp [hf1b,haI]) (Prog.Exec.skip (vb,Sa))))⟩
    · have:=hInv.2.2.2.1 rA; have h140 : 140*(B*(B+1))=140*B*(B+1):=by ring
      dsimp only [ColStepB]; omega
    · refine ⟨by rw [htake_succ,hstep_no]; simp [Sa,aN8 aDs,aN9 aDs,show aB aDs≠.reg rJ by decide,show aB aDs≠.reg rA by decide,hInv.1,sk],
       by rw [htake_succ,hstep_no]; simp [Sa,aN8 aPr,aN9 aPr,show aB aPr≠.reg rJ by decide,show aB aPr≠.reg rA by decide,hInv.2.1,sk],
       by simp [Sa,hInv.2.2.1],?_,?_⟩
      · intro r; by_cases hJ' : r=rJ
        · subst hJ'; simp [unL]; omega
        · by_cases hA' : r=rA
          · subst hA'; simp [Sa,haI,un0]
          · simp [Sa,hJ',hA',hInv.2.2.2.1 r]
      · intro j hD hP h8 h9 hJ hA hB hC' hD'
        simp [Sa,h8,h9,hJ,hA,hInv.2.2.2.2 j hD hP h8 h9 hJ hA hB hC' hD']
   | true =>
    have hSa_C : Sa (aB aC)=aE (List.ofFn C):=by
     simp only [Sa,uNe (aN9 aC),uNe (aN8 aC),uNe (show aB aC≠.reg rA by decide)]
     rw [hInv.2.2.2.2 _ d0 d0 (aN8 aC) (aN9 aC)
      d0 d0 d0 d0 d0,hSC]
    obtain ⟨tc,vc,htc,_,_,hec⟩:=epGA aC (by decide : rJ≠rC)
     (List.ofFn C) k (by simp [hk]) vb Sa hSa_C (by simp [Sa,hki])
    let Sc:=update (update (update Sa (.reg rC) (un0 (C a))) (.arr 8) []) (.arr 9) []
    have hSc_eq : update (update (update Sa
     (.reg rC) (un0 ((List.ofFn C)[k]'(by simp [hk])))) (.arr 8) []) (.arr 9) []=Sc:=by simp [Sc,a]
    rw [hSc_eq] at hec
    obtain ⟨tcmp1,vcmp1,htcmp1,hf1c1,_,hecmp1⟩:=epCm (by decide : rB≠rC) (C u) (C a) vc Sc
     (by simp [Sc,Sa,hInv.2.2.1]) (by simp [Sc])
    have hSc_89 : update (update Sc (.arr 8) []) (.arr 9) []=Sc:=by
     funext j; by_cases h9 : j=.arr 9
     · subst h9; simp [Sc]
     · by_cases h8 : j=.arr 8
       · subst h8; simp [Sc,h9]
       · simp [h9,h8]
    rw [hSc_89] at hecmp1
    have hSa_8 : Sa (.arr 8)=[]:=by simp [Sa]
    have hSa_9 : Sa (.arr 9)=[]:=by simp [Sa]
    have hSa_rC : Sa (.reg rC)=Sk (.reg rC):=by simp [Sa]
    have hSc_8 : Sc (.arr 8)=[]:=by simp [Sc]
    have hSc_9 : Sc (.arr 9)=[]:=by simp [Sc]
    rw [hSa_8,hSa_9,hSa_rC] at htc
    rw [hSc_8,hSc_9] at htcmp1
    simp only [length_nil,List.length_ofFn] at htc htcmp1
    have hCu_le : C u≤ B:=le_of_lt ((hC u).trans (Nat.lt_succ_self m))
    have hCa_le : C a≤ B:=le_of_lt ((hC a).trans (Nat.lt_succ_self m))
    by_cases hCeq : C u=C a
    · have hSc_Dist : Sc (aB aDs)=aE (List.ofFn sk.1):=by
       simp [Sc,Sa,aN8 aDs,aN9 aDs,show aB aDs≠.reg rC by decide,show aB aDs≠.reg rA by decide,hInv.1,sk]
      have hSc_Par : Sc (aB aPr)=aE (List.ofFn sk.2):=by
       simp [Sc,Sa,aN8 aPr,aN9 aPr,show aB aPr≠.reg rC by decide,show aB aPr≠.reg rA by decide,hInv.2.1,sk]
      obtain ⟨td1,vd1,htd1,_,_,hed1⟩:=epGA aDs (by decide : rJ≠rD)
       (List.ofFn sk.1) k (by simp [hk]) vcmp1 Sc hSc_Dist (by simp [Sc,Sa,hki])
      let Sd:=update (update (update Sc
       (.reg rD) (un0 (sk.1 a))) (.arr 8) []) (.arr 9) []
      have hSd_eq : update (update (update Sc
       (.reg rD) (un0 ((List.ofFn sk.1)[k]'(by simp [hk])))) (.arr 8) []) (.arr 9) []=Sd:=by
       simp [Sd,a]
      rw [hSd_eq] at hed1
      have hSd_H : Sd (.reg rH)=un0 (m+1):=by
       simp only [Sd,Sc,Sa,uNe (show Bank.reg rH≠.arr 9 by decide),uNe (show Bank.reg rH≠.arr 8 by decide),uNe (show Bank.reg rH≠.reg rD by decide),uNe (show Bank.reg rH≠.reg rC by decide),uNe (show Bank.reg rH≠.reg rA by decide)]
       rw [hInv.2.2.2.2 _ d0 d0 d0 d0
        d0 d0 d0 d0 d0,hSH]
      obtain ⟨tcmp2,vcmp2,htcmp2,hf1c2,_,hecmp2⟩:=epCm (by decide : rD≠rH) (sk.1 a) (m+1)
       vd1 Sd (by simp [Sd]) hSd_H
      have hSd_89 : update (update Sd (.arr 8) []) (.arr 9) []=Sd:=by
       funext j; by_cases h9 : j=.arr 9
       · subst h9; simp [Sd]
       · by_cases h8 : j=.arr 8
         · subst h8; simp [Sd,h9]
         · simp [h9,h8]
      rw [hSd_89] at hecmp2
      have hSc_rD : Sc (.reg rD)=Sk (.reg rD):=by simp [Sc,Sa]
      have hSd_8 : Sd (.arr 8)=[]:=by simp [Sd]
      have hSd_9 : Sd (.arr 9)=[]:=by simp [Sd]
      rw [hSc_rD,hSc_8,hSc_9] at htd1
      rw [hSd_8,hSd_9] at htcmp2
      simp only [length_nil,List.length_ofFn] at htd1 htcmp2
      by_cases hdist_inf : sk.1 a=m+1
      · have hSd_Dist : Sd (aB aDs)=aE (List.ofFn sk.1):=by
         simp [Sd,aN8 aDs,aN9 aDs,show aB aDs≠.reg rD by decide,hSc_Dist]
        have hSd_K : Sd (.reg rK)=un0 (d+1):=by
         simp only [Sd,Sc,Sa,uNe (show Bank.reg rK≠.arr 9 by decide),uNe (show Bank.reg rK≠.arr 8 by decide),uNe (show Bank.reg rK≠.reg rD by decide),uNe (show Bank.reg rK≠.reg rC by decide),uNe (show Bank.reg rK≠.reg rA by decide)]
         rw [hInv.2.2.2.2 _ d0 d0 d0 d0
          d0 d0 d0 d0 d0,hSK]
        obtain ⟨ts1,vs1,hts1,_,_,hes1⟩:=epSA aDs (by decide : rJ≠rK)
         (List.ofFn sk.1) k (d+1) (by simp [hk]) vcmp2 Sd hSd_Dist (by simp [Sd,Sc,Sa,hki]) hSd_K
        let Se1:=update (update (update Sd
         (aB aDs) (aE ((List.ofFn sk.1).set k (d+1)))) (.arr 8) []) (.arr 9) []
        have hSe1_Par : Se1 (aB aPr)=aE (List.ofFn sk.2):=by
         simp [Se1,Sd,aN8 aPr,aN9 aPr,show aB aPr≠aB aDs by decide,show aB aPr≠.reg rD by decide,hSc_Par]
        have hSe1_I : Se1 (.reg rI)=un0 u.val:=by
         simp only [Se1,Sd,Sc,Sa,uNe (show Bank.reg rI≠.arr 9 by decide),uNe (show Bank.reg rI≠.arr 8 by decide),uNe (show Bank.reg rI≠aB aDs by decide),uNe (show Bank.reg rI≠.reg rD by decide),uNe (show Bank.reg rI≠.reg rC by decide),uNe (show Bank.reg rI≠.reg rA by decide)]
         rw [hInv.2.2.2.2 _ d0 d0 d0 d0
          d0 d0 d0 d0 d0,hSI_reg]
        obtain ⟨ts2,vs2,hts2,_,_,hes2⟩:=epSA aPr (by decide : rJ≠rI)
         (List.ofFn sk.2) k u.val (by simp [hk]) vs1 Se1 hSe1_Par
         (by simp [Se1,Sd,Sc,Sa,show Bank.reg rJ≠aB aDs by decide,hki]) hSe1_I
        let Se2:=update (update (update Se1
         (aB aPr) (aE ((List.ofFn sk.2).set k u.val))) (.arr 8) []) (.arr 9) []
        have hSe1_8 : Se1 (.arr 8)=[]:=by simp [Se1]
        have hSe1_9 : Se1 (.arr 9)=[]:=by simp [Se1]
        rw [hSd_8,hSd_9] at hts1
        rw [hSe1_8,hSe1_9] at hts2
        simp only [length_nil,List.length_ofFn] at hts1 hts2
        have hstep_yes : stepFn sk a =
         (fun x=>if x=a then d+1 else sk.1 x,fun x=>if x=a then u.val else sk.2 x):=by
         dsimp only [stepFn]; simp [haI,hCeq,hdist_inf]
        have hlen_d : (aE (List.ofFn sk.1)).length≤ B*(B+1):=hlenDist sk.1 hsk_bnd.1
        have hlen_p : (aE (List.ofFn sk.2)).length≤ B*(B+1) :=
         hlenDist sk.2 fun x=>(hsk_bnd.2 x).trans (Nat.le_succ m)
        have htot_step : ta+(1+(1+(tc+(tcmp1+(1+(td1+(tcmp2+(1+(ts1+ts2)))))))))≤ ColStepB:=by
         have:=hInv.2.2.2.1 rA; have:=hInv.2.2.2.1 rC; have:=hInv.2.2.2.1 rD
         have:=hsk_bnd.1 a; have:=u.isLt
         have h140 : 140*(B*(B+1))=140*B*(B+1):=by ring
         dsimp only [ColStepB]; omega
        refine ⟨ta+(1+(1+(tc+(tcmp1+(1+(td1+(tcmp2+(1+(ts1+ts2))))))))),vs2,Se2,htot_step,
         by simp [Se2,Se1,Sd,Sc,Sa,show Bank.reg rJ≠aB aPr by decide,show Bank.reg rJ≠aB aDs by decide,hki],
         by simp [Se2,Se1,Sd,Sc,Sa,show Bank.reg rM≠aB aPr by decide,show Bank.reg rM≠aB aDs by decide,hkm],
         by simp [Se2],by simp [Se2],?_,pS hea (pS heb (pCT1 (by simp [hf1b,haI])
          (pS hec (pS hecmp1 (pCT1 (by simp [hf1c1,hCeq])
           (pS hed1 (pS hecmp2 (pCT1 (by simp [hf1c2,hdist_inf])
            (pS hes1 hes2)))))))))⟩
        refine ⟨?_,?_,
         by simp [Se2,Se1,Sd,Sc,Sa,show Bank.reg rB≠aB aPr by decide,show Bank.reg rB≠aB aDs by decide,hInv.2.2.1],?_,?_⟩
        · rw [htake_succ,hstep_yes]
          simp only [uNe (show aB aDs≠.reg rJ by decide),Se2,uNe (aN9 aDs),uNe (aN8 aDs),uNe (show aB aDs≠aB aPr by decide),Se1,uSf]
          exact congrArg aE (ofFn_set sk.1 a (d+1))
        · rw [htake_succ,hstep_yes]
          simp only [uNe (show aB aPr≠.reg rJ by decide),Se2,uNe (aN9 aPr),uNe (aN8 aPr),uSf]
          exact congrArg aE (ofFn_set sk.2 a u.val)
        · intro r
          by_cases hJ' : r=rJ
          · subst hJ'; simp [unL]; omega
          · by_cases hA' : r=rA
            · subst hA'; simp [Se2,Se1,Sd,Sc,Sa,show Bank.reg rA≠aB aPr by decide,show Bank.reg rA≠aB aDs by decide,haI,unL]; omega
            · by_cases hC' : r=rC
              · subst hC'; simp [Se2,Se1,Sd,Sc,show Bank.reg rC≠aB aPr by decide,show Bank.reg rC≠aB aDs by decide,unL,hCa_le]
              · by_cases hD' : r=rD
                · subst hD'; simp only [uNe (show Bank.reg rD≠.reg rJ by decide),Se2,Se1,Sd,uNe (show Bank.reg rD≠.arr 9 by decide),uNe (show Bank.reg rD≠.arr 8 by decide),uNe (show Bank.reg rD≠aB aPr by decide),uNe (show Bank.reg rD≠aB aDs by decide),uSf,unL]
                  exact hsk_bnd.1 a
                · simp [Se2,Se1,Sd,Sc,Sa,hJ',hA',hC',hD',rNA r aPr,rNA r aDs,hInv.2.2.2.1 r]
        · intro j hD hP h8 h9 hJ hA hB hC' hD'
          simp [Se2,Se1,Sd,Sc,Sa,hD,hP,h8,h9,hJ,hA,hC',hD',hInv.2.2.2.2 j hD hP h8 h9 hJ hA hB hC' hD']
      · have hstep_no : stepFn sk a=sk:=by dsimp only [stepFn]; simp [hdist_inf]
        have hlen_d : (aE (List.ofFn sk.1)).length≤ B*(B+1):=hlenDist sk.1 hsk_bnd.1
        have htot_step : ta+(1+(1+(tc+(tcmp1+(1+(td1+(tcmp2+(1+1))))))))≤ ColStepB:=by
         have:=hInv.2.2.2.1 rA; have:=hInv.2.2.2.1 rC; have:=hInv.2.2.2.1 rD
         have hsk1a : sk.1 a≤ B:=hsk_bnd.1 a
         have h140 : 140*(B*(B+1))=140*B*(B+1):=by ring
         dsimp only [ColStepB]; omega
        refine ⟨ta+(1+(1+(tc+(tcmp1+(1+(td1+(tcmp2+(1+1)))))))),vcmp2,Sd,htot_step,
         by simp [Sd,Sc,Sa,hki],by simp [Sd,Sc,Sa,hkm],
         by simp [Sd],by simp [Sd],?_,pS hea (pS heb (pCT1 (by simp [hf1b,haI])
          (pS hec (pS hecmp1 (pCT1 (by simp [hf1c1,hCeq])
           (pS hed1 (pS hecmp2 (pCF1 (by simp [hf1c2,hdist_inf])
            (Prog.Exec.skip (vcmp2,Sd))))))))))⟩
        refine ⟨by rw [htake_succ,hstep_no]; simp [Sd,aN8 aDs,aN9 aDs,show aB aDs≠.reg rJ by decide,show aB aDs≠.reg rD by decide,hSc_Dist],
         by rw [htake_succ,hstep_no]; simp [Sd,aN8 aPr,aN9 aPr,show aB aPr≠.reg rJ by decide,show aB aPr≠.reg rD by decide,hSc_Par],
         by simp [Sd,Sc,Sa,hInv.2.2.1],?_,?_⟩
        · intro r
          by_cases hJ' : r=rJ
          · subst hJ'; simp [unL]; omega
          · by_cases hA' : r=rA
            · subst hA'; simp [Sd,Sc,Sa,haI,unL]; omega
            · by_cases hC' : r=rC
              · subst hC'; simp [Sd,Sc,unL,hCa_le]
              · by_cases hD' : r=rD
                · subst hD'; simp only [uNe (show Bank.reg rD≠.reg rJ by decide),Sd,uNe (show Bank.reg rD≠.arr 9 by decide),uNe (show Bank.reg rD≠.arr 8 by decide),uSf,unL]
                  exact hsk_bnd.1 a
                · simp [Sd,Sc,Sa,hJ',hA',hC',hD',hInv.2.2.2.1 r]
        · intro j hD hP h8 h9 hJ hA hB hC' hD'
          simp [Sd,Sc,Sa,h8,h9,hJ,hA,hC',hD',hInv.2.2.2.2 j hD hP h8 h9 hJ hA hB hC' hD']
    · have hstep_no : stepFn sk a=sk:=by dsimp only [stepFn]; simp [hCeq]
      have htot_step : ta+(1+(1+(tc+(tcmp1+(1+1)))))≤ ColStepB:=by
       have:=hInv.2.2.2.1 rA; have:=hInv.2.2.2.1 rC
       have h140 : 140*(B*(B+1))=140*B*(B+1):=by ring
       dsimp only [ColStepB]; omega
      refine ⟨ta+(1+(1+(tc+(tcmp1+(1+1))))),vcmp1,Sc,htot_step,
       by simp [Sc,Sa,hki],by simp [Sc,Sa,hkm],
       by simp [Sc],by simp [Sc],?_,pS hea (pS heb (pCT1 (by simp [hf1b,haI])
        (pS hec (pS hecmp1 (pCF1 (by simp [hf1c1,hCeq])
         (Prog.Exec.skip (vcmp1,Sc)))))))⟩
      refine ⟨by rw [htake_succ,hstep_no]; simp [Sc,Sa,aN8 aDs,aN9 aDs,show aB aDs≠.reg rJ by decide,show aB aDs≠.reg rC by decide,show aB aDs≠.reg rA by decide,hInv.1,sk],
       by rw [htake_succ,hstep_no]; simp [Sc,Sa,aN8 aPr,aN9 aPr,show aB aPr≠.reg rJ by decide,show aB aPr≠.reg rC by decide,show aB aPr≠.reg rA by decide,hInv.2.1,sk],
       by simp [Sc,Sa,hInv.2.2.1],?_,?_⟩
      · intro r
        by_cases hJ' : r=rJ
        · subst hJ'; simp [unL]; omega
        · by_cases hA' : r=rA
          · subst hA'; simp [Sc,Sa,haI,unL]; omega
          · by_cases hC' : r=rC
            · subst hC'; simp [Sc,unL,hCa_le]
            · simp [Sc,Sa,hJ',hA',hC',hInv.2.2.2.1 r]
      · intro j hD hP h8 h9 hJ hA hB hC' hD'
        simp [Sc,Sa,h8,h9,hJ,hA,hC',hInv.2.2.2.2 j hD hP h8 h9 hJ hA hB hC' hD'])
 have htake_all : (List.finRange m).take m=List.finRange m:=List.take_of_length_le (by simp)
 have hS3_8 : S3 (.arr 8)=[]:=by simp [S3]
 have hS3_9 : S3 (.arr 9)=[]:=by simp [S3]
 have hS3_J : (S3 (.reg rJ)).length≤ B:=by
  simp only [S3,uNe (show Bank.reg rJ≠.arr 9 by decide),uNe (show Bank.reg rJ≠.arr 8 by decide),uNe (show Bank.reg rJ≠.reg rB by decide)]
  exact hReg rJ
 rw [hS8,hS9] at ht5; rw [hS3_8,hS3_9] at ht6
 simp only [length_nil,List.length_ofFn] at ht5 ht6
 have htot : t5+t6≤ 200*(m+2) ^ 4+800*(m+2) ^ 3:=by
  have hB_r:=hReg rB
  dsimp only [ColStepB,B] at ht5 ht6 hlenC hB_r hS3_J
  have hm12 : m+1+1=m+2:=by omega
  rw [hm12] at ht6 hlenC
  have hpoly : 18*((m+1)*(m+2))+10*m+3*(m+1)+25 +(m*(140*(m+1)*(m+2)+200*(m+1)+200+30*m+25)+15*m+3*(m+1)+30) ≤
   200*(m+2) ^ 4+800*(m+2) ^ 3:=by
   have h1 : 18*((m+1)*(m+2))+10*m+3*(m+1)+25 +(m*(140*(m+1)*(m+2)+200*(m+1)+200+30*m+25)+15*m+3*(m+1)+30) =
    140*m ^ 3+668*m ^ 2+790*m+97:=by ring
   have h2 : 200*(m+2) ^ 4+800*(m+2) ^ 3 =
    200*m ^ 4+2400*m ^ 3+9600*m ^ 2+16000*m+9600:=by ring
   rw [h1,h2]
   have : 0≤ m ^ 4:=Nat.zero_le _; have : 0≤ m ^ 3:=Nat.zero_le _; have : 0≤ m ^ 2:=Nat.zero_le _
   omega
  omega
 exact ⟨t5+t6,v6,S6,htot,
  by simpa [st',stepFn,htake_all] using hInv6.1,
  by simpa [st',stepFn,htake_all] using hInv6.2.1,hS6_8,hS6_9,hInv6.2.2.2.1,hInv6.2.2.2.2,pS he5 he6⟩
def bfsGrStep {n m : ℕ} (U V : Fin m→ ℕ) (inI : Fin m→ Bool)
 (comp compNo : Fin n→ ℕ) (d : ℕ) (u : Fin m)
 (s : (Fin m→ ℕ) × (Fin m→ ℕ)) (b : Fin m) : (Fin m→ ℕ) × (Fin m→ ℕ) :=
 if hU : U b < n then
  if hV : V b < n then
   if inI b=false∧comp ⟨U b,hU⟩=comp ⟨V b,hV⟩ ∧compNo ⟨U b,hU⟩≠compNo ⟨V b,hV⟩∧s.1 b=m+1 then
    (fun x=>if x=b then d+1 else s.1 x,fun x=>if x=b then u.val else s.2 x)
   else s
  else s
 else s
lemma exec_pBfsRelaxGraphicInner {n m : ℕ} {U V : Fin m→ ℕ}
 (hnm : n≤ m+1) (d : ℕ) (hd : d < m) (u b : Fin m)
 (hUb : U b < n) (hVb : V b < n)
 (compNo : Fin n→ ℕ) (hcompNo_lt : ∀ w : Fin n,compNo w < n)
 (sk : (Fin m→ ℕ) × (Fin m→ ℕ))
 (hsk1 : ∀ x : Fin m,sk.1 x≤ m+1) (hsk2 : ∀ x : Fin m,sk.2 x≤ m)
 (v : RS) (S : Bank→ List Sym)
 (hSJ : S (.reg rJ)=un0 b.val) (hSB : S (.reg rB)=un0 (U b)) (hSC : S (.reg rC)=un0 (V b))
 (hSK : S (.reg rK)=un0 (d+1)) (hSH : S (.reg rH)=un0 (m+1))
 (hSI : S (.reg rI)=un0 u.val)
 (hSCompNo : S (aB aCN)=aE (List.ofFn compNo))
 (hSDist : S (aB aDs)=aE (List.ofFn sk.1))
 (hSPar : S (aB aPr)=aE (List.ofFn sk.2))
 (h8 : S (.arr 8)=[]) (h9 : S (.arr 9)=[])
 (hReg : aRB S (m+1)) :
 let s' :=
  if compNo ⟨U b,hUb⟩≠compNo ⟨V b,hVb⟩∧sk.1 b=m+1 then
   (fun x=>if x=b then d+1 else sk.1 x,fun x=>if x=b then u.val else sk.2 x)
  else sk
 ∃ (t : ℕ) (v' : RS) (S' : Bank→ List Sym),t≤ 130*(m+1)*(m+2)+200*(m+1)+150 ∧S' (aB aDs)=aE (List.ofFn s'.1) ∧S' (aB aPr)=aE (List.ofFn s'.2) ∧S' (.arr 8)=[]∧S' (.arr 9)=[] ∧aRB S' (m+1) ∧(∀ j,j≠aB aDs→ j≠aB aPr→ j≠.arr 8→ j≠.arr 9 → j≠.reg rD→ j≠.reg rE→ S' j=S j) ∧PE pBfsRelaxGraphicInner t (v,S) (v',S'):=by
 intro s'
 have hlenCno : (aE (List.ofFn compNo)).length≤ (m+1)*(m+2) :=
  (arrEnc_ofFn_length_le compNo (m+1) fun w=>le_of_lt ((hcompNo_lt w).trans_le hnm)).trans
   (nMR _ hnm)
 have hlenD : (aE (List.ofFn sk.1)).length≤ (m+1)*(m+2) :=
  (arrEnc_ofFn_length_le sk.1 (m+1) hsk1).trans (nMR _ (Nat.le_succ m))
 have hlenP : (aE (List.ofFn sk.2)).length≤ (m+1)*(m+2) :=
  (arrEnc_ofFn_length_le sk.2 (m+1) fun x=>(hsk2 x).trans (Nat.le_succ m)).trans
   (nMR _ (Nat.le_succ m))
 have h130 : 130*((m+1)*(m+2))=130*(m+1)*(m+2):=by ring
 obtain ⟨tn1,vn1,htn1,_,_,hen1⟩:=epGA aCN (by decide : rB≠rD)
  (List.ofFn compNo) (U b) (by simp [hUb]) v S hSCompNo hSB
 let cnu:=compNo ⟨U b,hUb⟩
 let Sn1:=update (update (update S (.reg rD) (un0 cnu)) (.arr 8) []) (.arr 9) []
 have hSn1_eq : update (update (update S
  (.reg rD) (un0 ((List.ofFn compNo)[U b]'(by simp [hUb])))) (.arr 8) []) (.arr 9) []=Sn1:=by simp [Sn1,cnu]
 rw [hSn1_eq] at hen1
 have hSn1_Cno : Sn1 (aB aCN)=aE (List.ofFn compNo):=by
  simp [Sn1,aN8 aCN,aN9 aCN,show aB aCN≠.reg rD by decide,hSCompNo]
 obtain ⟨tn2,vn2,htn2,_,_,hen2⟩:=epGA aCN (by decide : rC≠rE)
  (List.ofFn compNo) (V b) (by simp [hVb]) vn1 Sn1 hSn1_Cno (by simp [Sn1,hSC])
 let cnv:=compNo ⟨V b,hVb⟩
 let Sn2:=update (update (update Sn1 (.reg rE) (un0 cnv)) (.arr 8) []) (.arr 9) []
 have hSn2_eq : update (update (update Sn1
  (.reg rE) (un0 ((List.ofFn compNo)[V b]'(by simp [hVb])))) (.arr 8) []) (.arr 9) []=Sn2:=by simp [Sn2,cnv]
 rw [hSn2_eq] at hen2
 obtain ⟨tcmp2,vcmp2,htcmp2,hf1c2,_,hecmp2⟩:=epCm (by decide : rD≠rE) cnu cnv vn2 Sn2
  (by simp [Sn2,Sn1]) (by simp [Sn2])
 have hSn2_89 : update (update Sn2 (.arr 8) []) (.arr 9) []=Sn2:=by
  funext j; by_cases h9' : j=.arr 9
  · subst h9'; simp [Sn2]
  · by_cases h8' : j=.arr 8
    · subst h8'; simp [Sn2,h9']
    · simp [h9',h8']
 rw [hSn2_89] at hecmp2
 have hSn1_8 : Sn1 (.arr 8)=[]:=by simp [Sn1]
 have hSn1_9 : Sn1 (.arr 9)=[]:=by simp [Sn1]
 have hSn2_8 : Sn2 (.arr 8)=[]:=by simp [Sn2]
 have hSn2_9 : Sn2 (.arr 9)=[]:=by simp [Sn2]
 have hSn1_rE : Sn1 (.reg rE)=S (.reg rE):=by simp [Sn1]
 rw [h8,h9] at htn1
 rw [hSn1_8,hSn1_9,hSn1_rE] at htn2
 rw [hSn2_8,hSn2_9] at htcmp2
 simp only [length_nil,List.length_ofFn] at htn1 htn2 htcmp2
 have hcnu_le : cnu≤ m+1:=le_of_lt ((hcompNo_lt ⟨U b,hUb⟩).trans_le hnm)
 have hcnv_le : cnv≤ m+1:=le_of_lt ((hcompNo_lt ⟨V b,hVb⟩).trans_le hnm)
 have hSn2_fr : ∀ j,j≠.arr 8→ j≠.arr 9→ j≠.reg rD→ j≠.reg rE→ Sn2 j=S j:=by
  intro j h8' h9' hD' hE'; simp [Sn2,Sn1,h8',h9',hD',hE']
 by_cases hcneq : cnu=cnv
 · have hstep_no : s'=sk:=by dsimp only [s']; rw [if_neg (fun h=>h.1 hcneq)]
   have htot : tn1+(tn2+(tcmp2+(1+1)))≤ 130*(m+1)*(m+2)+200*(m+1)+150:=by
    have:=hReg rD; have:=hReg rE; omega
   refine ⟨_,vcmp2,Sn2,htot,
    by rw [hstep_no,hSn2_fr _ (aN8 aDs) (aN9 aDs) d0 d0,hSDist],
    by rw [hstep_no,hSn2_fr _ (aN8 aPr) (aN9 aPr) d0 d0,hSPar],hSn2_8,hSn2_9,?_,fun j _ _=>hSn2_fr j,pS hen1 (pS hen2 (pS hecmp2
     (pCT1 (by simp [hf1c2,hcneq]) (Prog.Exec.skip (vcmp2,Sn2)))))⟩
   intro r; by_cases hD' : r=rD
   · subst hD'; simp [Sn2,Sn1,unL,hcnu_le]
   · by_cases hE' : r=rE
     · subst hE'; simp [Sn2,unL,hcnv_le]
     · simp [Sn2,Sn1,hD',hE',hReg r]
 · have hSn2_Dist : Sn2 (aB aDs)=aE (List.ofFn sk.1):=by
    rw [hSn2_fr _ (aN8 aDs) (aN9 aDs) d0 d0,hSDist]
   have hSn2_Par : Sn2 (aB aPr)=aE (List.ofFn sk.2):=by
    rw [hSn2_fr _ (aN8 aPr) (aN9 aPr) d0 d0,hSPar]
   have hSn2_J : Sn2 (.reg rJ)=un0 b.val:=by
    rw [hSn2_fr _ d0 d0 d0 d0,hSJ]
   obtain ⟨td1,vd1,htd1,_,_,hed1⟩:=epGA aDs (by decide : rJ≠rD)
    (List.ofFn sk.1) b.val (by simp) vcmp2 Sn2 hSn2_Dist hSn2_J
   let Sd:=update (update (update Sn2
    (.reg rD) (un0 (sk.1 b))) (.arr 8) []) (.arr 9) []
   have hSd_eq : update (update (update Sn2
    (.reg rD) (un0 ((List.ofFn sk.1)[b.val]'(by simp)))) (.arr 8) []) (.arr 9) []=Sd:=by simp [Sd]
   rw [hSd_eq] at hed1
   have hSd_fr : ∀ j,j≠.arr 8→ j≠.arr 9→ j≠.reg rD→ j≠.reg rE→ Sd j=S j:=by
    intro j h8' h9' hD' hE'
    simp only [Sd,uNe h9',uNe h8',uNe hD']
    exact hSn2_fr j h8' h9' hD' hE'
   have hSd_H : Sd (.reg rH)=un0 (m+1):=by
    rw [hSd_fr _ d0 d0 d0 d0,hSH]
   obtain ⟨tcmp3,vcmp3,htcmp3,hf1c3,_,hecmp3⟩:=epCm (by decide : rD≠rH) (sk.1 b) (m+1)
    vd1 Sd (by simp [Sd]) hSd_H
   have hSd_89 : update (update Sd (.arr 8) []) (.arr 9) []=Sd:=by
    funext j; by_cases h9' : j=.arr 9
    · subst h9'; simp [Sd]
    · by_cases h8' : j=.arr 8
      · subst h8'; simp [Sd,h9']
      · simp [h9',h8']
   rw [hSd_89] at hecmp3
   have hSn2_rD : Sn2 (.reg rD)=un0 cnu:=by simp [Sn2,Sn1]
   have hSd_8 : Sd (.arr 8)=[]:=by simp [Sd]
   have hSd_9 : Sd (.arr 9)=[]:=by simp [Sd]
   rw [hSn2_8,hSn2_9,hSn2_rD] at htd1
   rw [hSd_8,hSd_9] at htcmp3
   simp only [length_nil,List.length_ofFn,unL] at htd1 htcmp3
   by_cases hdist_inf : sk.1 b=m+1
   · have hSd_Dist : Sd (aB aDs)=aE (List.ofFn sk.1):=by
      rw [hSd_fr _ (aN8 aDs) (aN9 aDs) d0 d0,hSDist]
     have hSd_K : Sd (.reg rK)=un0 (d+1):=by
      rw [hSd_fr _ d0 d0 d0 d0,hSK]
     have hSd_J : Sd (.reg rJ)=un0 b.val:=by
      rw [hSd_fr _ d0 d0 d0 d0,hSJ]
     obtain ⟨ts1,vs1,hts1,_,_,hes1⟩:=epSA aDs (by decide : rJ≠rK)
      (List.ofFn sk.1) b.val (d+1) (by simp) vcmp3 Sd hSd_Dist hSd_J hSd_K
     let Se1:=update (update (update Sd
      (aB aDs) (aE ((List.ofFn sk.1).set b.val (d+1)))) (.arr 8) []) (.arr 9) []
     have hSe1_Par : Se1 (aB aPr)=aE (List.ofFn sk.2):=by
      simp only [Se1,uNe (aN9 aPr),uNe (aN8 aPr),uNe (show aB aPr≠aB aDs by decide)]
      rw [hSd_fr _ (aN8 aPr) (aN9 aPr) d0 d0,hSPar]
     have hSe1_I : Se1 (.reg rI)=un0 u.val:=by
      simp only [Se1,uNe (by decide : Bank.reg rI≠.arr 9),uNe (by decide : Bank.reg rI≠.arr 8),uNe (by decide : Bank.reg rI≠aB aDs)]
      rw [hSd_fr _ d0 d0 d0 d0,hSI]
     have hSe1_J : Se1 (.reg rJ)=un0 b.val:=by
      simp only [Se1,uNe (by decide : Bank.reg rJ≠.arr 9),uNe (by decide : Bank.reg rJ≠.arr 8),uNe (by decide : Bank.reg rJ≠aB aDs),hSd_J]
     obtain ⟨ts2,vs2,hts2,_,_,hes2⟩:=epSA aPr (by decide : rJ≠rI)
      (List.ofFn sk.2) b.val u.val (by simp) vs1 Se1 hSe1_Par hSe1_J hSe1_I
     let Se2:=update (update (update Se1
      (aB aPr) (aE ((List.ofFn sk.2).set b.val u.val))) (.arr 8) []) (.arr 9) []
     have hSe1_8 : Se1 (.arr 8)=[]:=by simp [Se1]
     have hSe1_9 : Se1 (.arr 9)=[]:=by simp [Se1]
     rw [hSd_8,hSd_9] at hts1
     rw [hSe1_8,hSe1_9] at hts2
     simp only [length_nil,List.length_ofFn] at hts1 hts2
     have hstep_yes : s' =
      (fun x=>if x=b then d+1 else sk.1 x,fun x=>if x=b then u.val else sk.2 x):=by
      dsimp only [s']; rw [if_pos ⟨hcneq,hdist_inf⟩]
     have htot : tn1+(tn2+(tcmp2+(1+(td1+(tcmp3+(1+(ts1+ts2))))))) ≤
      130*(m+1)*(m+2)+200*(m+1)+150:=by
      have:=hReg rD; have:=hReg rE; have:=hsk1 b; have:=u.isLt; omega
     refine ⟨_,vs2,Se2,htot,?_,?_,by simp [Se2],by simp [Se2],?_,?_,pS hen1 (pS hen2 (pS hecmp2
      (pCF1 (by simp [hf1c2,hcneq])
       (pS hed1 (pS hecmp3
        (pCT1 (by simp [hf1c3,hdist_inf])
         (pS hes1 hes2)))))))⟩
     · rw [hstep_yes]
       simp only [Se2,uNe (aN9 aDs),uNe (aN8 aDs),uNe (show aB aDs≠aB aPr by decide),Se1,uSf]
       exact congrArg aE (ofFn_set sk.1 b (d+1))
     · rw [hstep_yes]
       simp only [Se2,uNe (aN9 aPr),uNe (aN8 aPr),uSf]
       exact congrArg aE (ofFn_set sk.2 b u.val)
     · intro r; by_cases hD' : r=rD
       · subst hD'; simp only [Se2,Se1,Sd,uNe (reg_ne_arr rD 9),uNe (reg_ne_arr rD 8),uNe (rNA rD aPr),uNe (rNA rD aDs),uSf,unL]
         exact hsk1 b
       · by_cases hE' : r=rE
         · subst hE'; simp [Se2,Se1,Sd,Sn2,rNA rE aPr,rNA rE aDs,unL,hcnv_le]
         · simp [Se2,Se1,Sd,Sn2,Sn1,hD',hE',rNA r aPr,rNA r aDs,hReg r]
     · intro j hD hP h8' h9' hD' hE'
       simp only [Se2,Se1,uNe h9',uNe h8',uNe hP,uNe hD]
       exact hSd_fr j h8' h9' hD' hE'
   · have hstep_no : s'=sk:=by dsimp only [s']; rw [if_neg (fun h=>hdist_inf h.2)]
     have htot : tn1+(tn2+(tcmp2+(1+(td1+(tcmp3+(1+1)))))) ≤
      130*(m+1)*(m+2)+200*(m+1)+150:=by
      have:=hReg rD; have:=hReg rE; have:=hsk1 b; omega
     refine ⟨_,vcmp3,Sd,htot,
      by rw [hstep_no,hSd_fr _ (aN8 aDs) (aN9 aDs) d0 d0,hSDist],
      by rw [hstep_no,hSd_fr _ (aN8 aPr) (aN9 aPr) d0 d0,hSPar],hSd_8,hSd_9,?_,fun j _ _=>hSd_fr j,pS hen1 (pS hen2 (pS hecmp2
       (pCF1 (by simp [hf1c2,hcneq])
        (pS hed1 (pS hecmp3
         (pCF1 (by simp [hf1c3,hdist_inf])
          (Prog.Exec.skip (vcmp3,Sd))))))))⟩
     intro r; by_cases hD' : r=rD
     · subst hD'; simp only [Sd,uNe (reg_ne_arr rD 9),uNe (reg_ne_arr rD 8),uSf,unL]
       exact hsk1 b
     · by_cases hE' : r=rE
       · subst hE'; simp [Sd,Sn2,unL,hcnv_le]
       · simp [Sd,Sn2,Sn1,hD',hE',hReg r]
lemma exec_pBfsRelaxGraphicBody {n m : ℕ} {U V : Fin m→ ℕ}
 (hUV : ∀ i : Fin m,U i < n∧V i < n)
 (inI : Fin m→ Bool) (hnm : n≤ m+1)
 (d : ℕ) (hd : d < m) (u b : Fin m)
 (comp compNo : Fin n→ ℕ)
 (hcomp_lt : ∀ w : Fin n,comp w < n) (hcompNo_lt : ∀ w : Fin n,compNo w < n)
 (sk : (Fin m→ ℕ) × (Fin m→ ℕ))
 (hsk1 : ∀ x : Fin m,sk.1 x≤ m+1) (hsk2 : ∀ x : Fin m,sk.2 x≤ m)
 (vk : RS) (Sk : Bank→ List Sym)
 (hSJ : Sk (.reg rJ)=un0 b.val)
 (hSK : Sk (.reg rK)=un0 (d+1)) (hSH : Sk (.reg rH)=un0 (m+1))
 (hSI_reg : Sk (.reg rI)=un0 u.val)
 (hSU : Sk (aB aU)=aE (List.ofFn U))
 (hSV : Sk (aB aV)=aE (List.ofFn V))
 (hSInI : Sk (aB aI)=aE (bLs inI))
 (hSComp : Sk (aB aCp)=aE (List.ofFn comp))
 (hSCompNo : Sk (aB aCN)=aE (List.ofFn compNo))
 (hSDist : Sk (aB aDs)=aE (List.ofFn sk.1))
 (hSPar : Sk (aB aPr)=aE (List.ofFn sk.2))
 (hk8 : Sk (.arr 8)=[]) (hk9 : Sk (.arr 9)=[])
 (hReg : aRB Sk (m+1)) :
 let s':=bfsGrStep U V inI comp compNo d u sk b
 ∃ (t : ℕ) (v' : RS) (S' : Bank→ List Sym),t≤ 250*(m+1)*(m+2)+400*(m+1)+300 ∧S' (aB aDs)=aE (List.ofFn s'.1) ∧S' (aB aPr)=aE (List.ofFn s'.2) ∧S' (.arr 8)=[]∧S' (.arr 9)=[] ∧aRB S' (m+1) ∧(∀ j,j≠aB aDs→ j≠aB aPr→ j≠.arr 8→ j≠.arr 9 → j≠.reg rA→ j≠.reg rB→ j≠.reg rC→ j≠.reg rD→ j≠.reg rE→ S' j=Sk j) ∧PE pBfsRelaxGraphicBody t (vk,Sk) (v',S'):=by
 intro s'
 have hlenI : (aE (bLs inI)).length≤ 2*(m+1) :=
  (arrEnc_boolList_length_le inI).trans (by omega)
 have hlenU : (aE (List.ofFn U)).length≤ (m+1)*(m+2) :=
  (arrEnc_ofFn_length_le U (m+1) fun i=>le_of_lt ((hUV i).1.trans_le hnm)).trans
   (nMR _ (Nat.le_succ m))
 have hlenV : (aE (List.ofFn V)).length≤ (m+1)*(m+2) :=
  (arrEnc_ofFn_length_le V (m+1) fun i=>le_of_lt ((hUV i).2.trans_le hnm)).trans
   (nMR _ (Nat.le_succ m))
 have hlenC : (aE (List.ofFn comp)).length≤ (m+1)*(m+2) :=
  (arrEnc_ofFn_length_le comp (m+1) fun w=>le_of_lt ((hcomp_lt w).trans_le hnm)).trans
   (nMR _ hnm)
 have h120 : 120*((m+1)*(m+2))=120*(m+1)*(m+2):=by ring
 obtain ⟨ta,va,hta,_,_,hea⟩:=epGA aI (by decide : rJ≠rA)
  (bLs inI) b.val (by simp [bLs]) vk Sk hSInI hSJ
 let Sa:=update (update (update Sk
  (.reg rA) (un0 (if inI b then 1 else 0))) (.arr 8) []) (.arr 9) []
 have hSa_eq : update (update (update Sk
  (.reg rA) (un0 ((bLs inI)[b.val]'(by simp [bLs])))) (.arr 8) []) (.arr 9) []=Sa:=by
  simp only [Sa,bLs,List.getElem_ofFn,Fin.eta]
 rw [hSa_eq] at hea
 obtain ⟨vb,hf1b,heb⟩:=epNZ rA (if inI b then 1 else 0) va Sa (by simp [Sa])
 rw [hk8,hk9] at hta; simp only [length_nil,bLL] at hta
 cases hbI : inI b with
 | true =>
  have hstep_no : s'=sk:=by dsimp only [s',bfsGrStep]; simp [hbI,(hUV b).1,(hUV b).2]
  refine ⟨ta+(1+(1+1)),vb,Sa,?_,
   by rw [hstep_no]; simp [Sa,aN8 aDs,aN9 aDs,show aB aDs≠.reg rA by decide,hSDist],
   by rw [hstep_no]; simp [Sa,aN8 aPr,aN9 aPr,show aB aPr≠.reg rA by decide,hSPar],
   by simp [Sa],by simp [Sa],?_,?_,pS hea (pS heb (pCT1 (by simp [hf1b,hbI]) (Prog.Exec.skip (vb,Sa))))⟩
  · have:=hReg rA; omega
  · intro r; by_cases hA' : r=rA
    · subst hA'; simp [Sa,hbI,unL]
    · simp [Sa,hA',hReg r]
  · intro j _ _ h8 h9 hA _ _ _ _; simp [Sa,h8,h9,hA]
 | false =>
  have hUb : U b < n:=(hUV b).1
  have hVb : V b < n:=(hUV b).2
  have hSa_U : Sa (aB aU)=aE (List.ofFn U):=by
   simp [Sa,aN8 aU,aN9 aU,show aB aU≠.reg rA by decide,hSU]
  have hSa_V : Sa (aB aV)=aE (List.ofFn V):=by
   simp [Sa,aN8 aV,aN9 aV,show aB aV≠.reg rA by decide,hSV]
  have hSa_Comp : Sa (aB aCp)=aE (List.ofFn comp):=by
   simp [Sa,aN8 aCp,aN9 aCp,show aB aCp≠.reg rA by decide,hSComp]
  obtain ⟨tu,vu,htu,_,_,heu⟩:=epGA aU (by decide : rJ≠rB)
   (List.ofFn U) b.val (by simp) vb Sa hSa_U (by simp [Sa,hSJ])
  let Sb1:=update (update (update Sa (.reg rB) (un0 (U b))) (.arr 8) []) (.arr 9) []
  have hSb1_eq : update (update (update Sa
   (.reg rB) (un0 ((List.ofFn U)[b.val]'(by simp)))) (.arr 8) []) (.arr 9) []=Sb1:=by simp [Sb1]
  rw [hSb1_eq] at heu
  obtain ⟨tv,vv,htv,_,_,hev⟩:=epGA aV (by decide : rJ≠rC)
   (List.ofFn V) b.val (by simp) vu Sb1
   (by simp [Sb1,aN8 aV,aN9 aV,aNR aV rB,hSa_V])
   (by simp [Sb1,Sa,hSJ])
  let Sb2:=update (update (update Sb1 (.reg rC) (un0 (V b))) (.arr 8) []) (.arr 9) []
  have hSb2_eq : update (update (update Sb1
   (.reg rC) (un0 ((List.ofFn V)[b.val]'(by simp)))) (.arr 8) []) (.arr 9) []=Sb2:=by simp [Sb2]
  rw [hSb2_eq] at hev
  have hSb2_Comp : Sb2 (aB aCp)=aE (List.ofFn comp):=by
   simp [Sb2,Sb1,aN8 aCp,aN9 aCp,show aB aCp≠.reg rC by decide,show aB aCp≠.reg rB by decide,hSa_Comp]
  obtain ⟨tc1,vc1,htc1,_,_,hec1⟩:=epGA aCp (by decide : rB≠rD)
   (List.ofFn comp) (U b) (by simp [hUb]) vv Sb2 hSb2_Comp (by simp [Sb2,Sb1])
  let cu:=comp ⟨U b,hUb⟩
  let Sb3:=update (update (update Sb2 (.reg rD) (un0 cu)) (.arr 8) []) (.arr 9) []
  have hSb3_eq : update (update (update Sb2
   (.reg rD) (un0 ((List.ofFn comp)[U b]'(by simp [hUb])))) (.arr 8) []) (.arr 9) []=Sb3:=by simp [Sb3,cu]
  rw [hSb3_eq] at hec1
  have hSb3_Comp : Sb3 (aB aCp)=aE (List.ofFn comp):=by
   simp [Sb3,aN8 aCp,aN9 aCp,show aB aCp≠.reg rD by decide,hSb2_Comp]
  obtain ⟨tc2,vc2,htc2,_,_,hec2⟩:=epGA aCp (by decide : rC≠rE)
   (List.ofFn comp) (V b) (by simp [hVb]) vc1 Sb3 hSb3_Comp (by simp [Sb3,Sb2])
  let cv:=comp ⟨V b,hVb⟩
  let Sb4:=update (update (update Sb3 (.reg rE) (un0 cv)) (.arr 8) []) (.arr 9) []
  have hSb4_eq : update (update (update Sb3
   (.reg rE) (un0 ((List.ofFn comp)[V b]'(by simp [hVb])))) (.arr 8) []) (.arr 9) []=Sb4:=by simp [Sb4,cv]
  rw [hSb4_eq] at hec2
  obtain ⟨tcmp1,vcmp1,htcmp1,hf1c1,_,hecmp1⟩:=epCm (by decide : rD≠rE) cu cv vc2 Sb4
   (by simp [Sb4,Sb3]) (by simp [Sb4])
  have hSb4_89 : update (update Sb4 (.arr 8) []) (.arr 9) []=Sb4:=by
   funext j; by_cases h9 : j=.arr 9
   · subst h9; simp [Sb4]
   · by_cases h8 : j=.arr 8
     · subst h8; simp [Sb4,h9]
     · simp [h9,h8]
  rw [hSb4_89] at hecmp1
  have hSa_8 : Sa (.arr 8)=[]:=by simp [Sa]
  have hSa_9 : Sa (.arr 9)=[]:=by simp [Sa]
  have hSb1_8 : Sb1 (.arr 8)=[]:=by simp [Sb1]
  have hSb1_9 : Sb1 (.arr 9)=[]:=by simp [Sb1]
  have hSb2_8 : Sb2 (.arr 8)=[]:=by simp [Sb2]
  have hSb2_9 : Sb2 (.arr 9)=[]:=by simp [Sb2]
  have hSb3_8 : Sb3 (.arr 8)=[]:=by simp [Sb3]
  have hSb3_9 : Sb3 (.arr 9)=[]:=by simp [Sb3]
  have hSb4_8 : Sb4 (.arr 8)=[]:=by simp [Sb4]
  have hSb4_9 : Sb4 (.arr 9)=[]:=by simp [Sb4]
  have hSa_rB : Sa (.reg rB)=Sk (.reg rB):=by simp [Sa]
  have hSb1_rC : Sb1 (.reg rC)=Sk (.reg rC):=by simp [Sb1,Sa]
  have hSb2_rD : Sb2 (.reg rD)=Sk (.reg rD):=by simp [Sb2,Sb1,Sa]
  have hSb3_rE : Sb3 (.reg rE)=Sk (.reg rE):=by simp [Sb3,Sb2,Sb1,Sa]
  rw [hSa_8,hSa_9,hSa_rB] at htu
  rw [hSb1_8,hSb1_9,hSb1_rC] at htv
  rw [hSb2_8,hSb2_9,hSb2_rD] at htc1
  rw [hSb3_8,hSb3_9,hSb3_rE] at htc2
  rw [hSb4_8,hSb4_9] at htcmp1
  simp only [length_nil,List.length_ofFn] at htu htv htc1 htc2 htcmp1
  have hUb_le : U b≤ m+1:=le_of_lt (hUb.trans_le hnm)
  have hVb_le : V b≤ m+1:=le_of_lt (hVb.trans_le hnm)
  have hcu_le : cu≤ m+1:=le_of_lt ((hcomp_lt ⟨U b,hUb⟩).trans_le hnm)
  have hcv_le : cv≤ m+1:=le_of_lt ((hcomp_lt ⟨V b,hVb⟩).trans_le hnm)
  have hSb4_fr : ∀ j,j≠.arr 8→ j≠.arr 9 → j≠.reg rA→ j≠.reg rB→ j≠.reg rC→ j≠.reg rD→ j≠.reg rE→ Sb4 j=Sk j:=by
   intro j h8 h9 hA hB hC' hD' hE; simp [Sb4,Sb3,Sb2,Sb1,Sa,h8,h9,hA,hB,hC',hD',hE]
  have hSb4_Dist : Sb4 (aB aDs)=aE (List.ofFn sk.1):=by
   rw [hSb4_fr _ (aN8 aDs) (aN9 aDs) d0 d0 d0 d0 d0,hSDist]
  have hSb4_Par : Sb4 (aB aPr)=aE (List.ofFn sk.2):=by
   rw [hSb4_fr _ (aN8 aPr) (aN9 aPr) d0 d0 d0 d0 d0,hSPar]
  have hSb4_Cno : Sb4 (aB aCN)=aE (List.ofFn compNo):=by
   rw [hSb4_fr _ (aN8 aCN) (aN9 aCN) d0 d0 d0 d0 d0,hSCompNo]
  have hSb4_reg : aRB Sb4 (m+1):=by
   intro r
   by_cases hA' : r=rA
   · subst hA'; simp [Sb4,Sb3,Sb2,Sb1,Sa,hbI,un0]
   · by_cases hB' : r=rB
     · subst hB'; simp [Sb4,Sb3,Sb2,Sb1,unL,hUb_le]
     · by_cases hC' : r=rC
       · subst hC'; simp [Sb4,Sb3,Sb2,unL,hVb_le]
       · by_cases hD' : r=rD
         · subst hD'; simp [Sb4,Sb3,unL,hcu_le]
         · by_cases hE' : r=rE
           · subst hE'; simp [Sb4,unL,hcv_le]
           · rw [hSb4_fr (.reg r) (reg_ne_arr r 8) (reg_ne_arr r 9)
              (fun h=>hA' (Bank.reg.inj h)) (fun h=>hB' (Bank.reg.inj h))
              (fun h=>hC' (Bank.reg.inj h)) (fun h=>hD' (Bank.reg.inj h))
              (fun h=>hE' (Bank.reg.inj h))]; exact hReg r
  have h130 : 130*((m+1)*(m+2))=130*(m+1)*(m+2):=by ring
  have h250 : 250*((m+1)*(m+2))=250*(m+1)*(m+2):=by ring
  have hpre : ta+(1+(1+(tu+(tv+(tc1+(tc2+(tcmp1+1))))))) ≤
   120*(m+1)*(m+2)+200*(m+1)+145:=by
   have:=hReg rA; have:=hReg rB; have:=hReg rC; have:=hReg rD; have:=hReg rE; omega
  by_cases hceq : cu=cv
  · obtain ⟨tin,vin,Sin,htin,hSin_D,hSin_P,hSin_8,hSin_9,hSin_reg,hSin_fr,hein⟩ :=
     exec_pBfsRelaxGraphicInner hnm d hd u b hUb hVb compNo hcompNo_lt sk hsk1 hsk2 vcmp1 Sb4
      (by rw [hSb4_fr _ d0 d0 d0 d0 d0 d0 d0,hSJ])
      (by simp [Sb4,Sb3,Sb2,Sb1]) (by simp [Sb4,Sb3,Sb2])
      (by rw [hSb4_fr _ d0 d0 d0 d0 d0 d0 d0,hSK])
      (by rw [hSb4_fr _ d0 d0 d0 d0 d0 d0 d0,hSH])
      (by rw [hSb4_fr _ d0 d0 d0 d0 d0 d0 d0,hSI_reg])
      hSb4_Cno hSb4_Dist hSb4_Par hSb4_8 hSb4_9 hSb4_reg
    have hs'_eq : s' =
     if compNo ⟨U b,hUb⟩≠compNo ⟨V b,hVb⟩∧sk.1 b=m+1 then
      (fun x=>if x=b then d+1 else sk.1 x,fun x=>if x=b then u.val else sk.2 x)
     else sk:=by
     dsimp only [s',bfsGrStep]; rw [dif_pos hUb,dif_pos hVb]
     by_cases hcond : compNo ⟨U b,hUb⟩≠compNo ⟨V b,hVb⟩∧sk.1 b=m+1
     · rw [if_pos ⟨hbI,hceq,hcond.1,hcond.2⟩,if_pos hcond]
     · rw [if_neg (fun h=>hcond ⟨h.2.2.1,h.2.2.2⟩),if_neg hcond]
    refine ⟨ta+(1+(1+(tu+(tv+(tc1+(tc2+(tcmp1+(1+tin)))))))),vin,Sin,by omega,by rw [hs'_eq]; exact hSin_D,by rw [hs'_eq]; exact hSin_P,hSin_8,hSin_9,hSin_reg,?_,pS hea (pS heb (pCF1 (by simp [hf1b,hbI])
     (pS heu (pS hev (pS hec1 (pS hec2
      (pS hecmp1 (pCT1 (by simp [hf1c1,hceq]) hein))))))))⟩
    intro j hD hP h8 h9 hA hB hC' hD' hE
    rw [hSin_fr j hD hP h8 h9 hD' hE,hSb4_fr j h8 h9 hA hB hC' hD' hE]
  · have hstep_no : s'=sk:=by
     dsimp only [s',bfsGrStep]; rw [dif_pos hUb,dif_pos hVb,if_neg (fun h=>hceq h.2.1)]
    refine ⟨ta+(1+(1+(tu+(tv+(tc1+(tc2+(tcmp1+(1+1)))))))),vcmp1,Sb4,by omega,
     by rw [hstep_no]; exact hSb4_Dist,by rw [hstep_no]; exact hSb4_Par,hSb4_8,hSb4_9,hSb4_reg,fun j _ _=>hSb4_fr j,pS hea (pS heb (pCF1 (by simp [hf1b,hbI])
      (pS heu (pS hev (pS hec1 (pS hec2
       (pS hecmp1 (pCF1 (by simp [hf1c1,hceq])
        (Prog.Exec.skip (vcmp1,Sb4))))))))))⟩
lemma exec_pBfsRelaxGraphic {n m : ℕ} {U V : Fin m→ ℕ}
 (hUV : ∀ i : Fin m,U i < n∧V i < n)
 (inI : Fin m→ Bool) (hnm : n≤ m+1)
 (d : ℕ) (hd : d < m) (u : Fin m) (huI : inI u=true)
 (st : (Fin m→ ℕ) × (Fin m→ ℕ))
 (hst1 : ∀ x : Fin m,st.1 x≤ m+1) (hst2 : ∀ x : Fin m,st.2 x≤ m)
 (v : RS) (S : Bank→ List Sym)
 (hSN : S (.reg rN)=un0 n) (hSM : S (.reg rM)=un0 m)
 (hSK : S (.reg rK)=un0 (d+1)) (hSH : S (.reg rH)=un0 (m+1))
 (hSI_reg : S (.reg rI)=un0 u.val)
 (hSU : S (aB aU)=aE (List.ofFn U))
 (hSV : S (aB aV)=aE (List.ofFn V))
 (hSInI : S (aB aI)=aE (bLs inI))
 (hSComp : S (aB aCp)=aE (List.ofFn (cId n U V inI)))
 (hSCompNo_len : (S (aB aCN)).length≤ (m+1)*(m+2))
 (hSDist : S (aB aDs)=aE (List.ofFn st.1))
 (hSPar : S (aB aPr)=aE (List.ofFn st.2))
 (hS8 : S (.arr 8)=[]) (hS9 : S (.arr 9)=[])
 (hReg : aRB S (m+1)) :
 let comp:=cId n U V inI
 let compNo:=cId n U V (eraseEdge inI u)
 let st':=(List.finRange m).foldl (fun (s : (Fin m→ ℕ) × (Fin m→ ℕ)) b =>
  if hU : U b < n then
   if hV : V b < n then
    if inI b=false∧comp ⟨U b,hU⟩=comp ⟨V b,hV⟩ ∧compNo ⟨U b,hU⟩≠compNo ⟨V b,hV⟩∧s.1 b=m+1 then
     (fun x=>if x=b then d+1 else s.1 x,fun x=>if x=b then u.val else s.2 x)
    else s
   else s
  else s) st
 ∃ (t : ℕ) (v' : RS) (S' : Bank→ List Sym),t≤ 200*(m+2) ^ 4+800*(m+2) ^ 3 ∧S' (aB aDs)=aE (List.ofFn st'.1) ∧S' (aB aPr)=aE (List.ofFn st'.2) ∧S' (aB aI)=aE (bLs inI) ∧(S' (aB aCN)).length≤ (m+1)*(m+2) ∧S' (.arr 8)=[]∧S' (.arr 9)=[] ∧aRB S' (m+1) ∧(∀ j,j≠aB aI→ j≠aB aCN→ j≠aB aDs→ j≠aB aPr → j≠.arr 8→ j≠.arr 9→ j≠.reg rF→ j≠.reg rJ → j≠.reg rA→ j≠.reg rB→ j≠.reg rC→ j≠.reg rD→ j≠.reg rE→ S' j=S j) ∧PE pBfsRelaxGraphic t (v,S) (v',S'):=by
 intro comp compNo st'
 let B:=m+1
 have hcomp_lt : ∀ (I : Fin m→ Bool) (w : Fin n),cId n U V I w < n:=fun I w =>
  lt_of_le_of_lt (relaxPass_iter_le U V I n (fun z : Fin n=>z.val) w) w.isLt
 have hlenI : (aE (bLs inI)).length≤ 2*B :=
  (arrEnc_boolList_length_le inI).trans (by omega)
 have hlenComp : ∀ (I : Fin m→ Bool),(aE (List.ofFn (cId n U V I))).length≤ B*(B+1):=fun I =>
  (arrEnc_ofFn_length_le (cId n U V I) B fun w=>le_of_lt ((hcomp_lt I w).trans_le hnm)).trans
   (nMR _ hnm)
 let stepFn:=bfsGrStep U V inI comp compNo d u
 have hstep_bnd : ∀ (L : List (Fin m)),
  let s:=L.foldl stepFn st
  (∀ x,s.1 x≤ B)∧(∀ x,s.2 x≤ m):=by
  intro L; induction L using List.reverseRecOn with
  | nil=>exact ⟨hst1,hst2⟩
  | append_singleton L b ih =>
   rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
   dsimp only [stepFn,bfsGrStep]
   by_cases hU : U b < n
   · rw [dif_pos hU]
     by_cases hV : V b < n
     · rw [dif_pos hV]
       by_cases hc : inI b=false∧comp ⟨U b,hU⟩=comp ⟨V b,hV⟩ ∧compNo ⟨U b,hU⟩≠compNo ⟨V b,hV⟩∧(L.foldl stepFn st).1 b=m+1
       · rw [if_pos hc]
         exact ⟨fun x=>by dsimp only; split_ifs <;> [omega; exact ih.1 x],
          fun x=>by dsimp only; split_ifs <;> [exact le_of_lt u.isLt; exact ih.2 x]⟩
       · rw [if_neg hc]; exact ih
     · rw [dif_neg hV]; exact ih
   · rw [dif_neg hU]; exact ih
 obtain ⟨tz1,vz1,htz1,_,_,hez1⟩:=epSZ rA v S
 let Sz1:=update S (.reg rA) (un0 0)
 obtain ⟨tset1,vset1,htset1,_,_,heset1⟩:=epSA aI (by decide : rI≠rA)
  (bLs inI) u.val 0 (by simp [bLs]) vz1 Sz1
  (by simp [Sz1,show aB aI≠.reg rA by decide,hSInI])
  (by simp [Sz1,hSI_reg])
  (by simp [Sz1])
 let Sset1:=update (update (update Sz1
  (aB aI) (aE ((bLs inI).set u.val 0))) (.arr 8) []) (.arr 9) []
 have herase_list : (bLs inI).set u.val 0=bLs (eraseEdge inI u):=by
  have h1:=boolList_set inI u false
  simp only [Bool.false_eq_true,↓reduceIte] at h1
  exact h1
 have hSset1_I : Sset1 (aB aI)=aE (bLs (eraseEdge inI u)):=by
  simp [Sset1,aN8 aI,aN9 aI,herase_list]
 have hSset1_fr : ∀ k,k≠aB aI→ k≠.arr 8→ k≠.arr 9→ k≠.reg rA→ Sset1 k=S k:=by
  intro k hI h8 h9 hA; simp [Sset1,Sz1,hI,h8,h9,hA]
 have hSset1_reg : aRB Sset1 B:=by
  intro r; by_cases hr : r=rA
  · subst hr; simp [Sset1,Sz1,show Bank.reg rA≠aB aI by decide,un0]
  · rw [hSset1_fr (.reg r) (rNA r aI) (reg_ne_arr r 8) (reg_ne_arr r 9) (fun h=>hr (Bank.reg.inj h))]
    exact hReg r
 obtain ⟨tcno,vcno,Scno,htcno,hScno_C,hScno_8,hScno_9,hScno_Reg,hScno_fr,hecno⟩ :=
  exec_pCompId (dAr:=aCN) d0 d0 d0 hUV (eraseEdge inI u) B hnm (by omega)
   vset1 Sset1
   (by rw [hSset1_fr _ d0 d0 d0 d0,hSN])
   (by rw [hSset1_fr _ d0 d0 d0 d0,hSM])
   (by rw [hSset1_fr _ d0 (aN8 aU) (aN9 aU) d0,hSU])
   (by rw [hSset1_fr _ d0 (aN8 aV) (aN9 aV) d0,hSV])
   hSset1_I
   (by rw [hSset1_fr _ d0 (aN8 aCN) (aN9 aCN) d0]; exact hSCompNo_len)
   (by simp [Sset1]) (by simp [Sset1]) (compRegsBounded_of_all hSset1_reg)
 obtain ⟨tz2,vz2,htz2,_,_,hez2⟩:=epSZ rA vcno Scno
 let Sz2:=update Scno (.reg rA) (un0 0)
 let Sz3:=update Sz2 (.reg rA) (un0 1)
 have hez3 : PE (pInc rA) 1 (vz2,Sz2) (vz2,Sz3):=epIn rA 0 vz2 Sz2 (by simp [Sz2])
 have hpres_I : compIdPreserved aCN (aB aI) :=
  ⟨by decide,aN8 aI,aN9 aI,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 have hpres_rI : compIdPreserved aCN (.reg rI) :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
 obtain ⟨tset2,vset2,htset2,_,_,heset2⟩:=epSA aI (by decide : rI≠rA)
  (bLs (eraseEdge inI u)) u.val 1 (by simp [bLs]) vz2 Sz3
  (by simp [Sz3,Sz2,show aB aI≠.reg rA by decide,hScno_fr _ hpres_I,hSset1_I])
  (by simp [Sz3,Sz2,hScno_fr _ hpres_rI,hSset1_fr (.reg rI) d0 d0 d0 d0,hSI_reg])
  (by simp [Sz3])
 let Sset2:=update (update (update Sz3
  (aB aI) (aE ((bLs (eraseEdge inI u)).set u.val 1))) (.arr 8) []) (.arr 9) []
 have hrest_list : (bLs (eraseEdge inI u)).set u.val 1=bLs inI:=by
  have h1:=boolList_set (eraseEdge inI u) u true
  simp only [↓reduceIte] at h1
  rw [h1]; congr 1; funext x; unfold eraseEdge
  by_cases hxu : x=u
  · subst hxu; simp [huI]
  · simp [hxu]
 have hSset2_I : Sset2 (aB aI)=aE (bLs inI):=by
  simp [Sset2,aN8 aI,aN9 aI,hrest_list]
 have hSset2_Cno : Sset2 (aB aCN)=aE (List.ofFn compNo):=by
  simp [Sset2,Sz3,Sz2,aN8 aCN,aN9 aCN,show aB aCN≠aB aI by decide,show aB aCN≠.reg rA by decide,hScno_C,compNo]
 have hSset2_fr : ∀ k,k≠aB aI→ compIdPreserved aCN k→ Sset2 k=S k:=by
  intro k hI hk
  simp only [Sset2,Sz3,Sz2,uNe hk.2.2.1,uNe hk.2.1,uNe hI,uNe hk.2.2.2.2.2.1]
  rw [hScno_fr k hk,hSset1_fr k hI hk.2.1 hk.2.2.1 hk.2.2.2.2.2.1]
 have hSset2_reg : aRB Sset2 B:=by
  intro r
  by_cases hA : r=rA
  · subst hA; simp [Sset2,Sz3,show Bank.reg rA≠aB aI by decide,unL]; omega
  · by_cases hF : r=rF
    · subst hF; simp [Sset2,Sz3,Sz2,show Bank.reg rF≠aB aI by decide,hScno_Reg.1]
    · by_cases hJ : r=rJ
      · subst hJ; simp [Sset2,Sz3,Sz2,show Bank.reg rJ≠aB aI by decide,hScno_Reg.2.1]
      · by_cases hB : r=rB
        · subst hB; simp [Sset2,Sz3,Sz2,show Bank.reg rB≠aB aI by decide,hScno_Reg.2.2.2.1]
        · by_cases hC' : r=rC
          · subst hC'; simp [Sset2,Sz3,Sz2,show Bank.reg rC≠aB aI by decide,hScno_Reg.2.2.2.2.1]
          · by_cases hD : r=rD
            · subst hD; simp [Sset2,Sz3,Sz2,show Bank.reg rD≠aB aI by decide,hScno_Reg.2.2.2.2.2.1]
            · by_cases hE : r=rE
              · subst hE; simp [Sset2,Sz3,Sz2,show Bank.reg rE≠aB aI by decide,hScno_Reg.2.2.2.2.2.2]
              · have hpr : compIdPreserved aCN (.reg r) :=
                 ⟨rNA r aCN,reg_ne_arr r 8,reg_ne_arr r 9,
                  fun h=>hF (Bank.reg.inj h),fun h=>hJ (Bank.reg.inj h),
                  fun h=>hA (Bank.reg.inj h),fun h=>hB (Bank.reg.inj h),
                  fun h=>hC' (Bank.reg.inj h),fun h=>hD (Bank.reg.inj h),
                  fun h=>hE (Bank.reg.inj h)⟩
                rw [hSset2_fr (.reg r) (rNA r aI) hpr]; exact hReg r
 let Inv : ℕ→ (Bank→ List Sym)→ Prop:=fun k Sk =>
  let sk:=((List.finRange m).take k).foldl stepFn st
  Sk (aB aDs)=aE (List.ofFn sk.1) ∧Sk (aB aPr)=aE (List.ofFn sk.2) ∧Sk (aB aI)=aE (bLs inI) ∧Sk (aB aCN)=aE (List.ofFn compNo) ∧aRB Sk B ∧(∀ j,j≠aB aI→ j≠aB aCN→ j≠aB aDs→ j≠aB aPr → j≠.arr 8→ j≠.arr 9→ j≠.reg rF→ j≠.reg rJ → j≠.reg rA→ j≠.reg rB→ j≠.reg rC→ j≠.reg rD→ j≠.reg rE→ Sk j=S j)
 have hSset2_M : Sset2 (.reg rM)=un0 m:=by
  rw [hSset2_fr (.reg rM) d0
   ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,hSM]
 have hInit : Inv 0 (update (update (update Sset2
  (.reg rJ) (un0 0)) (.arr 8) []) (.arr 9) []):=by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp only [uNe (aN9 aDs),uNe (aN8 aDs),uNe (show aB aDs≠.reg rJ by decide)]
    rw [hSset2_fr (aB aDs) d0 ⟨by decide,aN8 aDs,aN9 aDs,
     by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,hSDist]; simp
  · simp only [uNe (aN9 aPr),uNe (aN8 aPr),uNe (show aB aPr≠.reg rJ by decide)]
    rw [hSset2_fr (aB aPr) d0 ⟨by decide,aN8 aPr,aN9 aPr,
     by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,hSPar]; simp
  · simp [aN8 aI,aN9 aI,show aB aI≠.reg rJ by decide,hSset2_I]
  · simp [aN8 aCN,aN9 aCN,show aB aCN≠.reg rJ by decide,hSset2_Cno]
  · intro r; by_cases hJ : r=rJ
    · subst hJ; simp [un0]
    · simp [hJ,hSset2_reg r]
  · intro j hI hCno hD hP h8 h9 hF hJ hA hB hC' hD' hE
    simp only [uNe h9,uNe h8,uNe hJ]
    exact hSset2_fr j hI ⟨hCno,h8,h9,hF,hJ,hA,hB,hC',hD',hE⟩
 let GrStepB:=250*B*(B+1)+400*B+300
 obtain ⟨t6,v6,S6,ht6,hInv6,_,_,hS6_8,hS6_9,he6⟩ :=
  epFor (by decide : rJ≠rM) pBfsRelaxGraphicBody m GrStepB Inv vset2 Sset2 hSset2_M hInit (by
   intro k hk vk Sk hInv hki hkm hk8 hk9
   let sk:=((List.finRange m).take k).foldl stepFn st
   let b : Fin m:=⟨k,hk⟩
   have hsk_bnd:=hstep_bnd ((List.finRange m).take k)
   have htake_succ : ((List.finRange m).take (k+1)).foldl stepFn st=stepFn sk b:=by
    have hk_len : k < (List.finRange m).length:=by simp [hk]
    rw [List.take_succ_eq_append_getElem hk_len,List.foldl_append,List.foldl_cons,List.foldl_nil]
    simp [sk,b]
   have hSk_fr:=hInv.2.2.2.2.2
   obtain ⟨tb,vb,Sb,htb,hSb_D,hSb_P,hSb_8,hSb_9,hSb_reg,hSb_fr,heb⟩ :=
    exec_pBfsRelaxGraphicBody hUV inI hnm d hd u b comp compNo (hcomp_lt inI) (hcomp_lt (eraseEdge inI u))
     sk hsk_bnd.1 hsk_bnd.2 vk Sk hki
     (by rw [hSk_fr _ d0 d0 d0 d0 d0 d0
      d0 d0 d0 d0 d0 d0 d0,hSK])
     (by rw [hSk_fr _ d0 d0 d0 d0 d0 d0
      d0 d0 d0 d0 d0 d0 d0,hSH])
     (by rw [hSk_fr _ d0 d0 d0 d0 d0 d0
      d0 d0 d0 d0 d0 d0 d0,hSI_reg])
     (by rw [hSk_fr _ d0 d0 d0 d0 (aN8 aU) (aN9 aU)
      d0 d0 d0 d0 d0 d0 d0,hSU])
     (by rw [hSk_fr _ d0 d0 d0 d0 (aN8 aV) (aN9 aV)
      d0 d0 d0 d0 d0 d0 d0,hSV])
     hInv.2.2.1
     (by rw [hSk_fr _ d0 d0 d0 d0 (aN8 aCp) (aN9 aCp)
      d0 d0 d0 d0 d0 d0 d0,hSComp])
     hInv.2.2.2.1 hInv.1 hInv.2.1 hk8 hk9 hInv.2.2.2.2.1
   refine ⟨tb,vb,Sb,htb,
    by rw [hSb_fr _ d0 d0 d0 d0 d0 d0 d0 d0 d0,hki],
    by rw [hSb_fr _ d0 d0 d0 d0 d0 d0 d0 d0 d0,hkm],hSb_8,hSb_9,?_,heb⟩
   refine ⟨by rw [htake_succ]; simp [aNR aDs rJ,hSb_D,stepFn],
    by rw [htake_succ]; simp [aNR aPr rJ,hSb_P,stepFn],
    by simp only [uNe (aNR aI rJ)]; rw [hSb_fr _ d0 d0 (aN8 aI) (aN9 aI)
     d0 d0 d0 d0 d0,hInv.2.2.1],
    by simp only [uNe (aNR aCN rJ)]; rw [hSb_fr _ d0 d0 (aN8 aCN) (aN9 aCN)
     d0 d0 d0 d0 d0,hInv.2.2.2.1],?_,?_⟩
   · intro r; by_cases hJ' : r=rJ
     · subst hJ'; simp [unL]; omega
     · simp only [uNe (fun h=>hJ' (Bank.reg.inj h))]; exact hSb_reg r
   · intro j hI hCno hD hP h8 h9 hF hJ hA hB hC' hD' hE
     simp only [uNe hJ]
     rw [hSb_fr j hD hP h8 h9 hA hB hC' hD' hE]
     exact hSk_fr j hI hCno hD hP h8 h9 hF hJ hA hB hC' hD' hE)
 have htake_all : (List.finRange m).take m=List.finRange m:=List.take_of_length_le (by simp)
 have hgr:=pS hez1 (pS heset1 (pS hecno
  (pS hez2 (pS hez3 (pS heset2 he6)))))
 have hSz1_8 : Sz1 (.arr 8)=[]:=by simp [Sz1,hS8]
 have hSz1_9 : Sz1 (.arr 9)=[]:=by simp [Sz1,hS9]
 have hSz3_8 : Sz3 (.arr 8)=[]:=by simp [Sz3,Sz2,hScno_8]
 have hSz3_9 : Sz3 (.arr 9)=[]:=by simp [Sz3,Sz2,hScno_9]
 have hSset2_8 : Sset2 (.arr 8)=[]:=by simp [Sset2]
 have hSset2_9 : Sset2 (.arr 9)=[]:=by simp [Sset2]
 rw [hSz1_8,hSz1_9] at htset1
 rw [hSz3_8,hSz3_9] at htset2
 rw [hSset2_8,hSset2_9] at ht6
 simp only [length_nil,bLL] at htset1 htset2 ht6
 have hlen_er:=arrEnc_boolList_length_le (eraseEdge inI u)
 have htot : tz1+(tset1+(tcno+(tz2+(1+(tset2+t6)))))≤ 200*(m+2) ^ 4+800*(m+2) ^ 3:=by
  have hA_r:=hReg rA; have hScnoA:=hScno_Reg.2.2.1; have hSset2J:=hSset2_reg rJ
  dsimp only [GrStepB,B] at htz1 htset1 htcno htz2 htset2 ht6 hlenI hlen_er hA_r hScnoA hSset2J
  have hm12 : m+1+1=m+2:=by omega
  rw [hm12] at htcno ht6
  have hpoly : 3*(m+1)+4+(32*(m+1)+10*m+28)+(160*(m+2) ^ 4+500*(m+2) ^ 3) +(3*(m+1)+4)+1+(32*m+10*m+9+28) +(m*(250*(m+1)*(m+2)+400*(m+1)+300+30*m+25)+15*m+3*(m+1)+30) ≤
   200*(m+2) ^ 4+800*(m+2) ^ 3:=by
   have h1 : 3*(m+1)+4+(32*(m+1)+10*m+28)+(160*(m+2) ^ 4+500*(m+2) ^ 3) +(3*(m+1)+4)+1+(32*m+10*m+9+28) +(m*(250*(m+1)*(m+2)+400*(m+1)+300+30*m+25)+15*m+3*(m+1)+30) =
    160*m ^ 4+2030*m ^ 3+8020*m ^ 2+12453*m+6705:=by ring
   have h2 : 200*(m+2) ^ 4+800*(m+2) ^ 3 =
    200*m ^ 4+2400*m ^ 3+9600*m ^ 2+16000*m+9600:=by ring
   rw [h1,h2]
   have : 0≤ m ^ 4:=Nat.zero_le _; have : 0≤ m ^ 3:=Nat.zero_le _; have : 0≤ m ^ 2:=Nat.zero_le _
   omega
  omega
 have hfold_eq : (List.finRange m).foldl stepFn st=st':=rfl
 exact ⟨tz1+(tset1+(tcno+(tz2+(1+(tset2+t6))))),v6,S6,htot,
  by rw [← hfold_eq,← htake_all]; exact hInv6.1,
  by rw [← hfold_eq,← htake_all]; exact hInv6.2.1,hInv6.2.2.1,by rw [hInv6.2.2.2.1]; exact hlenComp (eraseEdge inI u),hS6_8,hS6_9,hInv6.2.2.2.2.1,hInv6.2.2.2.2.2,hgr⟩
lemma exec_pBfsRelaxFrom {n m : ℕ} {U V C : Fin m→ ℕ}
 (hUV : ∀ i : Fin m,U i < n∧V i < n) (hC : ∀ i : Fin m,C i < m)
 (inI : Fin m→ Bool) (hnm : n≤ m+1)
 (d : ℕ) (hd : d < m) (u : Fin m)
 (st : (Fin m→ ℕ) × (Fin m→ ℕ))
 (hst1 : ∀ x : Fin m,st.1 x≤ m+1) (hst2 : ∀ x : Fin m,st.2 x≤ m)
 (v : RS) (S : Bank→ List Sym)
 (hSN : S (.reg rN)=un0 n) (hSM : S (.reg rM)=un0 m)
 (hSG : S (.reg rG)=un0 d) (hSK : S (.reg rK)=un0 (d+1))
 (hSH : S (.reg rH)=un0 (m+1)) (hSI_reg : S (.reg rI)=un0 u.val)
 (hSU : S (aB aU)=aE (List.ofFn U))
 (hSV : S (aB aV)=aE (List.ofFn V))
 (hSC : S (aB aC)=aE (List.ofFn C))
 (hSInI : S (aB aI)=aE (bLs inI))
 (hSComp : S (aB aCp)=aE (List.ofFn (cId n U V inI)))
 (hSCompNo_len : (S (aB aCN)).length≤ (m+1)*(m+2))
 (hSDist : S (aB aDs)=aE (List.ofFn st.1))
 (hSPar : S (aB aPr)=aE (List.ofFn st.2))
 (hS8 : S (.arr 8)=[]) (hS9 : S (.arr 9)=[])
 (hReg : aRB S (m+1)) :
 let st':=bfsRelaxFrom n U V C inI (cId n U V inI) d u st
 ∃ (t : ℕ) (v' : RS) (S' : Bank→ List Sym),t≤ 200*(m+2) ^ 4+900*(m+2) ^ 3 ∧S' (aB aDs)=aE (List.ofFn st'.1) ∧S' (aB aPr)=aE (List.ofFn st'.2) ∧S' (aB aI)=aE (bLs inI) ∧(S' (aB aCN)).length≤ (m+1)*(m+2) ∧S' (.reg rI)=un0 u.val∧S' (.reg rM)=un0 m ∧S' (.arr 8)=[]∧S' (.arr 9)=[] ∧aRB S' (m+1) ∧(∀ k,k≠aB aI→ k≠aB aCN→ k≠aB aDs→ k≠aB aPr → k≠.arr 8→ k≠.arr 9→ k≠.reg rF→ k≠.reg rJ → k≠.reg rA→ k≠.reg rB→ k≠.reg rC→ k≠.reg rD→ k≠.reg rE→ S' k=S k) ∧PE pBfsRelaxFrom t (v,S) (v',S'):=by
 intro st'
 let B:=m+1
 have hlenI : (aE (bLs inI)).length≤ 2*B :=
  (arrEnc_boolList_length_le inI).trans (by omega)
 have hlenDist : (aE (List.ofFn st.1)).length≤ B*(B+1) :=
  (arrEnc_ofFn_length_le st.1 B hst1).trans (nMR _ (Nat.le_succ m))
 obtain ⟨t1,v1,ht1,_,_,he1⟩:=epGA aDs (by decide : rI≠rA)
  (List.ofFn st.1) u.val (by simp) v S hSDist hSI_reg
 let S1:=update (update (update S
  (.reg rA) (un0 (st.1 u))) (.arr 8) []) (.arr 9) []
 have hS1_eq : update (update (update S
  (.reg rA) (un0 ((List.ofFn st.1)[u.val]'(by simp)))) (.arr 8) []) (.arr 9) []=S1:=by simp [S1]
 rw [hS1_eq] at he1
 obtain ⟨t2,v2,ht2,hf12,_,he2⟩:=epCm (by decide : rA≠rG) (st.1 u) d v1 S1
  (by simp [S1]) (by simp [S1,hSG])
 have hS1_89 : update (update S1 (.arr 8) []) (.arr 9) []=S1:=by
  funext j; by_cases h9 : j=.arr 9
  · subst h9; simp [S1]
  · by_cases h8 : j=.arr 8
    · subst h8; simp [S1,h9]
    · simp [h9,h8]
 rw [hS1_89] at he2
 rw [hS8,hS9] at ht1
 have hS1_8 : S1 (.arr 8)=[]:=by simp [S1]
 have hS1_9 : S1 (.arr 9)=[]:=by simp [S1]
 rw [hS1_8,hS1_9] at ht2
 simp only [length_nil,List.length_ofFn] at ht1 ht2
 have hS1_reg : aRB S1 B:=by
  intro r; by_cases hr : r=rA
  · subst hr; simp only [S1,uNe (show Bank.reg rA≠.arr 9 by decide),uNe (show Bank.reg rA≠.arr 8 by decide),uSf,unL]
    exact hst1 u
  · simp only [S1,uNe (reg_ne_arr r 9),uNe (reg_ne_arr r 8),uNe (fun h=>hr (Bank.reg.inj h))]
    exact hReg r
 by_cases hdu : st.1 u=d
 · have hf12t : v2.f1=true:=by simp [hf12,hdu]
   have hS1_I : S1 (aB aI)=aE (bLs inI):=by
    simp [S1,aN8 aI,aN9 aI,show aB aI≠.reg rA by decide,hSInI]
   obtain ⟨t3,v3,ht3,_,_,he3⟩:=epGA aI (by decide : rI≠rA)
    (bLs inI) u.val (by simp [bLs]) v2 S1 hS1_I (by simp [S1,hSI_reg])
   let S2:=update (update (update S1
    (.reg rA) (un0 (if inI u then 1 else 0))) (.arr 8) []) (.arr 9) []
   have hS2_eq : update (update (update S1
    (.reg rA) (un0 ((bLs inI)[u.val]'(by simp [bLs])))) (.arr 8) []) (.arr 9) []=S2:=by
    simp only [S2,bLs,List.getElem_ofFn]
   rw [hS2_eq] at he3
   obtain ⟨v4,hf14,he4⟩:=epNZ rA (if inI u then 1 else 0) v3 S2 (by simp [S2])
   have hS2_fr : ∀ k,k≠.arr 8→ k≠.arr 9→ k≠.reg rA→ S2 k=S k:=by
    intro k h8 h9 hA; simp [S2,S1,h8,h9,hA]
   have hS2_reg : aRB S2 B:=by
    intro r; by_cases hr : r=rA
    · subst hr; simp only [S2,uNe (show Bank.reg rA≠.arr 9 by decide),uNe (show Bank.reg rA≠.arr 8 by decide),uSf,unL]
      dsimp only [B]; split_ifs <;> omega
    · simp [S2,hr,hS1_reg r]
   rw [hS1_8,hS1_9] at ht3; simp only [length_nil,bLL] at ht3
   have hpre_t : t1+t2+t3+10≤ 100*(m+2) ^ 3:=by
    have hA0:=hReg rA; have hA1:=hS1_reg rA; have hu1:=hst1 u
    dsimp only [B] at ht1 ht2 ht3 hlenDist hlenI hA0 hA1
    have hm12 : m+1+1=m+2:=by omega
    rw [hm12] at hlenDist
    have hpoly : 18*((m+1)*(m+2))+10*m+3*(m+1)+25 +(15*(m+1+m)+20)+(36*(m+1)+10*m+3*(m+1)+25)+10≤ 100*(m+2) ^ 3:=by
     have h1 : 18*((m+1)*(m+2))+10*m+3*(m+1)+25 +(15*(m+1+m)+20)+(36*(m+1)+10*m+3*(m+1)+25)+10 =
      18*m ^ 2+146*m+173:=by ring
     have h2 : 100*(m+2) ^ 3=100*m ^ 3+600*m ^ 2+1200*m+800:=by ring
     rw [h1,h2]
     have : 0≤ m ^ 3:=Nat.zero_le _; have : 0≤ m ^ 2:=Nat.zero_le _; omega
    omega
   cases huI : inI u with
   | false =>
    have hf14f : v4.f1=false:=by simp [hf14,huI]
    obtain ⟨tc,vc,Sc,htc,hSc_D,hSc_P,hSc_8,hSc_9,hSc_reg,hSc_fr,hec⟩ :=
     exec_pBfsRelaxColor hC inI d hd u st hst1 hst2 v4 S2
      (by rw [hS2_fr _ d0 d0 d0,hSM])
      (by rw [hS2_fr _ d0 d0 d0,hSK])
      (by rw [hS2_fr _ d0 d0 d0,hSH])
      (by rw [hS2_fr _ d0 d0 d0,hSI_reg])
      (by rw [hS2_fr _ (aN8 aC) (aN9 aC) d0,hSC])
      (by rw [hS2_fr _ (aN8 aI) (aN9 aI) d0,hSInI])
      (by rw [hS2_fr _ (aN8 aDs) (aN9 aDs) d0,hSDist])
      (by rw [hS2_fr _ (aN8 aPr) (aN9 aPr) d0,hSPar])
      (by simp [S2]) (by simp [S2]) hS2_reg
    have hst'_eq : st'=(List.finRange m).foldl (fun (s : (Fin m→ ℕ) × (Fin m→ ℕ)) a =>
     if inI a=true∧C u=C a∧s.1 a=m+1 then
      (fun x=>if x=a then d+1 else s.1 x,fun x=>if x=a then u.val else s.2 x)
     else s) st:=by
     dsimp only [st']; unfold bfsRelaxFrom; simp [hdu,huI]
    refine ⟨t1+(t2+(1+(t3+(1+(1+tc))))),vc,Sc,by omega,
     by rw [hst'_eq]; exact hSc_D,by rw [hst'_eq]; exact hSc_P,
     by rw [hSc_fr _ d0 d0 (aN8 aI) (aN9 aI)
      d0 d0 d0 d0 d0,hS2_fr _ (aN8 aI) (aN9 aI) d0,hSInI],
     by rw [hSc_fr _ d0 d0 (aN8 aCN) (aN9 aCN)
      d0 d0 d0 d0 d0,hS2_fr _ (aN8 aCN) (aN9 aCN) d0]; exact hSCompNo_len,
     by rw [hSc_fr _ d0 d0 d0 d0
      d0 d0 d0 d0 d0,hS2_fr _ d0 d0 d0,hSI_reg],
     by rw [hSc_fr _ d0 d0 d0 d0
      d0 d0 d0 d0 d0,hS2_fr _ d0 d0 d0,hSM],
     hSc_8,hSc_9,hSc_reg,
     fun k _ _ hD hP h8 h9 _ hJ hA hB hC' hD' _=>by
      rw [hSc_fr k hD hP h8 h9 hJ hA hB hC' hD',hS2_fr k h8 h9 hA],
     pS he1 (pS he2 (cond_true hf12t
      (pS he3 (pS he4 (cond_false hf14f hec)))))⟩
   | true =>
    have hf14t : v4.f1=true:=by simp [hf14,huI]
    obtain ⟨tg,vg,Sg,htg,hSg_D,hSg_P,hSg_I,hSg_Cno,hSg_8,hSg_9,hSg_reg,hSg_fr,heg⟩ :=
     exec_pBfsRelaxGraphic hUV inI hnm d hd u huI st hst1 hst2 v4 S2
      (by rw [hS2_fr _ d0 d0 d0,hSN])
      (by rw [hS2_fr _ d0 d0 d0,hSM])
      (by rw [hS2_fr _ d0 d0 d0,hSK])
      (by rw [hS2_fr _ d0 d0 d0,hSH])
      (by rw [hS2_fr _ d0 d0 d0,hSI_reg])
      (by rw [hS2_fr _ (aN8 aU) (aN9 aU) d0,hSU])
      (by rw [hS2_fr _ (aN8 aV) (aN9 aV) d0,hSV])
      (by rw [hS2_fr _ (aN8 aI) (aN9 aI) d0,hSInI])
      (by rw [hS2_fr _ (aN8 aCp) (aN9 aCp) d0,hSComp])
      (by rw [hS2_fr _ (aN8 aCN) (aN9 aCN) d0]; exact hSCompNo_len)
      (by rw [hS2_fr _ (aN8 aDs) (aN9 aDs) d0,hSDist])
      (by rw [hS2_fr _ (aN8 aPr) (aN9 aPr) d0,hSPar])
      (by simp [S2]) (by simp [S2]) hS2_reg
    have hst'_eq : st'=(List.finRange m).foldl (fun (s : (Fin m→ ℕ) × (Fin m→ ℕ)) b =>
     if hU : U b < n then if hV : V b < n then
      if inI b=false∧cId n U V inI ⟨U b,hU⟩=cId n U V inI ⟨V b,hV⟩ ∧cId n U V (eraseEdge inI u) ⟨U b,hU⟩≠cId n U V (eraseEdge inI u) ⟨V b,hV⟩ ∧s.1 b=m+1 then
       (fun x=>if x=b then d+1 else s.1 x,fun x=>if x=b then u.val else s.2 x)
      else s else s else s) st:=by
     dsimp only [st']; unfold bfsRelaxFrom; simp [hdu,huI]
    refine ⟨t1+(t2+(1+(t3+(1+(1+tg))))),vg,Sg,by omega,
     by rw [hst'_eq]; exact hSg_D,by rw [hst'_eq]; exact hSg_P,hSg_I,hSg_Cno,
     by rw [hSg_fr _ d0 d0 d0 d0 d0 d0
      d0 d0 d0 d0 d0 d0 d0,hS2_fr _ d0 d0 d0,hSI_reg],
     by rw [hSg_fr _ d0 d0 d0 d0 d0 d0
      d0 d0 d0 d0 d0 d0 d0,hS2_fr _ d0 d0 d0,hSM],
     hSg_8,hSg_9,hSg_reg,
     fun k hI hCno hD hP h8 h9 hF hJ hA hB hC' hD' hE=>by
      rw [hSg_fr k hI hCno hD hP h8 h9 hF hJ hA hB hC' hD' hE,hS2_fr k h8 h9 hA],
     pS he1 (pS he2 (cond_true hf12t
      (pS he3 (pS he4 (cond_true hf14t heg)))))⟩
 · have hf12f : v2.f1=false:=by simp [hf12,hdu]
   have hst'_eq : st'=st:=by dsimp only [st']; unfold bfsRelaxFrom; simp [hdu]
   have htot : t1+(t2+(1+1))≤ 200*(m+2) ^ 4+900*(m+2) ^ 3:=by
    have hA0:=hReg rA; have hu1:=hst1 u
    dsimp only [B] at ht1 ht2 hlenDist hA0
    have hm12 : m+1+1=m+2:=by omega
    rw [hm12] at hlenDist
    have hpoly : 18*((m+1)*(m+2))+10*m+3*(m+1)+25+(15*(m+1+m)+20)+2 ≤
     200*(m+2) ^ 4+900*(m+2) ^ 3:=by
     have h1 : 18*((m+1)*(m+2))+10*m+3*(m+1)+25+(15*(m+1+m)+20)+2 =
      18*m ^ 2+97*m+101:=by ring
     have h2 : 200*(m+2) ^ 4+900*(m+2) ^ 3 =
      200*m ^ 4+2500*m ^ 3+10200*m ^ 2+17200*m+10400:=by ring
     rw [h1,h2]
     have : 0≤ m ^ 4:=Nat.zero_le _; have : 0≤ m ^ 3:=Nat.zero_le _; have : 0≤ m ^ 2:=Nat.zero_le _
     omega
    omega
   refine ⟨t1+(t2+(1+1)),v2,S1,htot,
    by rw [hst'_eq]; simp [S1,aN8 aDs,aN9 aDs,show aB aDs≠.reg rA by decide,hSDist],
    by rw [hst'_eq]; simp [S1,aN8 aPr,aN9 aPr,show aB aPr≠.reg rA by decide,hSPar],
    by simp [S1,aN8 aI,aN9 aI,show aB aI≠.reg rA by decide,hSInI],
    by simp [S1,aN8 aCN,aN9 aCN,show aB aCN≠.reg rA by decide,hSCompNo_len],
    by simp [S1,hSI_reg],by simp [S1,hSM],by simp [S1],by simp [S1],hS1_reg,
    fun k _ _ _ _ h8 h9 _ _ hA _ _ _ _=>by simp [S1,h8,h9,hA],pS he1 (pS he2 (cond_false hf12f (Prog.Exec.skip (v2,S1))))⟩
lemma exec_pBfsRun {n m : ℕ} {U V C : Fin m→ ℕ}
 (hUV : ∀ i : Fin m,U i < n∧V i < n) (hC : ∀ i : Fin m,C i < m)
 (inI : Fin m→ Bool) (hnm : n≤ m+1)
 (v : RS) (S : Bank→ List Sym)
 (hSN : S (.reg rN)=un0 n) (hSM : S (.reg rM)=un0 m)
 (hSU : S (aB aU)=aE (List.ofFn U))
 (hSV : S (aB aV)=aE (List.ofFn V))
 (hSC : S (aB aC)=aE (List.ofFn C))
 (hSInI : S (aB aI)=aE (bLs inI))
 (hSComp : S (aB aCp)=aE (List.ofFn (cId n U V inI)))
 (hSCompNo_len : (S (aB aCN)).length≤ (m+1)*(m+2))
 (hSDist_len : (S (aB aDs)).length≤ (m+1)*(m+2))
 (hSPar_len : (S (aB aPr)).length≤ (m+1)*(m+2))
 (hS8 : S (.arr 8)=[]) (hS9 : S (.arr 9)=[])
 (hReg : aRB S (m+1)) :
 let res:=bRn n U V C inI (cId n U V inI)
 ∃ (t : ℕ) (v' : RS) (S' : Bank→ List Sym),t≤ 250*(m+2) ^ 6+1500*(m+2) ^ 5 ∧S' (aB aDs)=aE (List.ofFn res.1) ∧S' (aB aPr)=aE (List.ofFn res.2) ∧S' (aB aI)=aE (bLs inI) ∧(S' (aB aCN)).length≤ (m+1)*(m+2) ∧S' (.arr 8)=[]∧S' (.arr 9)=[] ∧aRB S' (m+1) ∧(∀ k,cSt k→ S' k=S k) ∧S' (.reg rIter)=S (.reg rIter) ∧S' (aB aCp)=S (aB aCp) ∧PE pBfsRun t (v,S) (v',S'):=by
 intro res
 let B:=m+1
 have hcomp_lt : ∀ w : Fin n,cId n U V inI w < n:=fun w =>
  lt_of_le_of_lt (relaxPass_iter_le U V inI n (fun z : Fin n=>z.val) w) w.isLt
 obtain ⟨t1,v1,S1,ht1,hS1_D,hS1_P,hS1_H,hS1_8,hS1_9,hS1_reg,hS1_fr,he1⟩ :=
  exec_pBfsInit hUV inI (cId n U V inI) hcomp_lt hnm v S hSN hSM hSU hSV hSInI hSComp
   hSDist_len hSPar_len hS8 hS9 hReg
 have hrelax_bnd : ∀ (d : ℕ) (hd : d < m) (u : Fin m) (st : (Fin m→ ℕ) × (Fin m→ ℕ)),(∀ x,st.1 x≤ m+1)→ (∀ x,st.2 x≤ m) →
  let st':=bfsRelaxFrom n U V C inI (cId n U V inI) d u st
  (∀ x,st'.1 x≤ m+1)∧(∀ x,st'.2 x≤ m):=by
  intro d hd u st h1 h2
  have hfold_b : ∀ (P : Fin m→ (Fin m→ ℕ) × (Fin m→ ℕ)→ Prop) [∀ x s,Decidable (P x s)]
   (L : List (Fin m)) (s : (Fin m→ ℕ) × (Fin m→ ℕ)),(∀ x,s.1 x≤ m+1)→ (∀ x,s.2 x≤ m) →
   let s':=L.foldl (fun (cur : (Fin m→ ℕ) × (Fin m→ ℕ)) a =>
    if P a cur then (fun x=>if x=a then d+1 else cur.1 x,fun x=>if x=a then u.val else cur.2 x)
    else cur) s
   (∀ x,s'.1 x≤ m+1)∧(∀ x,s'.2 x≤ m):=by
   intro P _ L
   induction L with
   | nil=>intro s h1' h2'; exact ⟨h1',h2'⟩
   | cons a rest ih =>
    intro s h1' h2'
    dsimp only [List.foldl_cons]
    apply ih
    · intro x; by_cases hP : P a s
      · simp only [hP,↓reduceIte]; split_ifs <;> [omega; exact h1' x]
      · simp only [hP,↓reduceIte]; exact h1' x
    · intro x; by_cases hP : P a s
      · simp only [hP,↓reduceIte]; split_ifs <;> [exact le_of_lt u.isLt; exact h2' x]
      · simp only [hP,↓reduceIte]; exact h2' x
  unfold bfsRelaxFrom
  split_ifs
  · exact hfold_b (fun a cur=>inI a=true∧C u=C a∧cur.1 a=m+1) (List.finRange m) st h1 h2
  · have heq : (List.finRange m).foldl (fun (s : (Fin m→ ℕ) × (Fin m→ ℕ)) b =>
     if hU : U b < n then if hV : V b < n then
      if inI b=false∧cId n U V inI ⟨U b,hU⟩=cId n U V inI ⟨V b,hV⟩ ∧cId n U V (eraseEdge inI u) ⟨U b,hU⟩≠cId n U V (eraseEdge inI u) ⟨V b,hV⟩∧s.1 b=m+1 then
       (fun x=>if x=b then d+1 else s.1 x,fun x=>if x=b then u.val else s.2 x)
      else s else s else s) st =
     (List.finRange m).foldl (fun (s : (Fin m→ ℕ) × (Fin m→ ℕ)) b =>
      if (∃ (hU : U b < n) (hV : V b < n),inI b=false ∧cId n U V inI ⟨U b,hU⟩=cId n U V inI ⟨V b,hV⟩ ∧cId n U V (eraseEdge inI u) ⟨U b,hU⟩≠cId n U V (eraseEdge inI u) ⟨V b,hV⟩∧s.1 b=m+1) then
       (fun x=>if x=b then d+1 else s.1 x,fun x=>if x=b then u.val else s.2 x)
      else s) st:=by
     congr 1; funext s b
     by_cases hU : U b < n
     · by_cases hV : V b < n
       · rw [dif_pos hU,dif_pos hV]
         by_cases hc : inI b=false∧cId n U V inI ⟨U b,hU⟩=cId n U V inI ⟨V b,hV⟩ ∧cId n U V (eraseEdge inI u) ⟨U b,hU⟩≠cId n U V (eraseEdge inI u) ⟨V b,hV⟩∧s.1 b=m+1
         · rw [if_pos hc,if_pos ⟨hU,hV,hc⟩]
         · rw [if_neg hc,if_neg (fun ⟨_,_,h⟩=>hc h)]
       · rw [dif_pos hU,dif_neg hV,if_neg (fun ⟨_,hv,_⟩=>hV hv)]
     · rw [dif_neg hU,if_neg (fun ⟨hu,_⟩=>hU hu)]
    classical
    rw [heq]
    exact hfold_b _ (List.finRange m) st h1 h2
  · exact ⟨h1,h2⟩
 have hfold_level_bnd : ∀ (d : ℕ) (hd : d < m) (L : List (Fin m)) (st : (Fin m→ ℕ) × (Fin m→ ℕ)),(∀ x,st.1 x≤ m+1)→ (∀ x,st.2 x≤ m) →
  let st':=L.foldl (fun s u=>bfsRelaxFrom n U V C inI (cId n U V inI) d u s) st
  (∀ x,st'.1 x≤ m+1)∧(∀ x,st'.2 x≤ m):=by
  intro d hd L
  induction L with
  | nil=>intro st h1 h2; exact ⟨h1,h2⟩
  | cons u rest ih =>
   intro st h1 h2; dsimp only [List.foldl_cons]
   have hb:=hrelax_bnd d hd u st h1 h2
   exact ih _ hb.1 hb.2
 have hst_bnd : ∀ d≤ m,
  let st:=bfsRunAux n U V C inI (cId n U V inI) d
  (∀ x : Fin m,st.1 x≤ m+1)∧(∀ x : Fin m,st.2 x≤ m):=by
  intro d
  induction d with
  | zero =>
   intro _; refine ⟨fun x=>by unfold bfsRunAux bfsInit; dsimp only; split_ifs <;> omega,
    fun x=>by unfold bfsRunAux bfsInit; exact le_rfl⟩
  | succ d ih =>
   intro hd
   have hb:=ih (by omega)
   exact hfold_level_bnd d (by omega) (List.finRange m) _ hb.1 hb.2
 let LevelB:=220*(m+2) ^ 5+1000*(m+2) ^ 4
 let OuterInv : ℕ→ (Bank→ List Sym)→ Prop:=fun d Sd =>
  let st:=bfsRunAux n U V C inI (cId n U V inI) d
  Sd (aB aDs)=aE (List.ofFn st.1) ∧Sd (aB aPr)=aE (List.ofFn st.2) ∧Sd (aB aI)=aE (bLs inI) ∧(Sd (aB aCN)).length≤ (m+1)*(m+2) ∧Sd (.reg rH)=un0 (m+1) ∧aRB Sd B ∧(∀ k,cSt k→ Sd k=S k) ∧Sd (.reg rIter)=S (.reg rIter) ∧Sd (aB aCp)=S (aB aCp)
 have hS1_M : S1 (.reg rM)=un0 m:=by
  rw [hS1_fr (.reg rM) d0 d0 d0 d0 d0
   d0 d0 d0 d0 d0 d0,hSM]
 have hOuterInit : OuterInv 0 (update (update (update S1
  (.reg rG) (un0 0)) (.arr 8) []) (.arr 9) []):=by
  refine ⟨by simp [aN8 aDs,aN9 aDs,show aB aDs≠.reg rG by decide,hS1_D,bfsRunAux],
   by simp [aN8 aPr,aN9 aPr,show aB aPr≠.reg rG by decide,hS1_P,bfsRunAux],
   by simp [aN8 aI,aN9 aI,show aB aI≠.reg rG by decide,hS1_fr _ d0 d0 (aN8 aI) (aN9 aI)
       d0 d0 d0 d0 d0 d0 d0,hSInI],
   by simp [aN8 aCN,aN9 aCN,show aB aCN≠.reg rG by decide,hS1_fr _ d0 d0 (aN8 aCN) (aN9 aCN)
       d0 d0 d0 d0 d0 d0 d0,hSCompNo_len],
   by simp [hS1_H],
   fun r=>by
    by_cases hG : r=rG
    · subst hG; simp [un0]
    · simp only [uNe (reg_ne_arr r 9),uNe (reg_ne_arr r 8),uNe (fun h=>hG (Bank.reg.inj h))]
      exact hS1_reg r,
   fun k hk=>by
    simp only [uNe hk.2.2.2.2.2.2.1,uNe hk.2.2.2.2.2.1,uNe (hk.2.2.2.2.2.2.2 rG d0 d0)]
    exact hS1_fr k hk.2.2.2.1 hk.2.2.2.2.1 hk.2.2.2.2.2.1 hk.2.2.2.2.2.2.1
     (hk.2.2.2.2.2.2.2 rH d0 d0) (hk.2.2.2.2.2.2.2 rJ d0 d0)
     (hk.2.2.2.2.2.2.2 rA d0 d0) (hk.2.2.2.2.2.2.2 rB d0 d0)
     (hk.2.2.2.2.2.2.2 rC d0 d0) (hk.2.2.2.2.2.2.2 rD d0 d0)
     (hk.2.2.2.2.2.2.2 rE d0 d0),
   by simp [hS1_fr (.reg rIter) d0 d0 d0 d0 d0
    d0 d0 d0 d0 d0 d0],
   by simp [aN8 aCp,aN9 aCp,show aB aCp≠.reg rG by decide,hS1_fr (aB aCp) d0 d0 (aN8 aCp) (aN9 aCp)
       d0 d0 d0 d0 d0 d0 d0]⟩
 obtain ⟨t2,v2,S2,ht2,hOuterF,_,_,hS2_8,hS2_9,he2⟩ :=
  epFor (by decide : rG≠rM) pBfsLevel m LevelB OuterInv v1 S1 hS1_M hOuterInit (by
   intro d hd vd Sd hInvD hdg hdm hd8 hd9
   let st0:=bfsRunAux n U V C inI (cId n U V inI) d
   have hst0_b:=hst_bnd d (le_of_lt hd)
   obtain ⟨tc,vc,htc,_,_,hec⟩:=epCR (by decide : rG≠rK) d vd Sd hdg
   let Sc1:=update (update Sd (.reg rK) (un0 d)) (.arr 9) []
   let Sc2:=update Sc1 (.reg rK) (un0 (d+1))
   have heinc : PE (pInc rK) 1 (vc,Sc1) (vc,Sc2):=epIn rK d vc Sc1 (by simp [Sc1])
   have hSc2_fr : ∀ k,k≠.reg rK→ k≠.arr 9→ Sc2 k=Sd k:=fun k hK h9=>by simp [Sc2,Sc1,hK,h9]
   have hSc2_reg : aRB Sc2 B:=fun r=>by
    by_cases hK : r=rK
    · subst hK; simp [Sc2,unL]; omega
    · rw [hSc2_fr (.reg r) (fun h=>hK (Bank.reg.inj h)) (reg_ne_arr r 9)]; exact hInvD.2.2.2.2.2.1 r
   let InnerStepB:=200*(m+2) ^ 4+900*(m+2) ^ 3
   let InnerInv : ℕ→ (Bank→ List Sym)→ Prop:=fun k Sk =>
    let sk:=((List.finRange m).take k).foldl (fun s u=>bfsRelaxFrom n U V C inI (cId n U V inI) d u s) st0
    Sk (aB aDs)=aE (List.ofFn sk.1) ∧Sk (aB aPr)=aE (List.ofFn sk.2) ∧Sk (aB aI)=aE (bLs inI) ∧(Sk (aB aCN)).length≤ (m+1)*(m+2) ∧Sk (.reg rG)=un0 d∧Sk (.reg rK)=un0 (d+1)∧Sk (.reg rH)=un0 (m+1) ∧aRB Sk B ∧(∀ j,cSt j→ Sk j=S j) ∧Sk (.reg rIter)=S (.reg rIter) ∧Sk (aB aCp)=S (aB aCp)
   have hInnerInit : InnerInv 0 (update (update (update Sc2
    (.reg rI) (un0 0)) (.arr 8) []) (.arr 9) []):=by
    refine ⟨by simp [aN8 aDs,aN9 aDs,show aB aDs≠.reg rI by decide,hSc2_fr _ d0 (aN9 aDs),hInvD.1,st0],
     by simp [aN8 aPr,aN9 aPr,show aB aPr≠.reg rI by decide,hSc2_fr _ d0 (aN9 aPr),hInvD.2.1,st0],
     by simp [aN8 aI,aN9 aI,show aB aI≠.reg rI by decide,hSc2_fr _ d0 (aN9 aI),hInvD.2.2.1],
     by simp [aN8 aCN,aN9 aCN,show aB aCN≠.reg rI by decide,hSc2_fr _ d0 (aN9 aCN),hInvD.2.2.2.1],
     by simp [hSc2_fr (.reg rG) d0 d0,hdg],
     by simp [Sc2],
     by simp [hSc2_fr (.reg rH) d0 d0,hInvD.2.2.2.2.1],
     fun r=>by
      by_cases hI : r=rI
      · subst hI; simp [un0]
      · simp [hI,hSc2_reg r],
     fun j hj=>by
      simp only [uNe hj.2.2.2.2.2.2.1,uNe hj.2.2.2.2.2.1,uNe (hj.2.2.2.2.2.2.2 rI d0 d0)]
      rw [hSc2_fr j (hj.2.2.2.2.2.2.2 rK d0 d0) hj.2.2.2.2.2.2.1]
      exact hInvD.2.2.2.2.2.2.1 j hj,
     by simp [hSc2_fr (.reg rIter) d0 d0,hInvD.2.2.2.2.2.2.2.1],
     by simp [aN8 aCp,aN9 aCp,show aB aCp≠.reg rI by decide,hSc2_fr (aB aCp) d0 (aN9 aCp),hInvD.2.2.2.2.2.2.2.2]⟩
   have hSc2_M : Sc2 (.reg rM)=un0 m:=by rw [hSc2_fr _ d0 d0,hdm]
   obtain ⟨tl,vl,Sl,htl,hInnerF,_,_,hl8,hl9,hel⟩ :=
    epFor (by decide : rI≠rM) pBfsRelaxFrom m InnerStepB InnerInv vc Sc2 hSc2_M hInnerInit (by
     intro k hk vk Sk hInvK hki hkm hk8 hk9
     let sk:=((List.finRange m).take k).foldl (fun s u=>bfsRelaxFrom n U V C inI (cId n U V inI) d u s) st0
     have hsk_b:=hfold_level_bnd d hd ((List.finRange m).take k) st0 hst0_b.1 hst0_b.2
     have hSk_N : Sk (.reg rN)=un0 n:=by
      rw [hInvK.2.2.2.2.2.2.2.2.1 (.reg rN) ⟨by decide,by decide,by decide,by decide,by decide,
       by decide,by decide,fun r hN _ h=>hN (Bank.reg.inj h).symm⟩,hSN]
     have hSk_U : Sk (aB aU)=aE (List.ofFn U):=by
      rw [hInvK.2.2.2.2.2.2.2.2.1 (aB aU) ⟨by decide,by decide,by decide,by decide,by decide,aN8 aU,aN9 aU,fun r _ _=>aNR aU r⟩,hSU]
     have hSk_V : Sk (aB aV)=aE (List.ofFn V):=by
      rw [hInvK.2.2.2.2.2.2.2.2.1 (aB aV) ⟨by decide,by decide,by decide,by decide,by decide,aN8 aV,aN9 aV,fun r _ _=>aNR aV r⟩,hSV]
     have hSk_C : Sk (aB aC)=aE (List.ofFn C):=by
      rw [hInvK.2.2.2.2.2.2.2.2.1 (aB aC) ⟨by decide,by decide,by decide,by decide,by decide,aN8 aC,aN9 aC,fun r _ _=>aNR aC r⟩,hSC]
     have hSk_Comp : Sk (aB aCp)=aE (List.ofFn (cId n U V inI)):=by
      rw [hInvK.2.2.2.2.2.2.2.2.2.2,hSComp]
     obtain ⟨tr,vr,Sr,htr,hSr_D,hSr_P,hSr_I,hSr_Cno,hSr_rI,hSr_rM,hSr_8,hSr_9,hSr_reg,hSr_fr,her⟩ :=
      exec_pBfsRelaxFrom hUV hC inI hnm d hd ⟨k,hk⟩ sk hsk_b.1 hsk_b.2 vk Sk
       hSk_N hkm hInvK.2.2.2.2.1 hInvK.2.2.2.2.2.1 hInvK.2.2.2.2.2.2.1 hki
       hSk_U hSk_V hSk_C hInvK.2.2.1 hSk_Comp hInvK.2.2.2.1 hInvK.1 hInvK.2.1 hk8 hk9 hInvK.2.2.2.2.2.2.2.1
     have htake_succ : ((List.finRange m).take (k+1)).foldl
      (fun s u=>bfsRelaxFrom n U V C inI (cId n U V inI) d u s) st0 =
      bfsRelaxFrom n U V C inI (cId n U V inI) d ⟨k,hk⟩ sk:=by
      have hk_len : k < (List.finRange m).length:=by simp [hk]
      rw [List.take_succ_eq_append_getElem hk_len,List.foldl_append,List.foldl_cons,List.foldl_nil]
      simp [sk]
     refine ⟨tr,vr,Sr,htr,hSr_rI,hSr_rM,hSr_8,hSr_9,?_,her⟩
     refine ⟨by simp [aNR aDs rI,hSr_D,htake_succ],
      by simp [aNR aPr rI,hSr_P,htake_succ],
      by simp [aNR aI rI,hSr_I],
      by simp [aNR aCN rI,hSr_Cno],
      by simp [hSr_fr (.reg rG) d0 d0 d0 d0 d0 d0
       d0 d0 d0 d0 d0 d0 d0,hInvK.2.2.2.2.1],
      by simp [hSr_fr (.reg rK) d0 d0 d0 d0 d0 d0
       d0 d0 d0 d0 d0 d0 d0,hInvK.2.2.2.2.2.1],
      by simp [hSr_fr (.reg rH) d0 d0 d0 d0 d0 d0
       d0 d0 d0 d0 d0 d0 d0,hInvK.2.2.2.2.2.2.1],
      fun r=>by
       by_cases hI' : r=rI
       · subst hI'; simp [unL]; omega
       · simp only [uNe (fun h=>hI' (Bank.reg.inj h))]
         exact hSr_reg r,
      fun j hj=>by
       simp only [uNe (hj.2.2.2.2.2.2.2 rI d0 d0)]
       rw [hSr_fr j hj.1 hj.2.2.1 hj.2.2.2.1 hj.2.2.2.2.1 hj.2.2.2.2.2.1 hj.2.2.2.2.2.2.1
        (hj.2.2.2.2.2.2.2 rF d0 d0) (hj.2.2.2.2.2.2.2 rJ d0 d0)
        (hj.2.2.2.2.2.2.2 rA d0 d0) (hj.2.2.2.2.2.2.2 rB d0 d0)
        (hj.2.2.2.2.2.2.2 rC d0 d0) (hj.2.2.2.2.2.2.2 rD d0 d0)
        (hj.2.2.2.2.2.2.2 rE d0 d0)]
       exact hInvK.2.2.2.2.2.2.2.2.1 j hj,
      by simp [hSr_fr (.reg rIter) d0 d0 d0 d0 d0 d0
       d0 d0 d0 d0 d0 d0 d0,hInvK.2.2.2.2.2.2.2.2.2.1],
      by simp [aNR aCp rI,hSr_fr (aB aCp) d0 d0 d0 d0
       (aN8 aCp) (aN9 aCp) d0 d0 d0 d0
       d0 d0 d0,hInvK.2.2.2.2.2.2.2.2.2.2]⟩)
   have htake_all : (List.finRange m).take m=List.finRange m:=by
    rw [List.take_of_length_le (by simp)]
   have hstep_eq : ((List.finRange m).take m).foldl
    (fun s u=>bfsRelaxFrom n U V C inI (cId n U V inI) d u s) st0 =
    bfsRunAux n U V C inI (cId n U V inI) (d+1):=by
    rw [htake_all]; rfl
   have hSc2_8 : Sc2 (.arr 8)=[]:=by rw [hSc2_fr _ d0 d0,hd8]
   have hSc2_9 : Sc2 (.arr 9)=[]:=by simp [Sc2,Sc1]
   rw [hd9] at htc
   rw [hSc2_8,hSc2_9] at htl
   simp only [length_nil] at htc htl
   have htot_lv : tc+(1+tl)≤ LevelB:=by
    have hK_r:=hInvD.2.2.2.2.2.1 rK; have hI_r:=hSc2_reg rI
    dsimp only [LevelB,InnerStepB,B] at htc htl hK_r hI_r ⊢
    have hmul : m*(200*(m+2) ^ 4+900*(m+2) ^ 3+30*m+25) ≤
     (m+2)*(200*(m+2) ^ 4+900*(m+2) ^ 3+30*(m+2)+25) :=
     Nat.mul_le_mul (by omega) (by omega)
    have hpow2 : (m+2) ^ 2≤ (m+2) ^ 4:=Nat.pow_le_pow_right (by omega) d0
    have hpow12 : m+2≤ (m+2) ^ 2:=Nat.le_self_pow d0 (m+2)
    have hpow1 : m+2≤ (m+2) ^ 4:=le_trans hpow12 hpow2
    have hge1 : 1≤ (m+2) ^ 4:=le_trans (by omega) hpow1
    have hexp : (m+2)*(200*(m+2) ^ 4+900*(m+2) ^ 3+30*(m+2)+25) =
     200*(m+2) ^ 5+900*(m+2) ^ 4+30*(m+2) ^ 2+25*(m+2):=by ring
    rw [hexp] at hmul
    omega
   refine ⟨tc+(1+tl),vl,Sl,htot_lv,hInnerF.2.2.2.2.1,
    by rw [hInnerF.2.2.2.2.2.2.2.2.1 (.reg rM) ⟨by decide,by decide,by decide,by decide,by decide,
     by decide,by decide,fun r _ hM h=>hM (Bank.reg.inj h).symm⟩,hSM],
    hl8,hl9,?_,pS hec (pS heinc hel)⟩
   refine ⟨by simp [aNR aDs rG,hInnerF.1,hstep_eq],
    by simp [aNR aPr rG,hInnerF.2.1,hstep_eq],
    by simp [aNR aI rG,hInnerF.2.2.1],
    by simp [aNR aCN rG,hInnerF.2.2.2.1],
    by simp [hInnerF.2.2.2.2.2.2.1],
    fun r=>by
     by_cases hG : r=rG
     · subst hG; simp [unL]; omega
     · simp [hG,hInnerF.2.2.2.2.2.2.2.1 r],
    fun j hj=>by
     simp only [uNe (hj.2.2.2.2.2.2.2 rG d0 d0)]
     exact hInnerF.2.2.2.2.2.2.2.2.1 j hj,
    by simp [hInnerF.2.2.2.2.2.2.2.2.2.1],
    by simp [aNR aCp rG,hInnerF.2.2.2.2.2.2.2.2.2.2]⟩)
 rw [hS1_8,hS1_9] at ht2
 simp only [length_nil] at ht2
 have htot : t1+t2≤ 250*(m+2) ^ 6+1500*(m+2) ^ 5:=by
  have hG_r:=hS1_reg rG
  dsimp only [LevelB,B] at ht2 hG_r ⊢
  have hmul : m*(220*(m+2) ^ 5+1000*(m+2) ^ 4+30*m+25) ≤
   (m+2)*(220*(m+2) ^ 5+1000*(m+2) ^ 4+30*(m+2)+25) :=
   Nat.mul_le_mul (by omega) (by omega)
  have hpow2 : (m+2) ^ 2≤ (m+2) ^ 5:=Nat.pow_le_pow_right (by omega) d0
  have hpow3 : (m+2) ^ 3≤ (m+2) ^ 5:=Nat.pow_le_pow_right (by omega) d0
  have hpow12 : m+2≤ (m+2) ^ 2:=Nat.le_self_pow d0 (m+2)
  have hpow1 : m+2≤ (m+2) ^ 5:=le_trans hpow12 hpow2
  have hge1 : 1≤ (m+2) ^ 5:=le_trans (by omega) hpow1
  have hexp : (m+2)*(220*(m+2) ^ 5+1000*(m+2) ^ 4+30*(m+2)+25) =
   220*(m+2) ^ 6+1000*(m+2) ^ 5+30*(m+2) ^ 2+25*(m+2):=by ring
  rw [hexp] at hmul
  omega
 exact ⟨t1+t2,v2,S2,htot,hOuterF.1,hOuterF.2.1,hOuterF.2.2.1,hOuterF.2.2.2.1,hS2_8,hS2_9,hOuterF.2.2.2.2.2.1,hOuterF.2.2.2.2.2.2.1,hOuterF.2.2.2.2.2.2.2.1,hOuterF.2.2.2.2.2.2.2.2,pS he1 he2⟩
def pIsSinkBody : MProg :=
 pGetArr aI rJ rA ^ pIsNonZero rA ^ cd (fun st=>st.f1) (
  pGetArr aC rJ rC ^ pCmpReg rB rC ^ cd (fun st=>st.f1) (pSetZero rF) pSk
 ) pSk
def pIsSink : MProg :=
 pSetZero rF ^ pGetArr aI rI rA ^ pIsNonZero rA ^ cd (fun st=>st.f1) pSk (
  pInc rF ^ pGetArr aC rI rB ^ pFor rJ rM pIsSinkBody
 )
lemma exec_pIsSink {m : ℕ} {C : Fin m→ ℕ} (hC : ∀ i : Fin m,C i < m)
 (inI : Fin m→ Bool) (e : Fin m)
 (v : RS) (S : Bank→ List Sym)
 (hSM : S (.reg rM)=un0 m) (hSI : S (.reg rI)=un0 e.val)
 (hSInI : S (aB aI)=aE (bLs inI))
 (hSC : S (aB aC)=aE (List.ofFn C))
 (hS8 : S (.arr 8)=[]) (hS9 : S (.arr 9)=[])
 (hReg : aRB S (m+1)) :
 ∃ (t : ℕ) (v' : RS) (S' : Bank→ List Sym),t≤ 60*(m+2) ^ 3 ∧S' (.reg rF)=un0 (if isSink C inI e then 1 else 0) ∧S' (.arr 8)=[]∧S' (.arr 9)=[] ∧aRB S' (m+1) ∧(∀ k,k≠.arr 8→ k≠.arr 9→ k≠.reg rF→ k≠.reg rA → k≠.reg rB→ k≠.reg rC→ k≠.reg rJ→ S' k=S k) ∧PE pIsSink t (v,S) (v',S'):=by
 have hlenI : (aE (bLs inI)).length≤ 2*(m+1) :=
  (arrEnc_boolList_length_le inI).trans (by omega)
 have hlenC : (aE (List.ofFn C)).length≤ (m+1)*(m+2) :=
  (arrEnc_ofFn_length_le C (m+1) fun i=>le_of_lt ((hC i).trans (by omega))).trans
   (nMR _ (by omega))
 have h40 : 40*((m+1)*(m+2))=40*(m+1)*(m+2):=by ring
 obtain ⟨t1,v1,ht1,_,_,he1⟩:=epSZ rF v S
 let S1:=update S (.reg rF) (un0 0)
 have hS1_InI : S1 (aB aI)=aE (bLs inI):=by simp [S1,aNR aI rF,hSInI]
 have hS1_I : S1 (.reg rI)=un0 e.val:=by simp [S1,hSI]
 obtain ⟨t2,v2,ht2,_,_,he2⟩:=epGA aI (by decide : rI≠rA) (bLs inI) e.val
  (by simp [bLL]) v1 S1 hS1_InI hS1_I
 let S2:=update (update (update S1
  (.reg rA) (un0 ((bLs inI)[e.val]'(by simp [bLL])))) (.arr 8) []) (.arr 9) []
 have hS2_A : S2 (.reg rA)=un0 (if inI e then 1 else 0):=by simp [S2,bLs,List.getElem_ofFn]
 obtain ⟨v3,hf13,he3⟩:=epNZ rA (if inI e then 1 else 0) v2 S2 hS2_A
 have hS1_A_len : (S1 (.reg rA)).length≤ m+1:=by simp [S1,hReg rA]
 have hS1_8 : S1 (.arr 8)=[]:=by simp [S1,hS8]
 have hS1_9 : S1 (.arr 9)=[]:=by simp [S1,hS9]
 rw [hS1_8,hS1_9] at ht2
 simp only [length_nil,bLL] at ht2
 cases hie : inI e with
 | true =>
  have hf13t : v3.f1=true:=by simp [hf13,hie]
  have htot : t1+(t2+(1+(1+1)))≤ 60*(m+2) ^ 3:=by
   have:=hReg rF
   have hcb : 60*(m+2) ^ 3=60*m ^ 3+360*m ^ 2+720*m+480:=by ring
   have : 0≤ m ^ 3:=Nat.zero_le _; have : 0≤ m ^ 2:=Nat.zero_le _
   omega
  refine ⟨t1+(t2+(1+(1+1))),v3,S2,htot,?_,by simp [S2],by simp [S2],?_,?_,pS he1 (pS he2 (pS he3 (cond_true hf13t (Prog.Exec.skip (v3,S2)))))⟩
  · simp [S2,S1,isSink,hie]
  · intro r
    by_cases hA : r=rA
    · subst hA; simp [hS2_A,hie,unL]
    · by_cases hF : r=rF
      · subst hF; simp [S2,S1,un0]
      · simp [S2,S1,hA,hF,hReg r]
  · intro k h8 h9 hF hA _ _ _; simp [S2,S1,h8,h9,hF,hA]
 | false =>
  have hf13f : v3.f1=false:=by simp [hf13,hie]
  let S3:=update S2 (.reg rF) (un0 1)
  have he4 : PE (pInc rF) 1 (v3,S2) (v3,S3):=epIn rF 0 v3 S2 (by simp [S2,S1])
  have hS3_C : S3 (aB aC)=aE (List.ofFn C):=by
   simp [S3,S2,S1,aNR aC rF,aNR aC rA,aN8 aC,aN9 aC,hSC]
  have hS3_I : S3 (.reg rI)=un0 e.val:=by simp [S3,S2,S1,hSI]
  obtain ⟨t5,v5,ht5,_,_,he5⟩:=epGA aC (by decide : rI≠rB) (List.ofFn C) e.val (by simp) v3 S3 hS3_C hS3_I
  let S4:=update (update (update S3
   (.reg rB) (un0 ((List.ofFn C)[e.val]'(by simp)))) (.arr 8) []) (.arr 9) []
  have hS4_B : S4 (.reg rB)=un0 (C e):=by simp [S4]
  have hS4_M : S4 (.reg rM)=un0 m:=by simp [S4,S3,S2,S1,hSM]
  have hS4_F : S4 (.reg rF)=un0 1:=by simp [S4,S3]
  have hS4_8 : S4 (.arr 8)=[]:=by simp [S4]
  have hS4_9 : S4 (.arr 9)=[]:=by simp [S4]
  have hS4_reg : aRB S4 (m+1):=by
   intro r
   by_cases hB : r=rB
   · subst hB; rw [hS4_B,unL]; exact le_of_lt ((hC e).trans (by omega))
   · by_cases hF : r=rF
     · subst hF; rw [hS4_F,unL]; omega
     · by_cases hA : r=rA
       · subst hA; simp [S4,S3,S2,bLs,List.getElem_ofFn,unL]; split_ifs <;> omega
       · simp [S4,S3,S2,S1,hB,hF,hA,hReg r]
  let Inv : ℕ→ (Bank→ List Sym)→ Prop:=fun k Sk =>
   let ok:=((List.finRange m).take k).all fun a=>(!inI a) || decide (C a≠C e)
   Sk (.reg rF)=un0 (if ok then 1 else 0) ∧Sk (.reg rB)=un0 (C e) ∧aRB Sk (m+1) ∧(∀ j,j≠.arr 8→ j≠.arr 9→ j≠.reg rF→ j≠.reg rA → j≠.reg rB→ j≠.reg rC→ j≠.reg rJ→ Sk j=S j)
  have hInit : Inv 0 (update (update (update S4
   (.reg rJ) (un0 0)) (.arr 8) []) (.arr 9) []):=by
   refine ⟨by simp [hS4_F],by simp [hS4_B],
    fun r=>by
     by_cases hJ : r=rJ
     · subst hJ; simp [un0]
     · simp [hJ,hS4_reg r],
    fun j h8 h9 hF hA hB _ hJ=>by simp [S4,S3,S2,S1,h8,h9,hF,hA,hB,hJ]⟩
  let StepB:=40*(m+1)*(m+2)+80*(m+1)+100
  obtain ⟨t6,v6,S6,ht6,hInv6,_,_,hS6_8,hS6_9,he6⟩ :=
   epFor (by decide : rJ≠rM) pIsSinkBody m StepB Inv v5 S4 hS4_M hInit (by
    intro k hk vk Sk hInv hki hkm hk8 hk9
    let a : Fin m:=⟨k,hk⟩
    let okk:=((List.finRange m).take k).all fun x=>(!inI x) || decide (C x≠C e)
    have htake_succ : ((List.finRange m).take (k+1)).all (fun x=>(!inI x) || decide (C x≠C e)) =
     (okk && ((!inI a) || decide (C a≠C e))):=by
     have hk_len : k < (List.finRange m).length:=by simp [hk]
     rw [List.take_succ_eq_append_getElem hk_len,List.all_append]
     simp [okk,a]
    have hSk_InI : Sk (aB aI)=aE (bLs inI):=by
     rw [hInv.2.2.2 _ (aN8 aI) (aN9 aI) (aNR aI rF)
      (aNR aI rA) (aNR aI rB) (aNR aI rC) (aNR aI rJ),hSInI]
    have hSk_C : Sk (aB aC)=aE (List.ofFn C):=by
     rw [hInv.2.2.2 _ (aN8 aC) (aN9 aC) (aNR aC rF)
      (aNR aC rA) (aNR aC rB) (aNR aC rC) (aNR aC rJ),hSC]
    obtain ⟨ta,va,hta,_,_,hea⟩:=epGA aI (by decide : rJ≠rA) (bLs inI) k
     (by simp [bLL,hk]) vk Sk hSk_InI hki
    let Sa:=update (update (update Sk
     (.reg rA) (un0 ((bLs inI)[k]'(by simp [bLL,hk])))) (.arr 8) []) (.arr 9) []
    have hSa_A : Sa (.reg rA)=un0 (if inI a then 1 else 0):=by simp [Sa,bLs,List.getElem_ofFn,a]
    obtain ⟨vb,hf1b,heb⟩:=epNZ rA (if inI a then 1 else 0) va Sa hSa_A
    rw [hk8,hk9] at hta; simp only [length_nil,bLL] at hta
    cases hia : inI a with
    | false =>
     have hf1bf : vb.f1=false:=by simp [hf1b,hia]
     have hStep_t : ta+(1+(1+1))≤ StepB:=by
      have:=hInv.2.2.1 rA; dsimp only [StepB]; omega
     refine ⟨ta+(1+(1+1)),vb,Sa,hStep_t,by simp [Sa,hki],by simp [Sa,hkm],
      by simp [Sa],by simp [Sa],?_,pS hea (pS heb (cond_false hf1bf (Prog.Exec.skip (vb,Sa))))⟩
     refine ⟨by rw [uNe (by decide : Bank.reg rF≠.reg rJ),htake_succ,hia]; simp [Sa,okk,hInv.1],
      by simp [Sa,hInv.2.1],
      fun r=>by
       by_cases hJ : r=rJ
       · subst hJ; simp [unL]; omega
       · by_cases hA : r=rA
         · subst hA; rw [uNe (by decide : Bank.reg rA≠.reg rJ),hSa_A,unL]
           split_ifs <;> omega
         · simp [Sa,hJ,hA,hInv.2.2.1 r],
      fun j h8 h9 hF hA hB hC' hJ=>by simp [Sa,h8,h9,hA,hJ,hInv.2.2.2 j h8 h9 hF hA hB hC' hJ]⟩
    | true =>
     have hf1bt : vb.f1=true:=by simp [hf1b,hia]
     have hSa_C : Sa (aB aC)=aE (List.ofFn C):=by
      simp [Sa,aN8 aC,aN9 aC,aNR aC rA,hSk_C]
     have hSa_J : Sa (.reg rJ)=un0 k:=by simp [Sa,hki]
     obtain ⟨tc,vc,htc,_,_,hec⟩:=epGA aC (by decide : rJ≠rC) (List.ofFn C) k (by simp [hk]) vb Sa hSa_C hSa_J
     let Sc:=update (update (update Sa
      (.reg rC) (un0 ((List.ofFn C)[k]'(by simp [hk])))) (.arr 8) []) (.arr 9) []
     have hSc_B : Sc (.reg rB)=un0 (C e):=by simp [Sc,Sa,hInv.2.1]
     have hSc_C : Sc (.reg rC)=un0 (C a):=by simp [Sc,a]
     obtain ⟨td,vd,htd,hf1d,_,hed⟩:=epCm (by decide : rB≠rC) (C e) (C a) vc Sc hSc_B hSc_C
     have hSd_eq : update (update Sc (.arr 8) []) (.arr 9) []=Sc:=by
      funext j
      by_cases h9 : j=.arr 9
      · subst h9; simp [Sc]
      · by_cases h8 : j=.arr 8
        · subst h8; simp [Sc,h9]
        · simp [h8,h9]
     rw [hSd_eq] at hed
     have hSc_8 : Sc (.arr 8)=[]:=by simp [Sc]
     have hSc_9 : Sc (.arr 9)=[]:=by simp [Sc]
     have hSa_8 : Sa (.arr 8)=[]:=by simp [Sa]
     have hSa_9 : Sa (.arr 9)=[]:=by simp [Sa]
     have hSa_C_len : (Sa (.reg rC)).length≤ m+1:=by simp [Sa,hInv.2.2.1 rC]
     rw [hSa_8,hSa_9] at htc; rw [hSc_8,hSc_9] at htd
     simp only [length_nil,List.length_ofFn] at htc htd
     by_cases hCeq : C e=C a
     · have hf1dt : vd.f1=true:=by simp [hf1d,hCeq]
       obtain ⟨tz,vz,htz,_,_,hez⟩:=epSZ rF vd Sc
       let Sz:=update Sc (.reg rF) (un0 0)
       have hSc_F_len : (Sc (.reg rF)).length≤ m+1:=by simp [Sc,Sa,hInv.2.2.1 rF]
       have hStep_t : ta+(1+(1+(tc+(td+(1+tz)))))≤ StepB:=by
        have:=hInv.2.2.1 rA; have:=hC e; have:=hC a
        have hmd : m+1≤ (m+1)*(m+2):=Nat.le_mul_of_pos_right _ (by omega)
        dsimp only [StepB]; omega
       refine ⟨ta+(1+(1+(tc+(td+(1+tz))))),vz,Sz,hStep_t,
        by simp [Sz,Sc,Sa,hki],by simp [Sz,Sc,Sa,hkm],
        by simp [Sz,Sc],by simp [Sz,Sc],?_,pS hea (pS heb (cond_true hf1bt
         (pS hec (pS hed (cond_true hf1dt hez)))))⟩
       refine ⟨by rw [uNe (by decide : Bank.reg rF≠.reg rJ),htake_succ,hia]; simp [Sz,hCeq],
        by simp [Sz,hSc_B],
        fun r=>by
         by_cases hJ : r=rJ
         · subst hJ; simp [unL]; omega
         · by_cases hF : r=rF
           · subst hF; simp [Sz,un0]
           · by_cases hC' : r=rC
             · subst hC'; simp [Sz,hSc_C,unL]; exact le_of_lt ((hC a).trans (by omega))
             · by_cases hA : r=rA
               · subst hA; rw [uNe (by decide : Bank.reg rA≠.reg rJ)]
                 simp only [Sz,Sc,uNe (by decide : Bank.reg rA≠.reg rF),uNe (by decide : Bank.reg rA≠.arr 9),uNe (by decide : Bank.reg rA≠.arr 8),uNe (by decide : Bank.reg rA≠.reg rC),hSa_A,hia,↓reduceIte,unL]
                 omega
               · simp [Sz,Sc,Sa,hJ,hF,hC',hA,hInv.2.2.1 r],
        fun j h8 h9 hF hA hB hC' hJ=>by simp [Sz,Sc,Sa,h8,h9,hF,hA,hC',hJ,hInv.2.2.2 j h8 h9 hF hA hB hC' hJ]⟩
     · have hf1df : vd.f1=false:=by simp [hf1d,hCeq]
       have hCne : C a≠C e:=fun h=>hCeq h.symm
       have hStep_t : ta+(1+(1+(tc+(td+(1+1)))))≤ StepB:=by
        have:=hInv.2.2.1 rA; have:=hC e; have:=hC a
        have hmd : m+1≤ (m+1)*(m+2):=Nat.le_mul_of_pos_right _ (by omega)
        dsimp only [StepB]; omega
       refine ⟨ta+(1+(1+(tc+(td+(1+1))))),vd,Sc,hStep_t,
        by simp [Sc,Sa,hki],by simp [Sc,Sa,hkm],
        by simp [Sc],by simp [Sc],?_,pS hea (pS heb (cond_true hf1bt
         (pS hec (pS hed (cond_false hf1df (Prog.Exec.skip (vd,Sc)))))))⟩
       refine ⟨by rw [uNe (by decide : Bank.reg rF≠.reg rJ),htake_succ,hia]; simp [Sc,Sa,hCne,okk,hInv.1],
        by simp [hSc_B],
        fun r=>by
         by_cases hJ : r=rJ
         · subst hJ; simp [unL]; omega
         · by_cases hC' : r=rC
           · subst hC'; simp [hSc_C,unL]; exact le_of_lt ((hC a).trans (by omega))
           · by_cases hA : r=rA
             · subst hA; rw [uNe (by decide : Bank.reg rA≠.reg rJ)]
               simp only [Sc,uNe (by decide : Bank.reg rA≠.arr 9),uNe (by decide : Bank.reg rA≠.arr 8),uNe (by decide : Bank.reg rA≠.reg rC),hSa_A,hia,↓reduceIte,unL]
               omega
             · simp [Sc,Sa,hJ,hC',hA,hInv.2.2.1 r],
        fun j h8 h9 hF hA hB hC' hJ=>by simp [Sc,Sa,h8,h9,hA,hC',hJ,hInv.2.2.2 j h8 h9 hF hA hB hC' hJ]⟩)
  have htake_all : (List.finRange m).take m=List.finRange m:=List.take_of_length_le (by simp)
  have hS6_F : S6 (.reg rF)=un0 (if isSink C inI e then 1 else 0):=by
   simpa [isSink,hie,htake_all] using hInv6.1
  have hS3_B_len : (S3 (.reg rB)).length≤ m+1:=by simp [S3,S2,S1,hReg rB]
  have hS3_8 : S3 (.arr 8)=[]:=by simp [S3,S2]
  have hS3_9 : S3 (.arr 9)=[]:=by simp [S3,S2]
  rw [hS3_8,hS3_9] at ht5; rw [hS4_8,hS4_9] at ht6
  simp only [length_nil,List.length_ofFn] at ht5 ht6
  have htot : t1+(t2+(1+(1+(1+(t5+t6)))))≤ 60*(m+2) ^ 3:=by
   have:=hReg rF; have:=hS4_reg rJ
   dsimp only [StepB] at ht6
   have hpoly : 3*(m+1)+2+(36*(m+1)+10*m+3*(m+1)+25)+3 +(18*((m+1)*(m+2))+10*m+3*(m+1)+25) +(m*(40*(m+1)*(m+2)+80*(m+1)+100+30*m+25)+15*m+3*(m+1)+30) ≤
    60*(m+2) ^ 3:=by
    have h1 : 3*(m+1)+2+(36*(m+1)+10*m+3*(m+1)+25)+3 +(18*((m+1)*(m+2))+10*m+3*(m+1)+25) +(m*(40*(m+1)*(m+2)+80*(m+1)+100+30*m+25)+15*m+3*(m+1)+30) =
     40*m ^ 3+248*m ^ 2+422*m+169:=by ring
    have h2 : 60*(m+2) ^ 3=60*m ^ 3+360*m ^ 2+720*m+480:=by ring
    rw [h1,h2]; have : 0≤ m ^ 3:=Nat.zero_le _; have : 0≤ m ^ 2:=Nat.zero_le _; omega
   omega
  exact ⟨t1+(t2+(1+(1+(1+(t5+t6))))),v6,S6,htot,hS6_F,hS6_8,hS6_9,hInv6.2.2.1,hInv6.2.2.2,pS he1 (pS he2 (pS he3
   (cond_false hf13f (pS he4 (pS he5 he6)))))⟩
def bestSinkStep {m : ℕ} (C : Fin m→ ℕ) (inI : Fin m→ Bool) (dist : Fin m→ ℕ)
 (best : Option (Fin m) × ℕ) (e : Fin m) : Option (Fin m) × ℕ :=
 if isSink C inI e=true∧dist e < best.2 then (some e,dist e) else best
lemma bestSinkFold_spec {m : ℕ} (C : Fin m→ ℕ) (inI : Fin m→ Bool) (dist : Fin m→ ℕ)
 (L : List (Fin m)) :
 let res:=L.foldl (bestSinkStep C inI dist) (none,m+1)
 res.2≤ m+1 ∧(res.1=none→ res.2=m+1) ∧(∀ t : Fin m,res.1=some t→ res.2=dist t∧res.2 < m+1):=by
 have haux : ∀ (acc : Option (Fin m) × ℕ),acc.2≤ m+1→ (acc.1=none→ acc.2=m+1) → (∀ t,acc.1=some t→ acc.2=dist t∧acc.2 < m+1) →
  let res:=L.foldl (bestSinkStep C inI dist) acc
  res.2≤ m+1∧(res.1=none→ res.2=m+1) ∧(∀ t,res.1=some t→ res.2=dist t∧res.2 < m+1):=by
  induction L with
  | nil=>intro acc h1 h2 h3; exact ⟨h1,h2,h3⟩
  | cons e rest ih =>
   intro acc h1 h2 h3
   dsimp only [List.foldl_cons,bestSinkStep]
   split_ifs with hc
   · exact ih (some e,dist e) (by omega) (by simp) (by intro t ht; cases ht; exact ⟨rfl,by omega⟩)
   · exact ih acc h1 h2 h3
 exact haux (none,m+1) le_rfl (fun _=>rfl) (by simp)
def pBestSinkBody : MProg :=
 pIsSink ^ pIsNonZero rF ^ cd (fun st=>st.f1) (
  pGetArr aDs rI rA ^ pCmpReg rA rD ^ cd (fun st=>st.f2) (
   pCopyReg rA rD ^ pCopyReg rI rE
  ) pSk
 ) pSk
def pBestSink : MProg :=
 pCopyReg rM rD ^ pInc rD ^ pCopyReg rM rE ^ pFor rI rM pBestSinkBody
lemma exec_pBestSink {m : ℕ} {C : Fin m→ ℕ} (hC : ∀ i : Fin m,C i < m)
 (inI : Fin m→ Bool) (dist : Fin m→ ℕ) (hdist : ∀ i : Fin m,dist i≤ m+1)
 (v : RS) (S : Bank→ List Sym)
 (hSM : S (.reg rM)=un0 m)
 (hSInI : S (aB aI)=aE (bLs inI))
 (hSC : S (aB aC)=aE (List.ofFn C))
 (hSDist : S (aB aDs)=aE (List.ofFn dist))
 (hS8 : S (.arr 8)=[]) (hS9 : S (.arr 9)=[])
 (hReg : aRB S (m+1)) :
 let best:=(List.finRange m).foldl (bestSinkStep C inI dist) (none,m+1)
 ∃ (t : ℕ) (v' : RS) (S' : Bank→ List Sym),t≤ 80*(m+2) ^ 4 ∧S' (.reg rD)=un0 best.2 ∧S' (.reg rE)=un0 (best.1.elim m Fin.val) ∧S' (.arr 8)=[]∧S' (.arr 9)=[] ∧aRB S' (m+1) ∧(∀ k,k≠.arr 8→ k≠.arr 9→ k≠.reg rD→ k≠.reg rE→ k≠.reg rI → k≠.reg rF→ k≠.reg rA→ k≠.reg rB→ k≠.reg rC→ k≠.reg rJ→ S' k=S k) ∧PE pBestSink t (v,S) (v',S'):=by
 intro best
 have hlenD : (aE (List.ofFn dist)).length≤ (m+1)*(m+2) :=
  (arrEnc_ofFn_length_le dist (m+1) hdist).trans (nMR _ (by omega))
 have h30_sq : (m+1)*(m+2)≤ (m+2) ^ 2:=by
  have : (m+1)*(m+2)≤ (m+2)*(m+2):=nMR _ (by omega)
  have hsq : (m+2)*(m+2)=(m+2) ^ 2:=by ring
  omega
 obtain ⟨t1,v1,ht1,_,_,he1⟩:=epCR (by decide : rM≠rD) m v S hSM
 let S1:=update (update S (.reg rD) (un0 m)) (.arr 9) []
 let S2:=update S1 (.reg rD) (un0 (m+1))
 have he2 : PE (pInc rD) 1 (v1,S1) (v1,S2):=epIn rD m v1 S1 (by simp [S1])
 have hS2_M : S2 (.reg rM)=un0 m:=by simp [S2,S1,hSM]
 obtain ⟨t3,v3,ht3,_,_,he3⟩:=epCR (by decide : rM≠rE) m v1 S2 hS2_M
 let S3:=update (update S2 (.reg rE) (un0 m)) (.arr 9) []
 have hS3_M : S3 (.reg rM)=un0 m:=by simp [S3,S2,S1,hSM]
 have hS3_D : S3 (.reg rD)=un0 (m+1):=by simp [S3,S2]
 have hS3_E : S3 (.reg rE)=un0 m:=by simp [S3]
 have hS3_8 : S3 (.arr 8)=[]:=by simp [S3,S2,S1,hS8]
 have hS3_9 : S3 (.arr 9)=[]:=by simp [S3]
 have hS3_reg : aRB S3 (m+1):=by
  intro r
  by_cases hE : r=rE
  · subst hE; rw [hS3_E,unL]; omega
  · by_cases hD : r=rD
    · subst hD; rw [hS3_D,unL]
    · simp [S3,S2,S1,hE,hD,hReg r]
 let Inv : ℕ→ (Bank→ List Sym)→ Prop:=fun k Sk =>
  let bk:=((List.finRange m).take k).foldl (bestSinkStep C inI dist) (none,m+1)
  Sk (.reg rD)=un0 bk.2 ∧Sk (.reg rE)=un0 (bk.1.elim m Fin.val) ∧aRB Sk (m+1) ∧(∀ j,j≠.arr 8→ j≠.arr 9→ j≠.reg rD→ j≠.reg rE→ j≠.reg rI → j≠.reg rF→ j≠.reg rA→ j≠.reg rB→ j≠.reg rC→ j≠.reg rJ→ Sk j=S j)
 have hInit : Inv 0 (update (update (update S3
  (.reg rI) (un0 0)) (.arr 8) []) (.arr 9) []):=by
  refine ⟨by simp [hS3_D],by simp [hS3_E],
   fun r=>by
    by_cases hI : r=rI
    · subst hI; simp [un0]
    · simp [hI,hS3_reg r],
   fun j h8 h9 hD hE hI _ _ _ _ _=>by simp [S3,S2,S1,h8,h9,hD,hE,hI]⟩
 let StepB:=60*(m+2) ^ 3+30*(m+2) ^ 2+120*(m+2)
 obtain ⟨t4,v4,S4,ht4,hInv4,_,_,hS4_8,hS4_9,he4⟩ :=
  epFor (by decide : rI≠rM) pBestSinkBody m StepB Inv v3 S3 hS3_M hInit (by
   intro k hk vk Sk hInv hki hkm hk8 hk9
   let e : Fin m:=⟨k,hk⟩
   let bk:=((List.finRange m).take k).foldl (bestSinkStep C inI dist) (none,m+1)
   have hbk_spec:=bestSinkFold_spec C inI dist ((List.finRange m).take k)
   have htake_succ : ((List.finRange m).take (k+1)).foldl (bestSinkStep C inI dist) (none,m+1) =
    bestSinkStep C inI dist bk e:=by
    have hk_len : k < (List.finRange m).length:=by simp [hk]
    rw [List.take_succ_eq_append_getElem hk_len,List.foldl_append,List.foldl_cons,List.foldl_nil]
    simp [bk,e]
   have hSk_InI : Sk (aB aI)=aE (bLs inI):=by
    rw [hInv.2.2.2 _ (aN8 aI) (aN9 aI) (aNR aI rD) (aNR aI rE)
     (aNR aI rI) (aNR aI rF) (aNR aI rA) (aNR aI rB)
     (aNR aI rC) (aNR aI rJ),hSInI]
   have hSk_C : Sk (aB aC)=aE (List.ofFn C):=by
    rw [hInv.2.2.2 _ (aN8 aC) (aN9 aC) (aNR aC rD) (aNR aC rE)
     (aNR aC rI) (aNR aC rF) (aNR aC rA) (aNR aC rB)
     (aNR aC rC) (aNR aC rJ),hSC]
   have hSk_Dist : Sk (aB aDs)=aE (List.ofFn dist):=by
    rw [hInv.2.2.2 _ (aN8 aDs) (aN9 aDs) (aNR aDs rD) (aNR aDs rE)
     (aNR aDs rI) (aNR aDs rF) (aNR aDs rA) (aNR aDs rB)
     (aNR aDs rC) (aNR aDs rJ),hSDist]
   obtain ⟨ts,vs,Ss,hts,hSs_F,hSs_8,hSs_9,hSs_reg,hSs_fr,hes⟩ :=
    exec_pIsSink hC inI e vk Sk hkm hki hSk_InI hSk_C hk8 hk9 hInv.2.2.1
   obtain ⟨vz,hf1z,hez⟩:=epNZ rF (if isSink C inI e then 1 else 0) vs Ss hSs_F
   have hSs_D : Ss (.reg rD)=un0 bk.2:=by
    rw [hSs_fr _ d0 d0 d0 d0 d0 d0 d0,hInv.1]
   have hSs_E : Ss (.reg rE)=un0 (bk.1.elim m Fin.val):=by
    rw [hSs_fr _ d0 d0 d0 d0 d0 d0 d0,hInv.2.1]
   have hSs_I : Ss (.reg rI)=un0 k:=by
    rw [hSs_fr _ d0 d0 d0 d0 d0 d0 d0,hki]
   have hSs_M : Ss (.reg rM)=un0 m:=by
    rw [hSs_fr _ d0 d0 d0 d0 d0 d0 d0,hkm]
   cases hsink : isSink C inI e with
   | false =>
    have hf1zf : vz.f1=false:=by simp [hf1z,hsink]
    refine ⟨ts+(1+(1+1)),vz,Ss,by dsimp only [StepB]; omega,hSs_I,hSs_M,hSs_8,hSs_9,?_,pS hes (pS hez (cond_false hf1zf (Prog.Exec.skip (vz,Ss))))⟩
    refine ⟨by simp [htake_succ,bestSinkStep,hsink,hSs_D],
     by simp [htake_succ,bestSinkStep,hsink,hSs_E],
     fun r=>by
      by_cases hI : r=rI
      · subst hI; simp [unL]; omega
      · simp [hI,hSs_reg r],
     fun j h8 h9 hD hE hI hF hA hB hC' hJ=>by
      simp only [uNe hI]
      rw [hSs_fr j h8 h9 hF hA hB hC' hJ]
      exact hInv.2.2.2 j h8 h9 hD hE hI hF hA hB hC' hJ⟩
   | true =>
    have hf1zt : vz.f1=true:=by simp [hf1z,hsink]
    have hSs_Dist : Ss (aB aDs)=aE (List.ofFn dist):=by
     rw [hSs_fr _ (aN8 aDs) (aN9 aDs) (aNR aDs rF)
      (aNR aDs rA) (aNR aDs rB) (aNR aDs rC) (aNR aDs rJ),hSk_Dist]
    obtain ⟨tg,vg,htg,_,_,heg⟩:=epGA aDs (by decide : rI≠rA) (List.ofFn dist) k (by simp [hk]) vz Ss hSs_Dist hSs_I
    let Sg:=update (update (update Ss
     (.reg rA) (un0 ((List.ofFn dist)[k]'(by simp [hk])))) (.arr 8) []) (.arr 9) []
    have hSg_A : Sg (.reg rA)=un0 (dist e):=by simp [Sg,e]
    have hSg_D : Sg (.reg rD)=un0 bk.2:=by simp [Sg,hSs_D]
    have hSg_8 : Sg (.arr 8)=[]:=by simp [Sg]
    have hSg_9 : Sg (.arr 9)=[]:=by simp [Sg]
    obtain ⟨tc,vc,htc,_,hf2c,hec⟩:=epCm (by decide : rA≠rD) (dist e) bk.2 vg Sg hSg_A hSg_D
    have hSg_eq : update (update Sg (.arr 8) []) (.arr 9) []=Sg:=by
     funext j
     by_cases h9 : j=.arr 9
     · subst h9; simp [hSg_9]
     · by_cases h8 : j=.arr 8
       · subst h8; simp [hSg_8,h9]
       · simp [h8,h9]
    rw [hSg_eq] at hec
    rw [hSs_8,hSs_9] at htg; rw [hSg_8,hSg_9] at htc
    simp only [length_nil,List.length_ofFn] at htg htc
    by_cases hlt : dist e < bk.2
    · have hf2ct : vc.f2=true:=by simp [hf2c,hlt]
      obtain ⟨tcd,vcd,htcd,_,_,hecd⟩:=epCR (by decide : rA≠rD) (dist e) vc Sg hSg_A
      let Scd:=update (update Sg (.reg rD) (un0 (dist e))) (.arr 9) []
      have hScd_I : Scd (.reg rI)=un0 k:=by simp [Scd,Sg,hSs_I]
      obtain ⟨tce,vce,htce,_,_,hece⟩:=epCR (by decide : rI≠rE) k vcd Scd hScd_I
      let Sce:=update (update Scd (.reg rE) (un0 k)) (.arr 9) []
      have hStep_t : ts+(1+(1+(tg+(tc+(1+(tcd+tce))))))≤ StepB:=by
       have:=hSs_reg rA; have:=hSs_reg rD; have:=hSs_reg rE
       have:=hdist e; have hbk_le : bk.2≤ m+1:=hbk_spec.1
       have hScd_9 : Scd (.arr 9)=[]:=by simp [Scd]
       have hScd_E : (Scd (.reg rE)).length≤ m+1:=by simp [Scd,Sg,hSs_reg rE]
       have hSg_D_len : (Sg (.reg rD)).length≤ m+1:=by simp [Sg,hSs_reg rD]
       rw [hSg_9] at htcd; rw [hScd_9] at htce; simp only [length_nil] at htcd htce
       dsimp only [StepB]; omega
      refine ⟨ts+(1+(1+(tg+(tc+(1+(tcd+tce)))))),vce,Sce,hStep_t,
       by simp [Sce,Scd,Sg,hSs_I],by simp [Sce,Scd,Sg,hSs_M],
       by simp [Sce,Scd,Sg],by simp [Sce],?_,pS hes (pS hez (cond_true hf1zt
        (pS heg (pS hec (cond_true hf2ct (pS hecd hece))))))⟩
      refine ⟨by simp [Sce,Scd,htake_succ,bestSinkStep,hsink,hlt],
       by simp [Sce,htake_succ,bestSinkStep,hsink,hlt,e],
       fun r=>by
        by_cases hI : r=rI
        · subst hI; simp [unL]; omega
        · by_cases hE : r=rE
          · subst hE; simp [Sce,unL]; omega
          · by_cases hD : r=rD
            · subst hD; simp [Sce,Scd,unL,hdist e]
            · by_cases hA : r=rA
              · subst hA; rw [uNe (by decide : Bank.reg rA≠.reg rI)]
                simp only [Sce,Scd,uNe (by decide : Bank.reg rA≠.arr 9),uNe (by decide : Bank.reg rA≠.reg rE),uNe (by decide : Bank.reg rA≠.reg rD),hSg_A,unL]
                exact hdist e
              · simp [Sce,Scd,Sg,hI,hE,hD,hA,hSs_reg r],
       fun j h8 h9 hD hE hI hF hA hB hC' hJ=>by
        simp only [uNe hI,Sce,Scd,Sg,uNe h9,uNe hE,uNe hD,uNe h8,uNe hA]
        rw [hSs_fr j h8 h9 hF hA hB hC' hJ]
        exact hInv.2.2.2 j h8 h9 hD hE hI hF hA hB hC' hJ⟩
    · have hf2cf : vc.f2=false:=by simp [hf2c,hlt]
      have hStep_t : ts+(1+(1+(tg+(tc+(1+1)))))≤ StepB:=by
       have:=hSs_reg rA; have:=hdist e; have hbk_le : bk.2≤ m+1:=hbk_spec.1
       dsimp only [StepB]; omega
      refine ⟨ts+(1+(1+(tg+(tc+(1+1))))),vc,Sg,hStep_t,
       by simp [Sg,hSs_I],by simp [Sg,hSs_M],by simp [Sg],by simp [Sg],?_,pS hes (pS hez (cond_true hf1zt
        (pS heg (pS hec (cond_false hf2cf (Prog.Exec.skip (vc,Sg)))))))⟩
      refine ⟨by simp [Sg,htake_succ,bestSinkStep,hsink,hlt,hSs_D],
       by simp [Sg,htake_succ,bestSinkStep,hsink,hlt,hSs_E],
       fun r=>by
        by_cases hI : r=rI
        · subst hI; simp [unL]; omega
        · by_cases hA : r=rA
          · subst hA; rw [uNe (by decide : Bank.reg rA≠.reg rI),hSg_A,unL]
            exact hdist e
          · simp [Sg,hI,hA,hSs_reg r],
       fun j h8 h9 hD hE hI hF hA hB hC' hJ=>by
        simp only [uNe hI,Sg,uNe h9,uNe h8,uNe hA]
        rw [hSs_fr j h8 h9 hF hA hB hC' hJ]
        exact hInv.2.2.2 j h8 h9 hD hE hI hF hA hB hC' hJ⟩)
 have htake_all : (List.finRange m).take m=List.finRange m:=List.take_of_length_le (by simp)
 have hS2_9 : S2 (.arr 9)=[]:=by simp [S2,S1]
 have hS2_E_len : (S2 (.reg rE)).length≤ m+1:=by simp [S2,S1,hReg rE]
 rw [hS9] at ht1; rw [hS2_9] at ht3; rw [hS3_8,hS3_9] at ht4
 simp only [length_nil] at ht1 ht3 ht4
 have htot : t1+(1+(t3+t4))≤ 80*(m+2) ^ 4:=by
  have:=hReg rD; have:=hS3_reg rI
  dsimp only [StepB] at ht4
  have hpoly : (9*m+3*(m+1)+10)+1+(9*m+3*(m+1)+10) +(m*(60*(m+2) ^ 3+30*(m+2) ^ 2+120*(m+2)+30*m+25)+15*m+3*(m+1)+30) ≤
   80*(m+2) ^ 4:=by
   have h1 : (9*m+3*(m+1)+10)+1+(9*m+3*(m+1)+10) +(m*(60*(m+2) ^ 3+30*(m+2) ^ 2+120*(m+2)+30*m+25)+15*m+3*(m+1)+30) =
    60*m ^ 4+390*m ^ 3+990*m ^ 2+907*m+60:=by ring
   have h2 : 80*(m+2) ^ 4=80*m ^ 4+640*m ^ 3+1920*m ^ 2+2560*m+1280:=by ring
   rw [h1,h2]
   have : 0≤ m ^ 4:=Nat.zero_le _; have : 0≤ m ^ 3:=Nat.zero_le _; have : 0≤ m ^ 2:=Nat.zero_le _
   omega
  omega
 exact ⟨t1+(1+(t3+t4)),v4,S4,htot,
  by simpa [best,htake_all] using hInv4.1,
  by simpa [best,htake_all] using hInv4.2.1,hS4_8,hS4_9,hInv4.2.2.1,hInv4.2.2.2,pS he1 (pS he2 (pS he3 he4))⟩
def pFlipChainBody : MProg :=
 pIsNonZero rF ^ cd (fun st=>st.f1) (
  pGetArr aI rC rA ^ pIsNonZero rA ^ cd (fun st=>st.f1) (pSetZero rA) (pInc rA) ^ pSetArr aI rC rA ^ pGetArr aDs rC rB ^ pIsNonZero rB ^ cd (fun st=>st.f1) (
   pGetArr aPr rC rB ^ pCmpReg rB rM ^ cd (fun st=>st.f2) (pCopyReg rB rC) (pSetZero rF)
  ) (pSetZero rF)
 ) pSk
def pFlipChain : MProg :=
 pCopyReg rM rH ^ pInc rH ^ pCmpReg rD rH ^ cd (fun st=>st.f2) (
  pCopyReg rD rG ^ pInc rG ^ pCopyReg rE rC ^ pSetZero rF ^ pInc rF ^ pFor rI rG pFlipChainBody
 ) pSk
lemma exec_pFlipChain {m : ℕ} (inI : Fin m→ Bool)
 (dist par : Fin m→ ℕ)
 (hdist : ∀ i : Fin m,dist i≤ m+1) (hpar : ∀ i : Fin m,par i≤ m)
 (best : Option (Fin m) × ℕ)
 (_hbest_le : best.2≤ m+1)
 (hbest_none : best.1=none→ best.2=m+1)
 (hbest_some : ∀ t : Fin m,best.1=some t→ best.2=dist t∧best.2 < m+1)
 (v : RS) (S : Bank→ List Sym)
 (hSM : S (.reg rM)=un0 m)
 (hSD : S (.reg rD)=un0 best.2)
 (hSE : S (.reg rE)=un0 (best.1.elim m Fin.val))
 (hSInI : S (aB aI)=aE (bLs inI))
 (hSDist : S (aB aDs)=aE (List.ofFn dist))
 (hSPar : S (aB aPr)=aE (List.ofFn par))
 (hS8 : S (.arr 8)=[]) (hS9 : S (.arr 9)=[])
 (hReg : aRB S (m+1)) :
 let outI:=match best.1 with
  | none=>inI
  | some t=>flipChain dist par (dist t) t inI
 ∃ (t : ℕ) (v' : RS) (S' : Bank→ List Sym),t≤ 200*(m+2) ^ 3 ∧S' (aB aI)=aE (bLs outI) ∧S' (.arr 8)=[]∧S' (.arr 9)=[] ∧aRB S' (m+1) ∧(∀ k,k≠aB aI→ k≠.arr 8→ k≠.arr 9→ k≠.reg rH→ k≠.reg rG → k≠.reg rC→ k≠.reg rF→ k≠.reg rI→ k≠.reg rA→ k≠.reg rB→ S' k=S k) ∧PE pFlipChain t (v,S) (v',S'):=by
 intro outI
 have hlenD : (aE (List.ofFn dist)).length≤ (m+1)*(m+2) :=
  (arrEnc_ofFn_length_le dist (m+1) hdist).trans (nMR _ (by omega))
 have hlenP : (aE (List.ofFn par)).length≤ (m+1)*(m+2) :=
  (arrEnc_ofFn_length_le par (m+1) fun i=>(hpar i).trans (by omega)).trans (nMR _ (by omega))
 have h140 : 140*((m+1)*(m+2))=140*(m+1)*(m+2):=by ring
 obtain ⟨t1,v1,ht1,_,_,he1⟩:=epCR (by decide : rM≠rH) m v S hSM
 let S1:=update (update S (.reg rH) (un0 m)) (.arr 9) []
 let S2:=update S1 (.reg rH) (un0 (m+1))
 have he2 : PE (pInc rH) 1 (v1,S1) (v1,S2):=epIn rH m v1 S1 (by simp [S1])
 have hS2_D : S2 (.reg rD)=un0 best.2:=by simp [S2,S1,hSD]
 have hS2_H : S2 (.reg rH)=un0 (m+1):=by simp [S2]
 have hS2_8 : S2 (.arr 8)=[]:=by simp [S2,S1,hS8]
 have hS2_9 : S2 (.arr 9)=[]:=by simp [S2,S1]
 obtain ⟨t3,v3,ht3,_,hf23,he3⟩:=epCm (by decide : rD≠rH) best.2 (m+1) v1 S2 hS2_D hS2_H
 have hS2_eq : update (update S2 (.arr 8) []) (.arr 9) []=S2:=by
  funext j
  by_cases h9 : j=.arr 9
  · subst h9; simp [hS2_9]
  · by_cases h8 : j=.arr 8
    · subst h8; simp [hS2_8,h9]
    · simp [h8,h9]
 rw [hS2_eq] at he3
 rw [hS9] at ht1; rw [hS2_8,hS2_9] at ht3
 simp only [length_nil] at ht1 ht3
 cases hb1 : best.1 with
 | none =>
  have hb2 : best.2=m+1:=hbest_none hb1
  have hf23f : v3.f2=false:=by simp [hf23,hb2]
  have htot : t1+(1+(t3+(1+1)))≤ 200*(m+2) ^ 3:=by
   have:=hReg rH
   have hcb : 200*(m+2) ^ 3=200*m ^ 3+1200*m ^ 2+2400*m+1600:=by ring
   have : 0≤ m ^ 3:=Nat.zero_le _; have : 0≤ m ^ 2:=Nat.zero_le _; omega
  refine ⟨t1+(1+(t3+(1+1))),v3,S2,htot,
   by simp [outI,hb1,S2,S1,aNR aI rH,aN9 aI,hSInI],hS2_8,hS2_9,?_,?_,pS he1 (pS he2 (pS he3 (cond_false hf23f (Prog.Exec.skip (v3,S2)))))⟩
  · intro r
    by_cases hH : r=rH
    · subst hH; rw [hS2_H,unL]
    · simp [S2,S1,hH,hReg r]
  · intro k hI h8 h9 hH _ _ _ _ _ _; simp [S2,S1,h9,hH]
 | some t =>
  obtain ⟨hbd,hblt⟩:=hbest_some t hb1
  have hf23t : v3.f2=true:=by simp [hf23,hblt]
  let K:=dist t
  have hK_le : K≤ m:=by omega
  obtain ⟨t4,v4,ht4,_,_,he4⟩:=epCR (by decide : rD≠rG) K v3 S2 (by rw [hS2_D,hbd])
  let S4:=update (update S2 (.reg rG) (un0 K)) (.arr 9) []
  let S5:=update S4 (.reg rG) (un0 (K+1))
  have he5 : PE (pInc rG) 1 (v4,S4) (v4,S5):=epIn rG K v4 S4 (by simp [S4])
  have hS5_E : S5 (.reg rE)=un0 t.val:=by simp [S5,S4,S2,S1,hSE,hb1]
  obtain ⟨t6,v6,ht6,_,_,he6⟩:=epCR (by decide : rE≠rC) t.val v4 S5 hS5_E
  let S6:=update (update S5 (.reg rC) (un0 t.val)) (.arr 9) []
  obtain ⟨t7,v7,ht7,_,_,he7⟩:=epSZ rF v6 S6
  let S7:=update S6 (.reg rF) (un0 0)
  let S8:=update S7 (.reg rF) (un0 1)
  have he8 : PE (pInc rF) 1 (v7,S7) (v7,S8):=epIn rF 0 v7 S7 (by simp [S7])
  have hS8_G : S8 (.reg rG)=un0 (K+1):=by simp [S8,S7,S6,S5]
  have hS8_C : S8 (.reg rC)=un0 t.val:=by simp [S8,S7,S6]
  have hS8_F : S8 (.reg rF)=un0 1:=by simp [S8]
  have hS8_8 : S8 (.arr 8)=[]:=by simp [S8,S7,S6,S5,S4,hS2_8]
  have hS8_9 : S8 (.arr 9)=[]:=by simp [S8,S7,S6]
  have hS8_reg : aRB S8 (m+1):=by
   intro r
   by_cases hF : r=rF
   · subst hF; rw [hS8_F,unL]; omega
   · by_cases hC' : r=rC
     · subst hC'; rw [hS8_C,unL]; exact le_of_lt (t.isLt.trans (by omega))
     · by_cases hG : r=rG
       · subst hG; rw [hS8_G,unL]; omega
       · by_cases hH : r=rH
         · subst hH; simp [S8,S7,S6,S5,S4,hS2_H,unL]
         · simp [S8,S7,S6,S5,S4,S2,S1,hF,hC',hG,hH,hReg r]
  let Inv : ℕ→ (Bank→ List Sym)→ Prop:=fun s Ss =>
   ∃ (active : Bool) (cur : Fin m) (curI : Fin m→ Bool),Ss (.reg rF)=un0 (if active then 1 else 0) ∧Ss (.reg rC)=un0 cur.val ∧Ss (aB aI)=aE (bLs curI) ∧(if active=true∧s≤ K then flipChain dist par (K - s) cur curI else curI) =
    flipChain dist par K t inI ∧
    aRB Ss (m+1) ∧(∀ j,j≠aB aI→ j≠.arr 8→ j≠.arr 9→ j≠.reg rH→ j≠.reg rG → j≠.reg rC→ j≠.reg rF→ j≠.reg rI→ j≠.reg rA→ j≠.reg rB→ Ss j=S j)
  have hInit : Inv 0 (update (update (update S8
   (.reg rI) (un0 0)) (.arr 8) []) (.arr 9) []):=by
   refine ⟨true,t,inI,by simp [hS8_F],by simp [hS8_C],
    by simp [aN8 aI,aN9 aI,aNR aI rI,S8,S7,S6,S5,S4,S2,S1,aNR aI rF,aNR aI rC,aNR aI rG,aNR aI rH,hSInI],
    by simp,fun r=>by
     by_cases hI : r=rI
     · subst hI; simp [un0]
     · simp [hI,hS8_reg r],
    fun j hI h8 h9 hH hG hC' hF hI' _ _=>by simp [S8,S7,S6,S5,S4,S2,S1,h8,h9,hH,hG,hC',hF,hI']⟩
  let StepB:=140*(m+1)*(m+2)+250*(m+1)+200
  obtain ⟨t9,v9,S9,ht9,hInv9,_,_,hS9_8,hS9_9,he9⟩ :=
   epFor (by decide : rI≠rG) pFlipChainBody (K+1) StepB Inv v7 S8 hS8_G hInit (by
    intro s hs vs Ss hInv hsi hsg hs8 hs9
    rcases hInv with ⟨active,cur,curI,hSs_F,hSs_C,hSs_I,hgold,hSs_reg,hSs_fr⟩
    have hSs_M : Ss (.reg rM)=un0 m:=by
     rw [hSs_fr _ d0 d0 d0 d0 d0
      d0 d0 d0 d0 d0,hSM]
    have hSs_Dist : Ss (aB aDs)=aE (List.ofFn dist):=by
     rw [hSs_fr _ d0 (aN8 aDs) (aN9 aDs) (aNR aDs rH)
      (aNR aDs rG) (aNR aDs rC) (aNR aDs rF)
      (aNR aDs rI) (aNR aDs rA) (aNR aDs rB),hSDist]
    have hSs_Par : Ss (aB aPr)=aE (List.ofFn par):=by
     rw [hSs_fr _ d0 (aN8 aPr) (aN9 aPr) (aNR aPr rH)
      (aNR aPr rG) (aNR aPr rC) (aNR aPr rF)
      (aNR aPr rI) (aNR aPr rA) (aNR aPr rB),hSPar]
    obtain ⟨vz,hf1z,hez⟩:=epNZ rF (if active then 1 else 0) vs Ss hSs_F
    cases hact : active with
    | false =>
     subst hact
     have hf1zf : vz.f1=false:=by simp [hf1z]
     refine ⟨1+(1+1),vz,Ss,by dsimp only [StepB]; omega,hsi,hsg,hs8,hs9,?_,pS hez (cond_false hf1zf (Prog.Exec.skip (vz,Ss)))⟩
     refine ⟨false,cur,curI,by simp [hSs_F],by simp [hSs_C],
      by simp [aNR aI rI,hSs_I],by simpa using hgold,
      fun r=>by
       by_cases hI : r=rI
       · subst hI; simp [unL]; omega
       · simp [hI,hSs_reg r],
      fun j hI h8 h9 hH hG hC' hF hI' hA hB=>by simp [hI',hSs_fr j hI h8 h9 hH hG hC' hF hI' hA hB]⟩
    | true =>
     subst hact
     have hf1zt : vz.f1=true:=by simp [hf1z]
     have hlenCI : (aE (bLs curI)).length≤ 2*(m+1) :=
      (arrEnc_boolList_length_le curI).trans (by omega)
     obtain ⟨ta,va,hta,_,_,hea⟩:=epGA aI (by decide : rC≠rA) (bLs curI) cur.val
      (by simp [bLL]) vz Ss hSs_I hSs_C
     let Sa:=update (update (update Ss
      (.reg rA) (un0 ((bLs curI)[cur.val]'(by simp [bLL])))) (.arr 8) []) (.arr 9) []
     have hSa_A : Sa (.reg rA)=un0 (if curI cur then 1 else 0):=by simp [Sa,bLs,List.getElem_ofFn]
     obtain ⟨vb,hf1b,heb⟩:=epNZ rA (if curI cur then 1 else 0) va Sa hSa_A
     let newVal : ℕ:=if !curI cur then 1 else 0
     let Sb:=update Sa (.reg rA) (un0 newVal)
     have hflipA : ∃ (tf : ℕ) (vf : RS),tf≤ 8 ∧PE (cd (fun st=>st.f1) (pSetZero rA) (pInc rA)) tf (vb,Sa) (vf,Sb):=by
      cases hc : curI cur with
      | true =>
       obtain ⟨tz,vz',htz,_,_,hez'⟩:=epSZ rA vb Sa
       simp only [hSa_A,hc,↓reduceIte,unL] at htz
       have hf1bt' : vb.f1=true:=by simp [hf1b,hc]
       refine ⟨1+tz,vz',by omega,cond_true hf1bt' ?_⟩
       simpa [Sb,newVal,hc] using hez'
      | false =>
       have hf1bf' : vb.f1=false:=by simp [hf1b,hc]
       refine ⟨1+1,vb,by omega,cond_false hf1bf' ?_⟩
       simpa [Sb,newVal,hc] using epIn rA 0 vb Sa (by simp [hSa_A,hc])
     obtain ⟨tf,vf,htf,hef⟩:=hflipA
     let curI' : Fin m→ Bool:=fun x=>if x=cur then !curI x else curI x
     have hSb_I : Sb (aB aI)=aE (bLs curI):=by
      simp [Sb,Sa,aNR aI rA,aN8 aI,aN9 aI,hSs_I]
     have hSb_C : Sb (.reg rC)=un0 cur.val:=by simp [Sb,Sa,hSs_C]
     have hSb_A : Sb (.reg rA)=un0 newVal:=by simp [Sb]
     obtain ⟨tsw,vsw,htsw,_,_,hesw⟩:=epSA aI (by decide : rC≠rA) (bLs curI) cur.val newVal
      (by simp [bLL]) vf Sb hSb_I hSb_C hSb_A
     let Ssw:=update (update (update Sb
      (aB aI) (aE ((bLs curI).set cur.val newVal))) (.arr 8) []) (.arr 9) []
     have hSsw_I : Ssw (aB aI)=aE (bLs curI'):=by
      simp only [Ssw,uNe (aN9 aI),uNe (aN8 aI),uSf,newVal]
      rw [boolList_set]
      congr 2; funext x; by_cases hx : x=cur <;> simp [curI',hx]
     have hSsw_Dist : Ssw (aB aDs)=aE (List.ofFn dist):=by
      simp [Ssw,Sb,Sa,aN8 aDs,aN9 aDs,aNR aDs rA,show aB aDs≠aB aI by decide,hSs_Dist]
     have hSsw_C : Ssw (.reg rC)=un0 cur.val:=by simp [Ssw,rNA rC aI,hSb_C]
     obtain ⟨td,vd,htd,_,_,hed⟩:=epGA aDs (by decide : rC≠rB) (List.ofFn dist) cur.val
      (by simp) vsw Ssw hSsw_Dist hSsw_C
     let Sd:=update (update (update Ssw
      (.reg rB) (un0 ((List.ofFn dist)[cur.val]'(by simp)))) (.arr 8) []) (.arr 9) []
     have hSd_B : Sd (.reg rB)=un0 (dist cur):=by simp [Sd]
     obtain ⟨ve,hf1e,hee⟩:=epNZ rB (dist cur) vd Sd hSd_B
     have hSb_8 : Sb (.arr 8)=[]:=by simp [Sb,Sa]
     have hSb_9 : Sb (.arr 9)=[]:=by simp [Sb,Sa]
     have hSsw_8 : Ssw (.arr 8)=[]:=by simp [Ssw]
     have hSsw_9 : Ssw (.arr 9)=[]:=by simp [Ssw]
     have hSsw_B_len : (Ssw (.reg rB)).length≤ m+1:=by
      simp [Ssw,Sb,Sa,rNA rB aI,hSs_reg rB]
     have hSs_A_len : (Ss (.reg rA)).length≤ m+1:=hSs_reg rA
     rw [hs8,hs9] at hta; rw [hSb_8,hSb_9] at htsw; rw [hSsw_8,hSsw_9] at htd
     simp only [length_nil,bLL,List.length_ofFn] at hta htsw htd
     have hs_le_K : s≤ K:=by omega
     have hgold_s : flipChain dist par (K - s) cur curI=flipChain dist par K t inI:=by
      simpa [hs_le_K] using hgold
     have hnew_val_le : newVal≤ 1:=by dsimp only [newVal]; split_ifs <;> omega
     by_cases hd0 : dist cur=0
     · have hf1ef : ve.f1=false:=by simp [hf1e,hd0]
       obtain ⟨tz,vz',htz,_,_,hez'⟩:=epSZ rF ve Sd
       let Sz:=update Sd (.reg rF) (un0 0)
       have hSd_F_len : (Sd (.reg rF)).length≤ m+1:=by
        simp [Sd,Ssw,Sb,Sa,rNA rF aI,hSs_reg rF]
       have hStep_t : 1+(1+(ta+(1+(tf+(tsw+(td+(1+(1+tz))))))))≤ StepB:=by
        dsimp only [StepB]; omega
       have hgold_next : (if false=true∧s+1≤ K then flipChain dist par (K - (s+1)) cur curI' else curI') =
        flipChain dist par K t inI:=by
        simp only [Bool.false_eq_true,false_and,↓reduceIte]
        rw [← hgold_s]
        cases hksub : K - s with
        | zero=>rfl
        | succ r=>simp [flipChain,hd0,curI']
       refine ⟨1+(1+(ta+(1+(tf+(tsw+(td+(1+(1+tz)))))))),vz',Sz,hStep_t,
        by simp [Sz,Sd,Ssw,Sb,Sa,rNA rI aI,hsi],
        by simp [Sz,Sd,Ssw,Sb,Sa,rNA rG aI,hsg],
        by simp [Sz,Sd],by simp [Sz,Sd],?_,pS hez (cond_true hf1zt
         (pS hea (pS heb (pS hef (pS hesw
          (pS hed (pS hee (cond_false hf1ef hez'))))))))⟩
       refine ⟨false,cur,curI',by simp [Sz],by simp [Sz,Sd,hSsw_C],
        by simp [aNR aI rI,Sz,Sd,aNR aI rF,aN8 aI,aN9 aI,aNR aI rB,hSsw_I],hgold_next,
        fun r=>by
         by_cases hI : r=rI
         · subst hI; simp [unL]; omega
         · by_cases hF : r=rF
           · subst hF; simp [Sz,un0]
           · by_cases hB : r=rB
             · subst hB; simp [Sz,hSd_B,unL,hdist cur]
             · by_cases hA : r=rA
               · subst hA; rw [uNe (by decide : Bank.reg rA≠.reg rI)]
                 simp only [Sz,Sd,Ssw,uNe (by decide : Bank.reg rA≠.reg rF),uNe (by decide : Bank.reg rA≠.arr 9),uNe (by decide : Bank.reg rA≠.arr 8),uNe (by decide : Bank.reg rA≠.reg rB),uNe (rNA rA aI),hSb_A,unL]; omega
               · simp [Sz,Sd,Ssw,Sb,Sa,rNA r aI,hI,hF,hB,hA,hSs_reg r],
        fun j hI h8 h9 hH hG hC' hF hI' hA hB=>by
         simp [Sz,Sd,Ssw,Sb,Sa,hI,h8,h9,hF,hI',hA,hB,hSs_fr j hI h8 h9 hH hG hC' hF hI' hA hB]⟩
     · have hf1et : ve.f1=true:=by simp [hf1e,hd0]
       have hSd_Par : Sd (aB aPr)=aE (List.ofFn par):=by
        simp [Sd,Ssw,Sb,Sa,aN8 aPr,aN9 aPr,aNR aPr rB,aNR aPr rA,show aB aPr≠aB aI by decide,hSs_Par]
       have hSd_C : Sd (.reg rC)=un0 cur.val:=by simp [Sd,hSsw_C]
       obtain ⟨tp,vp,htp,_,_,hep⟩:=epGA aPr (by decide : rC≠rB) (List.ofFn par) cur.val
        (by simp) ve Sd hSd_Par hSd_C
       let Sp:=update (update (update Sd
        (.reg rB) (un0 ((List.ofFn par)[cur.val]'(by simp)))) (.arr 8) []) (.arr 9) []
       have hSp_B : Sp (.reg rB)=un0 (par cur):=by simp [Sp]
       have hSp_M : Sp (.reg rM)=un0 m:=by
        simp [Sp,Sd,Ssw,Sb,Sa,rNA rM aI,hSs_M]
       have hSp_8 : Sp (.arr 8)=[]:=by simp [Sp]
       have hSp_9 : Sp (.arr 9)=[]:=by simp [Sp]
       obtain ⟨tc,vc,htc,_,hf2c,hec⟩:=epCm (by decide : rB≠rM) (par cur) m vp Sp hSp_B hSp_M
       have hSp_eq : update (update Sp (.arr 8) []) (.arr 9) []=Sp:=by
        funext j
        by_cases h9 : j=.arr 9
        · subst h9; simp [hSp_9]
        · by_cases h8 : j=.arr 8
          · subst h8; simp [hSp_8,h9]
          · simp [h8,h9]
       rw [hSp_eq] at hec
       have hSd_8 : Sd (.arr 8)=[]:=by simp [Sd]
       have hSd_9 : Sd (.arr 9)=[]:=by simp [Sd]
       have hSd_B_len : (Sd (.reg rB)).length≤ m+1:=by rw [hSd_B,unL]; exact hdist cur
       rw [hSd_8,hSd_9] at htp; rw [hSp_8,hSp_9] at htc
       simp only [length_nil,List.length_ofFn] at htp htc
       by_cases hpar_lt : par cur < m
       · have hf2ct : vc.f2=true:=by simp [hf2c,hpar_lt]
         obtain ⟨tpc,vpc,htpc,_,_,hepc⟩:=epCR (by decide : rB≠rC) (par cur) vc Sp hSp_B
         let Spc:=update (update Sp (.reg rC) (un0 (par cur))) (.arr 9) []
         have hSp_C_len : (Sp (.reg rC)).length≤ m+1:=by simp [Sp,hSd_C,unL]; exact le_of_lt (cur.isLt.trans (by omega))
         rw [hSp_9] at htpc; simp only [length_nil] at htpc
         have hStep_t : 1+(1+(ta+(1+(tf+(tsw+(td+(1+(1+(tp+(tc+(1+tpc)))))))))))≤ StepB:=by
          have:=hpar cur; dsimp only [StepB]; omega
         have hgold_next : (if true=true∧s+1≤ K then
          flipChain dist par (K - (s+1)) ⟨par cur,hpar_lt⟩ curI' else curI') =
          flipChain dist par K t inI:=by
          rw [← hgold_s]
          by_cases hs1 : s+1≤ K
          · have hsub : K - s=(K - (s+1))+1:=by omega
            simp only [true_and,hs1,↓reduceIte,hsub,flipChain,hd0,hpar_lt,↓reduceDIte,curI']
          · have hsub : K - s=0:=by omega
            simp [hs1,hsub,flipChain,curI']
         refine ⟨1+(1+(ta+(1+(tf+(tsw+(td+(1+(1+(tp+(tc+(1+tpc))))))))))),vpc,Spc,hStep_t,
          by simp [Spc,Sp,Sd,Ssw,Sb,Sa,rNA rI aI,hsi],
          by simp [Spc,Sp,Sd,Ssw,Sb,Sa,rNA rG aI,hsg],
          by simp [Spc,Sp],by simp [Spc],?_,pS hez (cond_true hf1zt
           (pS hea (pS heb (pS hef (pS hesw
            (pS hed (pS hee (cond_true hf1et
             (pS hep (pS hec (cond_true hf2ct hepc)))))))))))⟩
         refine ⟨true,⟨par cur,hpar_lt⟩,curI',
          by simp [Spc,Sp,Sd,Ssw,Sb,Sa,rNA rF aI,hSs_F],
          by simp [Spc],
          by simp [aNR aI rI,Spc,Sp,Sd,aN9 aI,aN8 aI,aNR aI rC,aNR aI rB,hSsw_I],hgold_next,
          fun r=>by
           by_cases hI : r=rI
           · subst hI; simp [unL]; omega
           · by_cases hC' : r=rC
             · subst hC'; simp [Spc,unL]; omega
             · by_cases hB : r=rB
               · subst hB; simp [Spc,hSp_B,unL]; omega
               · by_cases hA : r=rA
                 · subst hA; rw [uNe (by decide : Bank.reg rA≠.reg rI)]
                   simp only [Spc,Sp,Sd,Ssw,uNe (by decide : Bank.reg rA≠.arr 9),uNe (by decide : Bank.reg rA≠.reg rC),uNe (by decide : Bank.reg rA≠.arr 8),uNe (by decide : Bank.reg rA≠.reg rB),uNe (rNA rA aI),hSb_A,unL]; omega
                 · simp [Spc,Sp,Sd,Ssw,Sb,Sa,rNA r aI,hI,hC',hB,hA,hSs_reg r],
          fun j hI h8 h9 hH hG hC' hF hI' hA hB=>by
           simp [Spc,Sp,Sd,Ssw,Sb,Sa,hI,h8,h9,hC',hI',hA,hB,hSs_fr j hI h8 h9 hH hG hC' hF hI' hA hB]⟩
       · have hf2cf : vc.f2=false:=by simp [hf2c,hpar_lt]
         obtain ⟨tz,vz',htz,_,_,hez'⟩:=epSZ rF vc Sp
         let Sz:=update Sp (.reg rF) (un0 0)
         have hSp_F_len : (Sp (.reg rF)).length≤ m+1:=by
          simp [Sp,Sd,Ssw,Sb,Sa,rNA rF aI,hSs_reg rF]
         have hStep_t : 1+(1+(ta+(1+(tf+(tsw+(td+(1+(1+(tp+(tc+(1+tz)))))))))))≤ StepB:=by
          have:=hpar cur; dsimp only [StepB]; omega
         have hgold_next : (if false=true∧s+1≤ K then
          flipChain dist par (K - (s+1)) cur curI' else curI') =
          flipChain dist par K t inI:=by
          simp only [Bool.false_eq_true,false_and,↓reduceIte]
          rw [← hgold_s]
          cases hksub : K - s with
          | zero=>rfl
          | succ r=>simp [flipChain,hd0,hpar_lt,curI']
         refine ⟨1+(1+(ta+(1+(tf+(tsw+(td+(1+(1+(tp+(tc+(1+tz))))))))))),vz',Sz,hStep_t,
          by simp [Sz,Sp,Sd,Ssw,Sb,Sa,rNA rI aI,hsi],
          by simp [Sz,Sp,Sd,Ssw,Sb,Sa,rNA rG aI,hsg],
          by simp [Sz,Sp],by simp [Sz,Sp],?_,pS hez (cond_true hf1zt
           (pS hea (pS heb (pS hef (pS hesw
            (pS hed (pS hee (cond_true hf1et
             (pS hep (pS hec (cond_false hf2cf hez')))))))))))⟩
         refine ⟨false,cur,curI',by simp [Sz],by simp [Sz,Sp,hSd_C],
          by simp [aNR aI rI,Sz,Sp,Sd,aN9 aI,aN8 aI,aNR aI rF,aNR aI rB,hSsw_I],hgold_next,
          fun r=>by
           by_cases hI : r=rI
           · subst hI; simp [unL]; omega
           · by_cases hF : r=rF
             · subst hF; simp [Sz,un0]
             · by_cases hB : r=rB
               · subst hB; simp [Sz,hSp_B,unL]; exact (hpar cur).trans (by omega)
               · by_cases hA : r=rA
                 · subst hA; rw [uNe (by decide : Bank.reg rA≠.reg rI)]
                   simp only [Sz,Sp,Sd,Ssw,uNe (by decide : Bank.reg rA≠.reg rF),uNe (by decide : Bank.reg rA≠.arr 9),uNe (by decide : Bank.reg rA≠.arr 8),uNe (by decide : Bank.reg rA≠.reg rB),uNe (rNA rA aI),hSb_A,unL]; omega
                 · simp [Sz,Sp,Sd,Ssw,Sb,Sa,rNA r aI,hI,hF,hB,hA,hSs_reg r],
          fun j hI h8 h9 hH hG hC' hF hI' hA hB=>by
           simp [Sz,Sp,Sd,Ssw,Sb,Sa,hI,h8,h9,hF,hI',hA,hB,hSs_fr j hI h8 h9 hH hG hC' hF hI' hA hB]⟩)
  rcases hInv9 with ⟨_,_,curI_f,_,_,hS9_I,hgold_f,hS9_reg,hS9_fr⟩
  have hcurI_eq : curI_f=outI:=by
   have h1 : ¬ (K+1≤ K):=by omega
   simpa [outI,hb1,K,h1] using hgold_f
  have hS5_9 : S5 (.arr 9)=[]:=by simp [S5,S4]
  have hS5_C_len : (S5 (.reg rC)).length≤ m+1:=by simp [S5,S4,S2,S1,hReg rC]
  have hS6_F_len : (S6 (.reg rF)).length≤ m+1:=by simp [S6,S5,S4,S2,S1,hReg rF]
  have hS2_G_len : (S2 (.reg rG)).length≤ m+1:=by simp [S2,S1,hReg rG]
  rw [hS2_9] at ht4; rw [hS5_9] at ht6; rw [hS8_8,hS8_9] at ht9
  simp only [length_nil] at ht4 ht6 ht9
  have htot : t1+(1+(t3+(1+(t4+(1+(t6+(t7+(1+t9))))))))≤ 200*(m+2) ^ 3:=by
   have:=hReg rH; have:=hS8_reg rI; have:=t.isLt
   dsimp only [StepB] at ht9
   have hmul : (K+1)*(140*(m+1)*(m+2)+250*(m+1)+200+30*(K+1)+25) ≤
    (m+1)*(140*(m+1)*(m+2)+250*(m+1)+200+30*(m+1)+25) :=
    Nat.mul_le_mul (by omega) (by omega)
   have hpoly : (9*m+3*(m+1)+10)+1+(30*(m+1)+20)+1 +(9*m+3*(m+1)+10)+1+(9*m+3*(m+1)+10)+(3*(m+1)+2)+1 +((m+1)*(140*(m+1)*(m+2)+250*(m+1)+200+30*(m+1)+25)+15*(m+1)+3*(m+1)+30) ≤
    200*(m+2) ^ 3:=by
    have h1 : (9*m+3*(m+1)+10)+1+(30*(m+1)+20)+1 +(9*m+3*(m+1)+10)+1+(9*m+3*(m+1)+10)+(3*(m+1)+2)+1 +((m+1)*(140*(m+1)*(m+2)+250*(m+1)+200+30*(m+1)+25)+15*(m+1)+3*(m+1)+30) =
     140*m ^ 3+840*m ^ 2+1572*m+931:=by ring
    have h2 : 200*(m+2) ^ 3=200*m ^ 3+1200*m ^ 2+2400*m+1600:=by ring
    rw [h1,h2]; have : 0≤ m ^ 3:=Nat.zero_le _; have : 0≤ m ^ 2:=Nat.zero_le _; omega
   omega
  exact ⟨t1+(1+(t3+(1+(t4+(1+(t6+(t7+(1+t9)))))))),v9,S9,htot,
   by rw [hS9_I,hcurI_eq],hS9_8,hS9_9,hS9_reg,hS9_fr,pS he1 (pS he2 (pS he3 (cond_true hf23t
    (pS he4 (pS he5 (pS he6 (pS he7 (pS he8 he9))))))))⟩
lemma bfsRun_bounds {n m : ℕ} (U V C : Fin m→ ℕ) (inI : Fin m→ Bool) :
 let res:=bRn n U V C inI (cId n U V inI)
 (∀ x : Fin m,res.1 x≤ m+1)∧(∀ x : Fin m,res.2 x≤ m):=by
 have hrelax : ∀ (d : ℕ) (hd : d < m) (u : Fin m) (st : (Fin m→ ℕ) × (Fin m→ ℕ)),(∀ x,st.1 x≤ m+1)→ (∀ x,st.2 x≤ m) →
  let st':=bfsRelaxFrom n U V C inI (cId n U V inI) d u st
  (∀ x,st'.1 x≤ m+1)∧(∀ x,st'.2 x≤ m):=by
  intro d hd u st h1 h2
  have hfold : ∀ (P : Fin m→ (Fin m→ ℕ) × (Fin m→ ℕ)→ Prop) [∀ x s,Decidable (P x s)]
   (L : List (Fin m)) (s : (Fin m→ ℕ) × (Fin m→ ℕ)),(∀ x,s.1 x≤ m+1)→ (∀ x,s.2 x≤ m) →
   let s':=L.foldl (fun (cur : (Fin m→ ℕ) × (Fin m→ ℕ)) a =>
    if P a cur then (fun x=>if x=a then d+1 else cur.1 x,fun x=>if x=a then u.val else cur.2 x)
    else cur) s
   (∀ x,s'.1 x≤ m+1)∧(∀ x,s'.2 x≤ m):=by
   intro P _ L
   induction L with
   | nil=>intro s hs1 hs2; exact ⟨hs1,hs2⟩
   | cons a rest ih =>
    intro s hs1 hs2; dsimp only [List.foldl_cons]
    split_ifs
    · exact ih _ (fun x=>by dsimp only; split_ifs <;> [omega; exact hs1 x])
       (fun x=>by dsimp only; split_ifs <;> [exact le_of_lt u.isLt; exact hs2 x])
    · exact ih s hs1 hs2
  unfold bfsRelaxFrom
  split_ifs with hdu hiu
  · exact hfold (fun a cur=>inI a=true∧C u=C a∧cur.1 a=m+1) (List.finRange m) st h1 h2
  · classical
    have heq : (List.finRange m).foldl (fun (s : (Fin m→ ℕ) × (Fin m→ ℕ)) b =>
     if hU : U b < n then if hV : V b < n then
      if inI b=false∧cId n U V inI ⟨U b,hU⟩=cId n U V inI ⟨V b,hV⟩ ∧cId n U V (eraseEdge inI u) ⟨U b,hU⟩≠cId n U V (eraseEdge inI u) ⟨V b,hV⟩ ∧s.1 b=m+1 then
       (fun x=>if x=b then d+1 else s.1 x,fun x=>if x=b then u.val else s.2 x)
      else s else s else s) st =
     (List.finRange m).foldl (fun (s : (Fin m→ ℕ) × (Fin m→ ℕ)) b =>
      if (∃ (hU : U b < n) (hV : V b < n),inI b=false ∧cId n U V inI ⟨U b,hU⟩=cId n U V inI ⟨V b,hV⟩ ∧cId n U V (eraseEdge inI u) ⟨U b,hU⟩≠cId n U V (eraseEdge inI u) ⟨V b,hV⟩ ∧s.1 b=m+1) then
       (fun x=>if x=b then d+1 else s.1 x,fun x=>if x=b then u.val else s.2 x)
      else s) st:=by
     congr 1; funext s b
     by_cases hU : U b < n
     · by_cases hV : V b < n
       · rw [dif_pos hU,dif_pos hV]
         by_cases hc : inI b=false∧cId n U V inI ⟨U b,hU⟩=cId n U V inI ⟨V b,hV⟩ ∧cId n U V (eraseEdge inI u) ⟨U b,hU⟩≠cId n U V (eraseEdge inI u) ⟨V b,hV⟩ ∧s.1 b=m+1
         · rw [if_pos hc,if_pos ⟨hU,hV,hc⟩]
         · rw [if_neg hc,if_neg (fun ⟨_,_,h⟩=>hc h)]
       · rw [dif_pos hU,dif_neg hV,if_neg (fun ⟨_,hv,_⟩=>hV hv)]
     · rw [dif_neg hU,if_neg (fun ⟨hu,_⟩=>hU hu)]
    rw [heq]; exact hfold _ (List.finRange m) st h1 h2
  · exact ⟨h1,h2⟩
 have haux : ∀ d≤ m,
  let st:=bfsRunAux n U V C inI (cId n U V inI) d
  (∀ x : Fin m,st.1 x≤ m+1)∧(∀ x : Fin m,st.2 x≤ m):=by
  intro d
  induction d with
  | zero =>
   intro _
   exact ⟨fun x=>by unfold bfsRunAux bfsInit; dsimp only; split_ifs <;> omega,
    fun _=>by unfold bfsRunAux bfsInit; exact le_rfl⟩
  | succ d ih =>
   intro hd
   have hb:=ih (by omega)
   have hlv : ∀ (L : List (Fin m)) (s : (Fin m→ ℕ) × (Fin m→ ℕ)),(∀ x,s.1 x≤ m+1)→ (∀ x,s.2 x≤ m) →
    let s':=L.foldl (fun cur u=>bfsRelaxFrom n U V C inI (cId n U V inI) d u cur) s
    (∀ x,s'.1 x≤ m+1)∧(∀ x,s'.2 x≤ m):=by
    intro L; induction L with
    | nil=>intro s h1 h2; exact ⟨h1,h2⟩
    | cons u rest ihr =>
     intro s h1 h2; dsimp only [List.foldl_cons]
     have hr:=hrelax d (by omega) u s h1 h2
     exact ihr _ hr.1 hr.2
   exact hlv (List.finRange m) _ hb.1 hb.2
 exact haux m le_rfl
def pAugmentStep : MProg :=
 pCompId aCp ^ pBfsRun ^ pBestSink ^ pFlipChain
lemma exec_pAugmentStep {n m : ℕ} {U V C : Fin m→ ℕ}
 (hUV : ∀ i : Fin m,U i < n∧V i < n) (hC : ∀ i : Fin m,C i < m)
 (inI : Fin m→ Bool) (hnm : n≤ m+1)
 (v : RS) (S : Bank→ List Sym)
 (hSN : S (.reg rN)=un0 n) (hSM : S (.reg rM)=un0 m)
 (hSU : S (aB aU)=aE (List.ofFn U))
 (hSV : S (aB aV)=aE (List.ofFn V))
 (hSC : S (aB aC)=aE (List.ofFn C))
 (hSInI : S (aB aI)=aE (bLs inI))
 (hSComp_len : (S (aB aCp)).length≤ (m+1)*(m+2))
 (hSCompNo_len : (S (aB aCN)).length≤ (m+1)*(m+2))
 (hSDist_len : (S (aB aDs)).length≤ (m+1)*(m+2))
 (hSPar_len : (S (aB aPr)).length≤ (m+1)*(m+2))
 (hS8 : S (.arr 8)=[]) (hS9 : S (.arr 9)=[])
 (hReg : aRB S (m+1)) :
 ∃ (t : ℕ) (v' : RS) (S' : Bank→ List Sym),t≤ 1200*(m+2) ^ 6 ∧S' (aB aI)=aE (bLs (aSt n U V C inI)) ∧(S' (aB aCp)).length≤ (m+1)*(m+2) ∧(S' (aB aCN)).length≤ (m+1)*(m+2) ∧(S' (aB aDs)).length≤ (m+1)*(m+2) ∧(S' (aB aPr)).length≤ (m+1)*(m+2) ∧S' (.arr 8)=[]∧S' (.arr 9)=[] ∧aRB S' (m+1) ∧(∀ k,cSt k→ S' k=S k) ∧S' (.reg rIter)=S (.reg rIter) ∧PE pAugmentStep t (v,S) (v',S'):=by
 obtain ⟨t1,v1,S1,ht1,hS1_Comp,hS1_8,hS1_9,hS1_cReg,hS1_fr,he1⟩ :=
  exec_pCompId (dAr:=aCp) d0 d0 d0 hUV inI (m+1) hnm (by omega)
   v S hSN hSM hSU hSV hSInI hSComp_len hS8 hS9 (compRegsBounded_of_all hReg)
 have hS1_static : ∀ k,cSt k→ S1 k=S k:=fun k hk =>
  hS1_fr k (coreStatic_to_compIdPreserved (Or.inl rfl) hk)
 have hS1_reg : aRB S1 (m+1):=by
  intro r
  by_cases hF : r=rF
  · subst hF; exact hS1_cReg.1
  · by_cases hJ : r=rJ
    · subst hJ; exact hS1_cReg.2.1
    · by_cases hA : r=rA
      · subst hA; exact hS1_cReg.2.2.1
      · by_cases hB : r=rB
        · subst hB; exact hS1_cReg.2.2.2.1
        · by_cases hC' : r=rC
          · subst hC'; exact hS1_cReg.2.2.2.2.1
          · by_cases hD : r=rD
            · subst hD; exact hS1_cReg.2.2.2.2.2.1
            · by_cases hE : r=rE
              · subst hE; exact hS1_cReg.2.2.2.2.2.2
              · rw [hS1_fr (.reg r) ⟨rNA r aCp,reg_ne_arr r 8,reg_ne_arr r 9,
                 fun h=>hF (Bank.reg.inj h),fun h=>hJ (Bank.reg.inj h),fun h=>hA (Bank.reg.inj h),
                 fun h=>hB (Bank.reg.inj h),fun h=>hC' (Bank.reg.inj h),fun h=>hD (Bank.reg.inj h),
                 fun h=>hE (Bank.reg.inj h)⟩]
                exact hReg r
 have hS1_N : S1 (.reg rN)=un0 n:=by
  rw [hS1_static _ ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
   fun r hN _ h=>hN (Bank.reg.inj h).symm⟩,hSN]
 have hS1_M : S1 (.reg rM)=un0 m:=by
  rw [hS1_static _ ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
   fun r _ hM h=>hM (Bank.reg.inj h).symm⟩,hSM]
 have hS1_U : S1 (aB aU)=aE (List.ofFn U):=by
  rw [hS1_static _ ⟨by decide,by decide,by decide,by decide,by decide,aN8 aU,aN9 aU,fun r _ _=>aNR aU r⟩,hSU]
 have hS1_V : S1 (aB aV)=aE (List.ofFn V):=by
  rw [hS1_static _ ⟨by decide,by decide,by decide,by decide,by decide,aN8 aV,aN9 aV,fun r _ _=>aNR aV r⟩,hSV]
 have hS1_C : S1 (aB aC)=aE (List.ofFn C):=by
  rw [hS1_static _ ⟨by decide,by decide,by decide,by decide,by decide,aN8 aC,aN9 aC,fun r _ _=>aNR aC r⟩,hSC]
 have hS1_InI : S1 (aB aI)=aE (bLs inI):=by
  rw [hS1_fr _ ⟨by decide,aN8 aI,aN9 aI,by decide,by decide,by decide,
   by decide,by decide,by decide,by decide⟩,hSInI]
 have hS1_Cno : (S1 (aB aCN)).length≤ (m+1)*(m+2):=by
  rw [hS1_fr _ ⟨by decide,aN8 aCN,aN9 aCN,by decide,by decide,by decide,
   by decide,by decide,by decide,by decide⟩]; exact hSCompNo_len
 have hS1_Dist : (S1 (aB aDs)).length≤ (m+1)*(m+2):=by
  rw [hS1_fr _ ⟨by decide,aN8 aDs,aN9 aDs,by decide,by decide,by decide,
   by decide,by decide,by decide,by decide⟩]; exact hSDist_len
 have hS1_Par : (S1 (aB aPr)).length≤ (m+1)*(m+2):=by
  rw [hS1_fr _ ⟨by decide,aN8 aPr,aN9 aPr,by decide,by decide,by decide,
   by decide,by decide,by decide,by decide⟩]; exact hSPar_len
 have hS1_Iter : S1 (.reg rIter)=S (.reg rIter) :=
  hS1_fr _ ⟨by decide,by decide,by decide,by decide,by decide,by decide,
   by decide,by decide,by decide,by decide⟩
 let res:=bRn n U V C inI (cId n U V inI)
 obtain ⟨t2,v2,S2,ht2,hS2_D,hS2_P,hS2_I,hS2_Cno,hS2_8,hS2_9,hS2_reg,hS2_static,hS2_Iter,hS2_Comp,he2⟩ :=
  exec_pBfsRun hUV hC inI hnm v1 S1 hS1_N hS1_M hS1_U hS1_V hS1_C hS1_InI hS1_Comp
   hS1_Cno hS1_Dist hS1_Par hS1_8 hS1_9 hS1_reg
 have hres_bnd:=bfsRun_bounds (n:=n) U V C inI
 have hS2_M : S2 (.reg rM)=un0 m:=by
  rw [hS2_static _ ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
   fun r _ hM h=>hM (Bank.reg.inj h).symm⟩,hS1_M]
 have hS2_C : S2 (aB aC)=aE (List.ofFn C):=by
  rw [hS2_static _ ⟨by decide,by decide,by decide,by decide,by decide,aN8 aC,aN9 aC,fun r _ _=>aNR aC r⟩,hS1_C]
 let best:=(List.finRange m).foldl (bestSinkStep C inI res.1) (none,m+1)
 have hbest_sp:=bestSinkFold_spec C inI res.1 (List.finRange m)
 obtain ⟨t3,v3,S3,ht3,hS3_D,hS3_E,hS3_8,hS3_9,hS3_reg,hS3_fr,he3⟩ :=
  exec_pBestSink hC inI res.1 hres_bnd.1 v2 S2 hS2_M hS2_I hS2_C hS2_D hS2_8 hS2_9 hS2_reg
 have hS3_M : S3 (.reg rM)=un0 m:=by
  rw [hS3_fr _ d0 d0 d0 d0 d0
   d0 d0 d0 d0 d0,hS2_M]
 have hS3_I : S3 (aB aI)=aE (bLs inI):=by
  rw [hS3_fr _ (aN8 aI) (aN9 aI) (aNR aI rD) (aNR aI rE)
   (aNR aI rI) (aNR aI rF) (aNR aI rA) (aNR aI rB)
   (aNR aI rC) (aNR aI rJ),hS2_I]
 have hS3_Dist : S3 (aB aDs)=aE (List.ofFn res.1):=by
  rw [hS3_fr _ (aN8 aDs) (aN9 aDs) (aNR aDs rD) (aNR aDs rE)
   (aNR aDs rI) (aNR aDs rF) (aNR aDs rA) (aNR aDs rB)
   (aNR aDs rC) (aNR aDs rJ),hS2_D]
 have hS3_Par : S3 (aB aPr)=aE (List.ofFn res.2):=by
  rw [hS3_fr _ (aN8 aPr) (aN9 aPr) (aNR aPr rD) (aNR aPr rE)
   (aNR aPr rI) (aNR aPr rF) (aNR aPr rA) (aNR aPr rB)
   (aNR aPr rC) (aNR aPr rJ),hS2_P]
 obtain ⟨t4,v4,S4,ht4,hS4_I,hS4_8,hS4_9,hS4_reg,hS4_fr,he4⟩ :=
  exec_pFlipChain inI res.1 res.2 hres_bnd.1 hres_bnd.2 best hbest_sp.1 hbest_sp.2.1 hbest_sp.2.2
   v3 S3 hS3_M hS3_D hS3_E hS3_I hS3_Dist hS3_Par hS3_8 hS3_9 hS3_reg
 have hcomp_len : (aE (List.ofFn (cId n U V inI))).length≤ (m+1)*(m+2):=by
  have hlt : ∀ w : Fin n,cId n U V inI w≤ m+1:=fun w =>
   le_of_lt ((lt_of_le_of_lt (relaxPass_iter_le U V inI n (fun z : Fin n=>z.val) w) w.isLt).trans_le hnm)
  exact (arrEnc_ofFn_length_le _ (m+1) hlt).trans (nMR _ hnm)
 have hdist_len : (aE (List.ofFn res.1)).length≤ (m+1)*(m+2) :=
  (arrEnc_ofFn_length_le _ (m+1) hres_bnd.1).trans (nMR _ (by omega))
 have hpar_len : (aE (List.ofFn res.2)).length≤ (m+1)*(m+2) :=
  (arrEnc_ofFn_length_le _ (m+1) fun x=>(hres_bnd.2 x).trans (by omega)).trans
   (nMR _ (by omega))
 have haug_eq : (match best.1 with | none=>inI | some t=>flipChain res.1 res.2 (res.1 t) t inI) =
  aSt n U V C inI:=by rfl
 have htot : t1+(t2+(t3+t4))≤ 1200*(m+2) ^ 6:=by
  have hm12 : m+1+1=m+2:=by omega
  rw [hm12] at ht1
  have hpow3 : 8*(m+2) ^ 3≤ (m+2) ^ 6:=by
   have h1 : 8*(m+2) ^ 3≤ (m+2) ^ 3*(m+2) ^ 3 :=
    nMR _ (by
     have h2 : 2 ^ 3≤ (m+2) ^ 3:=Nat.pow_le_pow_left (by omega) 3
     omega)
   have h2 : (m+2) ^ 3*(m+2) ^ 3=(m+2) ^ 6:=by ring
   omega
  have hpow4 : 4*(m+2) ^ 4≤ (m+2) ^ 6:=by
   have h1 : 4*(m+2) ^ 4≤ (m+2) ^ 2*(m+2) ^ 4 :=
    nMR _ (by
     have h2 : 2 ^ 2≤ (m+2) ^ 2:=Nat.pow_le_pow_left (by omega) 2
     omega)
   have h2 : (m+2) ^ 2*(m+2) ^ 4=(m+2) ^ 6:=by ring
   omega
  have hpow5 : 2*(m+2) ^ 5≤ (m+2) ^ 6:=by
   have h1 : 2*(m+2) ^ 5≤ (m+2)*(m+2) ^ 5:=nMR _ (by omega)
   have h2 : (m+2)*(m+2) ^ 5=(m+2) ^ 6:=by ring
   omega
  omega
 refine ⟨t1+(t2+(t3+t4)),v4,S4,htot,by rw [hS4_I,haug_eq],?_,?_,?_,?_,hS4_8,hS4_9,hS4_reg,?_,?_,pS he1 (pS he2 (pS he3 he4))⟩
 · rw [hS4_fr _ d0 (aN8 aCp) (aN9 aCp) (aNR aCp rH)
    (aNR aCp rG) (aNR aCp rC) (aNR aCp rF)
    (aNR aCp rI) (aNR aCp rA) (aNR aCp rB),hS3_fr _ (aN8 aCp) (aN9 aCp) (aNR aCp rD) (aNR aCp rE)
    (aNR aCp rI) (aNR aCp rF) (aNR aCp rA) (aNR aCp rB)
    (aNR aCp rC) (aNR aCp rJ),hS2_Comp,hS1_Comp]
   exact hcomp_len
 · rw [hS4_fr _ d0 (aN8 aCN) (aN9 aCN) (aNR aCN rH)
    (aNR aCN rG) (aNR aCN rC) (aNR aCN rF)
    (aNR aCN rI) (aNR aCN rA) (aNR aCN rB),hS3_fr _ (aN8 aCN) (aN9 aCN) (aNR aCN rD) (aNR aCN rE)
    (aNR aCN rI) (aNR aCN rF) (aNR aCN rA) (aNR aCN rB)
    (aNR aCN rC) (aNR aCN rJ)]
   exact hS2_Cno
 · rw [hS4_fr _ d0 (aN8 aDs) (aN9 aDs) (aNR aDs rH)
    (aNR aDs rG) (aNR aDs rC) (aNR aDs rF)
    (aNR aDs rI) (aNR aDs rA) (aNR aDs rB),hS3_Dist]
   exact hdist_len
 · rw [hS4_fr _ d0 (aN8 aPr) (aN9 aPr) (aNR aPr rH)
    (aNR aPr rG) (aNR aPr rC) (aNR aPr rF)
    (aNR aPr rI) (aNR aPr rA) (aNR aPr rB),hS3_Par]
   exact hpar_len
 · intro k hk
   rw [hS4_fr k hk.1 hk.2.2.2.2.2.1 hk.2.2.2.2.2.2.1
    (hk.2.2.2.2.2.2.2 rH d0 d0) (hk.2.2.2.2.2.2.2 rG d0 d0)
    (hk.2.2.2.2.2.2.2 rC d0 d0) (hk.2.2.2.2.2.2.2 rF d0 d0)
    (hk.2.2.2.2.2.2.2 rI d0 d0) (hk.2.2.2.2.2.2.2 rA d0 d0)
    (hk.2.2.2.2.2.2.2 rB d0 d0),hS3_fr k hk.2.2.2.2.2.1 hk.2.2.2.2.2.2.1
    (hk.2.2.2.2.2.2.2 rD d0 d0) (hk.2.2.2.2.2.2.2 rE d0 d0)
    (hk.2.2.2.2.2.2.2 rI d0 d0) (hk.2.2.2.2.2.2.2 rF d0 d0)
    (hk.2.2.2.2.2.2.2 rA d0 d0) (hk.2.2.2.2.2.2.2 rB d0 d0)
    (hk.2.2.2.2.2.2.2 rC d0 d0) (hk.2.2.2.2.2.2.2 rJ d0 d0),hS2_static k hk,hS1_static k hk]
 · rw [hS4_fr _ d0 d0 d0 d0 d0
    d0 d0 d0 d0 d0,hS3_fr _ d0 d0 d0 d0 d0
    d0 d0 d0 d0 d0,hS2_Iter,hS1_Iter]
def pMatroidIntersect : MProg :=
 pSetZero rA ^ pInitArrConst aI rI rM rA ^ pFor rIter rN pAugmentStep
lemma exec_pMatroidIntersect {n m : ℕ} {U V C : Fin m→ ℕ}
 (hUV : ∀ i : Fin m,U i < n∧V i < n) (hC : ∀ i : Fin m,C i < m)
 (hnm : n≤ m+1)
 (v : RS) (S : Bank→ List Sym)
 (hSN : S (.reg rN)=un0 n) (hSM : S (.reg rM)=un0 m)
 (hSU : S (aB aU)=aE (List.ofFn U))
 (hSV : S (aB aV)=aE (List.ofFn V))
 (hSC : S (aB aC)=aE (List.ofFn C))
 (hSI_len : (S (aB aI)).length≤ 2*(m+1))
 (hSComp_len : (S (aB aCp)).length≤ (m+1)*(m+2))
 (hSCompNo_len : (S (aB aCN)).length≤ (m+1)*(m+2))
 (hSDist_len : (S (aB aDs)).length≤ (m+1)*(m+2))
 (hSPar_len : (S (aB aPr)).length≤ (m+1)*(m+2))
 (hS8 : S (.arr 8)=[]) (hS9 : S (.arr 9)=[])
 (hReg : aRB S (m+1)) :
 ∃ (t : ℕ) (v' : RS) (S' : Bank→ List Sym),t≤ 1500*(m+2) ^ 7 ∧S' (aB aI)=aE (bLs (mIn n U V C)) ∧S' (.arr 8)=[]∧S' (.arr 9)=[] ∧aRB S' (m+1) ∧(∀ k,cSt k→ S' k=S k) ∧PE pMatroidIntersect t (v,S) (v',S'):=by
 obtain ⟨t1,v1,ht1,_,_,he1⟩:=epSZ rA v S
 let S1:=update S (.reg rA) (un0 0)
 have hS1_M : S1 (.reg rM)=un0 m:=by simp [S1,hSM]
 have hS1_A : S1 (.reg rA)=un0 0:=by simp [S1]
 obtain ⟨t2,v2,S2,ht2,hS2_I,hS2_rI,hS2_8,hS2_9,hS2_fr,he2⟩ :=
  exec_pInitArrConst aI (by decide : rI≠rM) (by decide : rI≠rA) m 0 v1 S1 hS1_M hS1_A
 have hrep_zero : List.replicate m 0=bLs (fun _ : Fin m=>false):=by
  apply List.ext_getElem <;> simp [bLs]
 have hS2_N : S2 (.reg rN)=un0 n:=by
  rw [hS2_fr _ d0 d0 d0 d0]; simp [S1,hSN]
 have hS2_reg : aRB S2 (m+1):=by
  intro r
  by_cases hI : r=rI
  · subst hI; rw [hS2_rI,unL]; omega
  · rw [hS2_fr (.reg r) (rNA r aI) (fun h=>hI (Bank.reg.inj h)) (reg_ne_arr r 8) (reg_ne_arr r 9)]
    by_cases hA : r=rA
    · subst hA; simp [S1,un0]
    · simp [S1,hA,hReg r]
 have hS2_static : ∀ k,cSt k→ S2 k=S k:=by
  intro k hk
  rw [hS2_fr k hk.1 (hk.2.2.2.2.2.2.2 rI d0 d0) hk.2.2.2.2.2.1 hk.2.2.2.2.2.2.1]
  simp [S1,hk.2.2.2.2.2.2.2 rA d0 d0]
 let Inv : ℕ→ (Bank→ List Sym)→ Prop:=fun k Sk =>
  Sk (aB aI)=aE (bLs ((aSt n U V C)^[k] (fun _=>false))) ∧(Sk (aB aCp)).length≤ (m+1)*(m+2) ∧(Sk (aB aCN)).length≤ (m+1)*(m+2) ∧(Sk (aB aDs)).length≤ (m+1)*(m+2) ∧(Sk (aB aPr)).length≤ (m+1)*(m+2) ∧aRB Sk (m+1) ∧(∀ j,cSt j→ Sk j=S j)
 have hInit : Inv 0 (update (update (update S2
  (.reg rIter) (un0 0)) (.arr 8) []) (.arr 9) []):=by
  refine ⟨by simp [aN8 aI,aN9 aI,aNR aI rIter,hS2_I,hrep_zero],
   by simp [aN8 aCp,aN9 aCp,aNR aCp rIter,hS2_fr _ d0 (aNR aCp rI) (aN8 aCp) (aN9 aCp),S1,aNR aCp rA,hSComp_len],
   by simp [aN8 aCN,aN9 aCN,aNR aCN rIter,hS2_fr _ d0 (aNR aCN rI) (aN8 aCN) (aN9 aCN),S1,aNR aCN rA,hSCompNo_len],
   by simp [aN8 aDs,aN9 aDs,aNR aDs rIter,hS2_fr _ d0 (aNR aDs rI) (aN8 aDs) (aN9 aDs),S1,aNR aDs rA,hSDist_len],
   by simp [aN8 aPr,aN9 aPr,aNR aPr rIter,hS2_fr _ d0 (aNR aPr rI) (aN8 aPr) (aN9 aPr),S1,aNR aPr rA,hSPar_len],
   fun r=>by
    by_cases hIt : r=rIter
    · subst hIt; simp [un0]
    · simp [hIt,hS2_reg r],
   fun j hj=>by
    simp only [uNe hj.2.2.2.2.2.2.1,uNe hj.2.2.2.2.2.1,uNe (hj.2.2.2.2.2.2.2 rIter d0 d0)]
    exact hS2_static j hj⟩
 obtain ⟨t3,v3,S3,ht3,hInv3,_,_,hS3_8,hS3_9,he3⟩ :=
  epFor (by decide : rIter≠rN) pAugmentStep n (1200*(m+2) ^ 6) Inv v2 S2 hS2_N hInit (by
   intro k hk vk Sk hInv hki hkn hk8 hk9
   have hSk_M : Sk (.reg rM)=un0 m:=by
    rw [hInv.2.2.2.2.2.2 _ ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
     fun r _ hM h=>hM (Bank.reg.inj h).symm⟩,hSM]
   have hSk_U : Sk (aB aU)=aE (List.ofFn U):=by
    rw [hInv.2.2.2.2.2.2 _ ⟨by decide,by decide,by decide,by decide,by decide,aN8 aU,aN9 aU,fun r _ _=>aNR aU r⟩,hSU]
   have hSk_V : Sk (aB aV)=aE (List.ofFn V):=by
    rw [hInv.2.2.2.2.2.2 _ ⟨by decide,by decide,by decide,by decide,by decide,aN8 aV,aN9 aV,fun r _ _=>aNR aV r⟩,hSV]
   have hSk_C : Sk (aB aC)=aE (List.ofFn C):=by
    rw [hInv.2.2.2.2.2.2 _ ⟨by decide,by decide,by decide,by decide,by decide,aN8 aC,aN9 aC,fun r _ _=>aNR aC r⟩,hSC]
   obtain ⟨ta,va,Sa,hta,hSa_I,hSa_Comp,hSa_Cno,hSa_Dist,hSa_Par,hSa_8,hSa_9,hSa_reg,hSa_st,hSa_It,hea⟩ :=
    exec_pAugmentStep hUV hC _ hnm vk Sk hkn hSk_M hSk_U hSk_V hSk_C hInv.1
     hInv.2.1 hInv.2.2.1 hInv.2.2.2.1 hInv.2.2.2.2.1 hk8 hk9 hInv.2.2.2.2.2.1
   refine ⟨ta,va,Sa,hta,hSa_It.trans hki,
    by rw [hSa_st _ ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
     fun r hN _ h=>hN (Bank.reg.inj h).symm⟩,hkn],
    hSa_8,hSa_9,?_,hea⟩
   refine ⟨by simp [aNR aI rIter,hSa_I,Function.iterate_succ_apply'],
    by simp [aNR aCp rIter,hSa_Comp],
    by simp [aNR aCN rIter,hSa_Cno],
    by simp [aNR aDs rIter,hSa_Dist],
    by simp [aNR aPr rIter,hSa_Par],
    fun r=>by
     by_cases hIt : r=rIter
     · subst hIt; simp [unL]; omega
     · simp [hIt,hSa_reg r],
    fun j hj=>by
     simp only [uNe (hj.2.2.2.2.2.2.2 rIter d0 d0)]
     rw [hSa_st j hj,hInv.2.2.2.2.2.2 j hj]⟩)
 have hS1_I_len : (S1 (aB aI)).length≤ 2*(m+1):=by simp [S1,aNR aI rA,hSI_len]
 have hS1_rI_len : (S1 (.reg rI)).length≤ m+1:=by simp [S1,hReg rI]
 have hS1_8 : S1 (.arr 8)=[]:=by simp [S1,hS8]
 have hS1_9 : S1 (.arr 9)=[]:=by simp [S1,hS9]
 rw [hS1_8,hS1_9] at ht2; rw [hS2_8,hS2_9] at ht3
 simp only [length_nil] at ht2 ht3
 have htot : t1+(t2+t3)≤ 1500*(m+2) ^ 7:=by
  have:=hReg rA; have:=hS2_reg rIter
  have hpow2 : (m+2) ^ 2≤ (m+2) ^ 7:=Nat.pow_le_pow_right (by omega) d0
  have hpow12 : m+2≤ (m+2) ^ 2:=Nat.le_self_pow d0 (m+2)
  have hpow1 : m+2≤ (m+2) ^ 7:=le_trans hpow12 hpow2
  have hge1 : 1≤ (m+2) ^ 7:=le_trans (by omega) hpow1
  have hinit_mul : m*(8*m*(0+1)+9*0+30*m+45)≤ 40*(m+2) ^ 2+45*(m+2):=by
   have h1 : m*(8*m*(0+1)+9*0+30*m+45)=38*m ^ 2+45*m:=by ring
   have h2 : 40*(m+2) ^ 2+45*(m+2)=40*m ^ 2+205*m+250:=by ring
   rw [h1,h2]; have : 0≤ m ^ 2:=Nat.zero_le _; omega
  have hmul : n*(1200*(m+2) ^ 6+30*n+25) ≤
   (m+2)*(1200*(m+2) ^ 6+30*(m+2)+25) :=
   Nat.mul_le_mul (by omega) (by omega)
  have hexp : (m+2)*(1200*(m+2) ^ 6+30*(m+2)+25) =
   1200*(m+2) ^ 7+30*(m+2) ^ 2+25*(m+2):=by ring
  rw [hexp] at hmul
  omega
 exact ⟨t1+(t2+t3),v3,S3,htot,hInv3.1,hS3_8,hS3_9,hInv3.2.2.2.2.2.1,hInv3.2.2.2.2.2.2,pS he1 (pS he2 he3)⟩
def eRw (es : List ColoredEdge) : List Sym :=
 encodeNaturals (es.flatMap fun e=>[e.1,e.2.1,e.2.2])
lemma encodeNaturals_nil : encodeNaturals []=[]:=rfl
lemma encodeNaturals_cons (x : ℕ) (xs : List ℕ) :
 encodeNaturals (x :: xs)=rBk x++encodeNaturals xs:=rfl
lemma encodeNaturals_append (xs ys : List ℕ) :
 encodeNaturals (xs++ys)=encodeNaturals xs++encodeNaturals ys:=by
 simp [encodeNaturals,List.flatMap_append]
lemma encodeInput_eq (g : GraphInput) :
 encodeInput g=rBk g.1++eRw g.2:=rfl
lemma eRwN : eRw []=[]:=rfl
lemma eRwC (e : ColoredEdge) (es : List ColoredEdge) :
 eRw (e :: es)=rBk e.1++rBk e.2.1++rBk e.2.2++eRw es:=by
 simp [eRw,encodeNaturals,rBk,append_assoc]
lemma eRwA (es₁ es₂ : List ColoredEdge) :
 eRw (es₁++es₂)=eRw es₁++eRw es₂:=by
 simp [eRw,encodeNaturals,List.flatMap_append]
lemma eRwD (es : List ColoredEdge) (k : ℕ) (hk : k < es.length) :
 eRw (es.drop k) =
  rBk (es[k]).1++rBk (es[k]).2.1++rBk (es[k]).2.2++eRw (es.drop (k+1)):=by
 rw [List.drop_eq_getElem_cons hk,eRwC]
lemma rBL (x : ℕ) :
 (rBk x).length=(encodeNat x).length+1:=by
 simp [rBk]
lemma edgesRaw_length_ge (es : List ColoredEdge) :
 3*es.length≤ (eRw es).length:=by
 induction es with
 | nil=>simp [eRwN]
 | cons e rest ih =>
  rw [eRwC]
  simp only [length_append,List.length_cons,rBL]
  omega
lemma encodeInput_length_ge (g : GraphInput) :
 1+3*g.2.length≤ (encodeInput g).length:=by
 rw [encodeInput_eq,length_append,rBL]
 have:=edgesRaw_length_ge g.2
 omega
lemma encodeNat_len_le_edgesRaw (es : List ColoredEdge) (k : ℕ) (hk : k < es.length) :
 (encodeNat (es[k]).1).length +(encodeNat (es[k]).2.1).length +(encodeNat (es[k]).2.2).length+3≤ (eRw es).length:=by
 have hsplit : es=es.take k++es[k] :: es.drop (k+1):=by
  have h1:=(List.take_append_drop k es).symm
  rw [List.drop_eq_getElem_cons hk] at h1
  exact h1
 conv_rhs=>rw [hsplit,eRwA,eRwC]
 simp only [length_append,rBL]
 omega
lemma bitStack_rev_eq_iff (a b : ℕ) :
 ((encodeNat a).map some).reverse=((encodeNat b).map some).reverse↔a=b:=by
 constructor
 · intro h
   have h1:=List.reverse_injective h
   have h2 : encodeNat a=encodeNat b :=
    List.map_injective_iff.mpr (Option.some_injective Bool) h1
   exact encodeNat_injective h2
 · rintro rfl; rfl
lemma hornerBits_rev_encodeNat (x : ℕ) :
 hornerBits 0 (encodeNat x).reverse=x :=
 hornerBits_encodeNat x
lemma map_some_reverse (bs : List Bool) :
 (bs.map some).reverse=bs.reverse.map some:=by
 rw [List.map_reverse]
def normCStep (es : List ColoredEdge) (i : Fin es.length) (best : ℕ) (j : Fin es.length) : ℕ :=
 if edgeC es j=edgeC es i∧best=es.length then j.val else best
def normC (es : List ColoredEdge) (i : Fin es.length) : ℕ :=
 (List.finRange es.length).foldl (normCStep es i) es.length
lemma foldl_normCStep_lt (es : List ColoredEdge) (i : Fin es.length)
 (L : List (Fin es.length)) {acc : ℕ} (hacc : acc < es.length) :
 L.foldl (normCStep es i) acc=acc:=by
 induction L generalizing acc with
 | nil=>rfl
 | cons j rest ih =>
  simp only [List.foldl_cons,normCStep,Nat.ne_of_lt hacc,and_false,↓reduceIte]
  exact ih hacc
lemma foldl_normCStep_eq_find? (es : List ColoredEdge) (i : Fin es.length)
 (L : List (Fin es.length)) :
 L.foldl (normCStep es i) es.length =
  (L.find? fun j=>decide (edgeC es j=edgeC es i)).elim es.length Fin.val:=by
 induction L with
 | nil=>rfl
 | cons j rest ih =>
  simp only [List.foldl_cons,normCStep,List.find?_cons]
  by_cases h : edgeC es j=edgeC es i
  · simp only [h,and_self,↓reduceIte,decide_true,Option.elim_some]
    exact foldl_normCStep_lt es i rest j.isLt
  · simp only [h,false_and,↓reduceIte,decide_false]
    exact ih
lemma normC_find?_some (es : List ColoredEdge) (i : Fin es.length) :
 ∃ j : Fin es.length,(List.finRange es.length).find? (fun k=>decide (edgeC es k=edgeC es i))=some j ∧normC es i=j.val∧edgeC es j=edgeC es i:=by
 have hex : ∃ k ∈ List.finRange es.length,decide (edgeC es k=edgeC es i)=true :=
  ⟨i,List.mem_finRange i,by simp⟩
 have hne : ((List.finRange es.length).find? fun k=>decide (edgeC es k=edgeC es i)).isSome :=
  List.find?_isSome.mpr hex
 rcases Option.isSome_iff_exists.mp hne with ⟨j,hj⟩
 have hcj : edgeC es j=edgeC es i :=
  of_decide_eq_true (List.find?_some (p:=fun k=>decide (edgeC es k=edgeC es i)) hj)
 refine ⟨j,hj,?_,hcj⟩
 unfold normC
 rw [foldl_normCStep_eq_find?,hj]
 rfl
lemma normC_lt (es : List ColoredEdge) (i : Fin es.length) : normC es i < es.length:=by
 rcases normC_find?_some es i with ⟨j,_,hval,_⟩
 rw [hval]; exact j.isLt
lemma normC_eq_iff (es : List ColoredEdge) (i k : Fin es.length) :
 normC es i=normC es k↔edgeC es i=edgeC es k:=by
 constructor
 · intro h
   rcases normC_find?_some es i with ⟨j₁,_,hv₁,hc₁⟩
   rcases normC_find?_some es k with ⟨j₂,_,hv₂,hc₂⟩
   have hj : j₁=j₂:=Fin.ext (by omega)
   rw [← hc₁,hj,hc₂]
 · intro h
   unfold normC
   have hstep : normCStep es i=normCStep es k:=by
    funext best j; simp [normCStep,h]
   rw [hstep]
lemma foldl_normCStep_le (es : List ColoredEdge) (i : Fin es.length) (L : List (Fin es.length)) :
 L.foldl (normCStep es i) es.length≤ es.length:=by
 rw [foldl_normCStep_eq_find?]
 cases L.find? fun j=>decide (edgeC es j=edgeC es i) with
 | none=>exact le_rfl
 | some j=>exact le_of_lt j.isLt
def pCountEdges : MProg :=
 pCopyStack .inp .raw .rTm ^ pCopyRawBlock .inp .rTm ^ pSetZero rM ^ pk .inp (fun st o=>{ st with s1:=o }) ^ wh (fun st=>st.s1.isSome) (
  pCopyRawBlock .inp .rTm ^ pCopyRawBlock .inp .rTm ^ pCopyRawBlock .inp .rTm ^ pInc rM ^ pk .inp (fun st o=>{ st with s1:=o })
 ) ^ pClear .rTm
lemma exec_pCountEdges (g : GraphInput) :
 let S0 : Bank→ List Sym:=fun k=>if k=.inp then encodeInput g else []
 ∃ (t : ℕ) (v' : RS) (S' : Bank→ List Sym),t≤ 30*(encodeInput g).length+40 ∧S' .raw=encodeInput g ∧S' (.reg rM)=un0 g.2.length ∧(∀ k,k≠.raw→ k≠.reg rM→ S' k=[]) ∧PE pCountEdges t (initRegState,S0) (v',S'):=by
 intro S0
 let L:=(encodeInput g).length
 obtain ⟨t1,v1,ht1,_,_,he1⟩:=epCS
  (by decide : Bank.inp≠.raw) (by decide : Bank.inp≠.rTm) (by decide : Bank.raw≠.rTm)
  initRegState S0
 let S1:=update (update S0 .raw (S0 .inp)) .rTm []
 have hS1_inp : S1 .inp=rBk g.1++eRw g.2:=by simp [S1,S0,encodeInput_eq]
 obtain ⟨t2,v2,ht2,_,_,he2⟩:=epCpR (by decide : Bank.inp≠.rTm)
  (encodeNat g.1) (eRw g.2) v1 S1 (by simpa [rBk,append_assoc] using hS1_inp)
 let S2:=update (update S1 .inp (eRw g.2)) .rTm
  ((rBk g.1).reverse++S1 .rTm)
 obtain ⟨t3,v3,ht3,_,_,he3⟩:=epSZ rM v2 S2
 let S3:=update S2 (.reg rM) (un0 0)
 have hloop : ∀ (es : List ColoredEdge) (cnt : ℕ) (va : RS) (Sa : Bank→ List Sym),Sa .inp=eRw es→ Sa (.reg rM)=un0 cnt→ va.s1=(eRw es).head? → ∃ (tw : ℕ) (vb : RS) (rt : List Sym),tw≤ 5*(eRw es).length+18*es.length+1 ∧rt.length=(eRw es).length+(Sa .rTm).length ∧PE (wh (fun st=>st.s1.isSome) (
  pCopyRawBlock .inp .rTm ^ pCopyRawBlock .inp .rTm ^ pCopyRawBlock .inp .rTm ^ pInc rM ^ pk .inp (fun st o=>{ st with s1:=o })))
  tw (va,Sa)
  (vb,update (update (update Sa .inp [])
   .rTm rt) (.reg rM) (un0 (cnt+es.length))):=by
  intro es
  induction es with
  | nil =>
   intro cnt va Sa hI hM hs1
   refine ⟨1,va,Sa .rTm,by omega,by simp [eRwN],?_⟩
   have hupd : update (update (update Sa .inp [])
    .rTm (Sa .rTm)) (.reg rM) (un0 (cnt+0))=Sa:=by
    funext j
    by_cases h1 : j=.reg rM
    · subst h1; simp [hM]
    · by_cases h2 : j=.rTm
      · subst h2; simp [h1]
      · by_cases h3 : j=.inp
        · subst h3; simp [h1,h2,hI,eRwN]
        · simp [h1,h2,h3]
   simp only [length_nil]
   rw [hupd]
   exact Prog.Exec.while_false (by simp [hs1,eRwN])
  | cons e rest ih =>
   intro cnt va Sa hI hM hs1
   have hI1 : Sa .inp=(encodeNat e.1).map some++[none] ++(rBk e.2.1++rBk e.2.2++eRw rest):=by
    rw [hI,eRwC]; simp [rBk,append_assoc]
   obtain ⟨ta,va1,hta,_,_,hea⟩:=epCpR (by decide : Bank.inp≠.rTm)
    (encodeNat e.1) (rBk e.2.1++rBk e.2.2++eRw rest) va Sa hI1
   let Sa1:=update (update Sa .inp (rBk e.2.1++rBk e.2.2++eRw rest))
    .rTm ((rBk e.1).reverse++Sa .rTm)
   have hI2 : Sa1 .inp=(encodeNat e.2.1).map some++[none] ++(rBk e.2.2++eRw rest):=by
    simp [Sa1,rBk,append_assoc]
   obtain ⟨tb,va2,htb,_,_,heb⟩:=epCpR (by decide : Bank.inp≠.rTm)
    (encodeNat e.2.1) (rBk e.2.2++eRw rest) va1 Sa1 hI2
   let Sa2:=update (update Sa1 .inp (rBk e.2.2++eRw rest))
    .rTm ((rBk e.2.1).reverse++Sa1 .rTm)
   have hI3 : Sa2 .inp=(encodeNat e.2.2).map some++[none]++eRw rest:=by
    simp [Sa2,rBk,append_assoc]
   obtain ⟨tc,va3,htc,_,_,hec⟩:=epCpR (by decide : Bank.inp≠.rTm)
    (encodeNat e.2.2) (eRw rest) va2 Sa2 hI3
   let Sa3:=update (update Sa2 .inp (eRw rest))
    .rTm ((rBk e.2.2).reverse++Sa2 .rTm)
   let Sa4:=update Sa3 (.reg rM) (un0 (cnt+1))
   have heinc : PE (pInc rM) 1 (va3,Sa3) (va3,Sa4) :=
    epIn rM cnt va3 Sa3 (by simp [Sa3,Sa2,Sa1,hM])
   let va4 : RS:={ va3 with s1:=(eRw rest).head? }
   have hepk : PE (pk .inp (fun st o=>{ st with s1:=o })) 1 (va3,Sa4) (va4,Sa4):=by
    have : Sa4 .inp=eRw rest:=by simp [Sa4,Sa3]
    simpa [va4,this] using Prog.Exec.peek .inp (fun st o=>{ st with s1:=o }) va3 Sa4
   obtain ⟨tw,vb,rt,htw,hrt,hew⟩:=ih (cnt+1) va4 Sa4 (by simp [Sa4,Sa3]) (by simp [Sa4]) rfl
   have hupd : update (update (update Sa4 .inp [])
    .rTm rt) (.reg rM) (un0 (cnt+1+rest.length)) =
    update (update (update Sa .inp [])
     .rTm rt) (.reg rM) (un0 (cnt+(e :: rest).length)):=by
    have hadd : cnt+1+rest.length=cnt+(e :: rest).length:=by simp; omega
    rw [hadd]
    funext j
    by_cases h1 : j=.reg rM
    · subst h1; simp
    · by_cases h2 : j=.rTm
      · subst h2; simp [h1]
      · by_cases h3 : j=.inp
        · subst h3; simp [h1,h2]
        · simp [h1,h2,h3,Sa4,Sa3,Sa2,Sa1]
   rw [hupd] at hew
   have hne_nil : (eRw (e :: rest)).head?.isSome=true:=by
    rw [eRwC]
    cases encodeNat e.1 <;> simp [rBk]
   have hlen_cons : (eRw (e :: rest)).length =
    (encodeNat e.1).length+1 +((encodeNat e.2.1).length+1) +((encodeNat e.2.2).length+1)+(eRw rest).length:=by
    rw [eRwC]; simp [rBL]; omega
   have hrt_eq : rt.length=(eRw (e :: rest)).length+(Sa .rTm).length:=by
    have : (Sa4 .rTm).length=(rBk e.2.2).length+(rBk e.2.1).length +(rBk e.1).length+(Sa .rTm).length:=by
     simp [Sa4,Sa3,Sa2,Sa1]; omega
    rw [hrt,this,hlen_cons]; simp [rBL]; omega
   have hbody:=pS hea (pS heb (pS hec (pS heinc hepk)))
   refine ⟨1+(ta+(tb+(tc+(1+1))))+tw,vb,rt,?_,hrt_eq,Prog.Exec.while_true (by rw [hs1]; exact hne_nil) hbody hew⟩
   simp only [List.length_cons]
   omega
 have hS3_inp : S3 .inp=eRw g.2:=by simp [S3,S2]
 let v3p : RS:={ v3 with s1:=(eRw g.2).head? }
 have hepk0 : PE (pk .inp (fun st o=>{ st with s1:=o })) 1 (v3,S3) (v3p,S3):=by
  simpa [v3p,hS3_inp] using Prog.Exec.peek .inp (fun st o=>{ st with s1:=o }) v3 S3
 obtain ⟨t4,v4,rt,ht4,hrt,he4⟩:=hloop g.2 0 v3p S3 hS3_inp (by simp [S3]) rfl
 let S4:=update (update (update S3 .inp []) .rTm rt) (.reg rM) (un0 (0+g.2.length))
 obtain ⟨t5,v5,ht5,_,_,he5⟩:=epCl .rTm v4 S4
 let S5:=update S4 .rTm []
 have hrt_le : rt.length=L:=by
  rw [hrt]
  have : (S3 .rTm).length=(rBk g.1).length:=by simp [S3,S2,S1]
  rw [this]; dsimp only [L]; rw [encodeInput_eq,length_append]; omega
 have hS0_raw : (S0 .raw).length=0:=by simp [S0]
 have hS0_rt : (S0 .rTm).length=0:=by simp [S0]
 have hS2_M : (S2 (.reg rM)).length=0:=by simp [S2,S1,S0]
 have hS4_rt : (S4 .rTm).length=L:=by simp [S4,hrt_le]
 have hS0_inp : (S0 .inp).length=L:=by simp [S0,L]
 rw [hS0_inp,hS0_raw,hS0_rt] at ht1
 rw [hS2_M] at ht3
 rw [hS4_rt] at ht5
 have hL_ge:=encodeInput_length_ge g
 have htot : t1+(t2+(t3+(1+(t4+t5))))≤ 30*L+40:=by
  have h1 : (encodeNat g.1).length+1+(eRw g.2).length=L:=by
   dsimp only [L]; rw [encodeInput_eq,length_append,rBL]
  omega
 refine ⟨t1+(t2+(t3+(1+(t4+t5)))),v5,S5,htot,
  by simp [S5,S4,S3,S2,S1,S0],
  by simp [S5,S4],
  fun k hraw hM=>by
   by_cases hi : k=.inp
   · subst hi; simp [S5,S4]
   · by_cases hr : k=.rTm
     · subst hr; simp [S5]
     · simp [S5,S4,S3,S2,S1,S0,hraw,hM,hi,hr],
  pS he1 (pS he2 (pS he3 (pS hepk0 (pS he4 he5))))⟩
def pDecodeN : MProg :=
 pCopyStack .raw .inp .rTm ^ pCopyReg rM rA ^ pInc rA ^ pReadRawBlock .inp .bA ^ pDecodeCapped rA rN
lemma exec_pDecodeN (g : GraphInput) (v : RS) (S : Bank→ List Sym)
 (hRaw : S .raw=encodeInput g) (hSM : S (.reg rM)=un0 g.2.length)
 (hEmpty : ∀ k,k≠.raw→ k≠.reg rM→ S k=[]) :
 ∃ (t : ℕ) (v' : RS) (S' : Bank→ List Sym) (nRes : ℕ),t≤ 80*((encodeInput g).length+2) ^ 2 ∧v'.f1=decide (g.1≤ g.2.length+1) ∧nRes≤ 2*(g.2.length+1)+1 ∧(g.1≤ g.2.length+1→ nRes=g.1) ∧S' .raw=encodeInput g ∧S' .inp=eRw g.2 ∧S' (.reg rM)=un0 g.2.length ∧S' (.reg rA)=un0 (g.2.length+1) ∧S' (.reg rN)=un0 nRes ∧(∀ k,k≠.raw→ k≠.inp→ k≠.reg rM→ k≠.reg rA→ k≠.reg rN→ S' k=[]) ∧PE pDecodeN t (v,S) (v',S'):=by
 set L:=(encodeInput g).length
 let m:=g.2.length
 obtain ⟨t1,v1,ht1,_,_,he1⟩:=epCS
  (by decide : Bank.raw≠.inp) (by decide : Bank.raw≠.rTm) (by decide : Bank.inp≠.rTm) v S
 let S1:=update (update S .inp (S .raw)) .rTm []
 have hS1_M : S1 (.reg rM)=un0 m:=by simp [S1,hSM,m]
 obtain ⟨t2,v2,ht2,_,_,he2⟩:=epCR (by decide : rM≠rA) m v1 S1 hS1_M
 let S2:=update (update S1 (.reg rA) (un0 m)) (.arr 9) []
 let S3:=update S2 (.reg rA) (un0 (m+1))
 have he3 : PE (pInc rA) 1 (v2,S2) (v2,S3):=epIn rA m v2 S2 (by simp [S2])
 have hS3_inp : S3 .inp=(encodeNat g.1).map some++[none]++eRw g.2:=by
  simp [S3,S2,S1,hRaw,encodeInput_eq,rBk,append_assoc]
 obtain ⟨t4,v4,ht4,_,_,he4⟩:=epRR (by decide : Bank.inp≠.bA)
  (encodeNat g.1) (eRw g.2) v2 S3 hS3_inp
 let S4:=update (update S3 .inp (eRw g.2)) .bA
  ((encodeNat g.1).map some).reverse
 have hS4_bitA : S4 .bA=(encodeNat g.1).reverse.map some:=by
  simp only [S4,uSf]; rw [map_some_reverse]
 have hS4_A : S4 (.reg rA)=un0 (m+1):=by simp [S4,S3]
 obtain ⟨t5,v5,nRes,ht5,hf15,hnRes_le,hnRes_eq,he5⟩:=epDC (by decide : rA≠rN)
  (encodeNat g.1).reverse (m+1) v4 S4 hS4_bitA hS4_A
 let S5:=update (update (update (update S4
  .bA []) (.reg rN) (un0 nRes)) (.arr 8) []) (.arr 9) []
 rw [hornerBits_rev_encodeNat] at hf15 hnRes_eq
 have hbits_le : (encodeNat g.1).length≤ L:=by
  dsimp only [L]; rw [encodeInput_eq,length_append,rBL]; omega
 have hm_le : m≤ L:=by have:=encodeInput_length_ge g; omega
 have hS_inp : (S .inp).length=0:=by rw [hEmpty .inp d0 d0]; rfl
 have hS_rt : (S .rTm).length=0:=by rw [hEmpty .rTm d0 d0]; rfl
 have hS1_A : (S1 (.reg rA)).length=0:=by simp [S1,hEmpty (.reg rA) d0 d0]
 have hS1_9 : (S1 (.arr 9)).length=0:=by simp [S1,hEmpty (.arr 9) d0 d0]
 have hS3_bA : (S3 .bA).length=0:=by simp [S3,S2,S1,hEmpty .bA d0 d0]
 have hS4_N : (S4 (.reg rN)).length=0:=by simp [S4,S3,S2,S1,hEmpty (.reg rN) d0 d0]
 have hS4_8 : (S4 (.arr 8)).length=0:=by simp [S4,S3,S2,S1,hEmpty (.arr 8) d0 d0]
 have hS4_9 : (S4 (.arr 9)).length=0:=by simp [S4,S3,S2]
 rw [hRaw,hS_inp,hS_rt] at ht1
 rw [hS1_A,hS1_9] at ht2
 rw [hS3_bA] at ht4
 rw [hS4_N,hS4_8,hS4_9,length_reverse] at ht5
 have htot : t1+(t2+(1+(t4+t5)))≤ 80*(L+2) ^ 2:=by
  have hmul : (70*(m+1)+60)*(encodeNat g.1).length ≤
   (70*(L+1)+60)*L:=Nat.mul_le_mul (by omega) hbits_le
  have hpoly : 9*L+10+(9*L+10)+1+(4*L+7)+((70*(L+1)+60)*L+25) ≤
   80*(L+2) ^ 2:=by
   have h1 : 9*L+10+(9*L+10)+1+(4*L+7)+((70*(L+1)+60)*L+25) =
    70*L ^ 2+152*L+53:=by ring
   have h2 : 80*(L+2) ^ 2=80*L ^ 2+320*L+320:=by ring
   rw [h1,h2]; have : 0≤ L ^ 2:=Nat.zero_le _; omega
  omega
 refine ⟨t1+(t2+(1+(t4+t5))),v5,S5,nRes,htot,hf15,hnRes_le,hnRes_eq,
  by simp [S5,S4,S3,S2,S1,hRaw],
  by simp [S5,S4],
  by simp [S5,S4,S3,S2,S1,hSM],
  by simp [S5,S4,S3,m],
  by simp [S5],
  fun k hraw hinp hM hA hN=>by
   by_cases h9 : k=.arr 9
   · subst h9; simp [S5]
   · by_cases h8 : k=.arr 8
     · subst h8; simp [S5,h9]
     · by_cases hb : k=.bA
       · subst hb; simp [S5,h9,h8]
       · by_cases hr : k=.rTm
         · subst hr; simp [S5,S4,S3,S2,S1,h9,h8,hb]
         · simp [S5,S4,S3,S2,S1,h9,h8,hb,hr,hinp,hA,hN,hEmpty k hraw hM],
  pS he1 (pS he2 (pS he3 (pS he4 he5)))⟩
def pParseEdgesBody : MProg :=
 pReadRawBlock .inp .bA ^ pDecodeCapped rA rB ^ cd (fun st=>st.f1) (pAppendArr aU rB) (pSetZero rG ^ pSetZero rB ^ pAppendArr aU rB) ^ pReadRawBlock .inp .bA ^ pDecodeCapped rA rB ^ cd (fun st=>st.f1) (pAppendArr aV rB) (pSetZero rG ^ pSetZero rB ^ pAppendArr aV rB) ^ pCopyRawBlock .inp .rTm
def pParseEdges : MProg :=
 pCopyReg rN rA ^ pDec rA ^ pSetZero rG ^ pInc rG ^ pFor rI rM pParseEdgesBody ^ pClear .rTm
lemma exec_pParseEdges (g : GraphInput) (hn2 : 2≤ g.1) (hnm : g.1≤ g.2.length+1)
 (v : RS) (S : Bank→ List Sym)
 (hRaw : S .raw=encodeInput g) (hInp : S .inp=eRw g.2)
 (hSN : S (.reg rN)=un0 g.1) (hSM : S (.reg rM)=un0 g.2.length)
 (hEmpty : ∀ k,k≠.raw→ k≠.inp→ k≠.reg rN→ k≠.reg rM→ k≠.reg rA→ k≠.reg rB→ S k=[])
 (hReg : aRB S (g.2.length+1)) :
 let allOk:=(List.finRange g.2.length).all fun i=>decide (edgeU g.2 i < g.1∧edgeV g.2 i < g.1)
 ∃ (t : ℕ) (v' : RS) (S' : Bank→ List Sym),t≤ 200*((encodeInput g).length+2) ^ 3 ∧S' (.reg rG)=un0 (if allOk then 1 else 0) ∧(allOk=true→ S' (aB aU)=aE (List.ofFn (edgeU g.2))) ∧(allOk=true→ S' (aB aV)=aE (List.ofFn (edgeV g.2))) ∧(S' (aB aU)).length≤ (g.2.length+1)*(g.2.length+2) ∧(S' (aB aV)).length≤ (g.2.length+1)*(g.2.length+2) ∧S' .raw=encodeInput g ∧S' (.reg rN)=un0 g.1∧S' (.reg rM)=un0 g.2.length ∧aRB S' (g.2.length+1) ∧(∀ k,k≠.raw→ k≠aB aU→ k≠aB aV→ (∀ r : Fin 14,k≠.reg r)→ S' k=[]) ∧PE pParseEdges t (v,S) (v',S'):=by
 intro allOk
 set n:=g.1
 let m:=g.2.length
 set L:=(encodeInput g).length
 have hm_le : m≤ L:=by have:=encodeInput_length_ge g; omega
 have hm3 : 3*m≤ L:=by have:=encodeInput_length_ge g; omega
 have hS_9 : S (.arr 9)=[]:=hEmpty (.arr 9) d0 d0 d0 d0 d0 d0
 obtain ⟨t1,v1,ht1,_,_,he1⟩:=epCR (by decide : rN≠rA) n v S hSN
 let S1:=update (update S (.reg rA) (un0 n)) (.arr 9) []
 let S2:=update S1 (.reg rA) (un0 (n - 1))
 have he2 : PE (pDec rA) 1 (v1,S1) (v1,S2):=by
  have h1 : S1 (.reg rA)=un0 ((n - 1)+1):=by simp [S1]; congr 1; omega
  simpa [S2] using epDe rA (n - 1) v1 S1 h1
 obtain ⟨t3,v3,ht3,_,_,he3⟩:=epSZ rG v1 S2
 let S3:=update S2 (.reg rG) (un0 0)
 let S4:=update S3 (.reg rG) (un0 1)
 have he4 : PE (pInc rG) 1 (v3,S3) (v3,S4):=epIn rG 0 v3 S3 (by simp [S3])
 have hS4_M : S4 (.reg rM)=un0 m:=by simp [S4,S3,S2,S1,hSM,m]
 have hS4_N : S4 (.reg rN)=un0 n:=by simp [S4,S3,S2,S1,hSN]
 have hS4_A : S4 (.reg rA)=un0 (n - 1):=by simp [S4,S3,S2]
 have hS4_G : S4 (.reg rG)=un0 1:=by simp [S4]
 have hS4_reg : aRB S4 (g.2.length+1):=by
  intro r
  by_cases hG : r=rG
  · subst hG; simp [S4,unL]
  · by_cases hA : r=rA
    · subst hA; simp [S4,S3,S2,unL]; omega
    · simp [S4,S3,S2,S1,hG,hA,hReg r]
 let okPref : ℕ→ Bool:=fun k =>
  ((List.finRange m).take k).all fun i=>decide (edgeU g.2 i < n∧edgeV g.2 i < n)
 let Inv : ℕ→ (Bank→ List Sym)→ Prop:=fun k Sk =>
  ∃ (uL vL : List ℕ),uL.length=k∧(∀ x ∈ uL,x≤ n - 1) ∧(okPref k=true→ uL=(List.ofFn (edgeU g.2)).take k) ∧vL.length=k∧(∀ x ∈ vL,x≤ n - 1) ∧(okPref k=true→ vL=(List.ofFn (edgeV g.2)).take k) ∧Sk (aB aU)=aE uL∧Sk (aB aV)=aE vL ∧Sk .inp=eRw (g.2.drop k) ∧(Sk .rTm).length+(eRw (g.2.drop k)).length≤ L ∧Sk .raw=encodeInput g ∧Sk (.reg rN)=un0 n∧Sk (.reg rA)=un0 (n - 1) ∧Sk (.reg rG)=un0 (if okPref k then 1 else 0) ∧aRB Sk (g.2.length+1) ∧(∀ j,j≠.raw→ j≠.inp→ j≠.rTm→ j≠aB aU→ j≠aB aV → (∀ r : Fin 14,j≠.reg r)→ Sk j=[])
 have hInit : Inv 0 (update (update (update S4
  (.reg rI) (un0 0)) (.arr 8) []) (.arr 9) []):=by
  refine ⟨[],[],rfl,by simp,by simp,rfl,by simp,by simp,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [S4,S3,S2,S1,aN8 aU,aN9 aU,aNR aU,aE,hEmpty (aB aU) d0 d0 d0 d0 d0 d0]
  · simp [S4,S3,S2,S1,aN8 aV,aN9 aV,aNR aV,aE,hEmpty (aB aV) d0 d0 d0 d0 d0 d0]
  · simp [S4,S3,S2,S1,hInp]
  · simp [S4,S3,S2,S1,hEmpty .rTm d0 d0 d0 d0 d0 d0]
    dsimp only [L]; rw [encodeInput_eq,length_append]; omega
  · simp [S4,S3,S2,S1,hRaw]
  · simp [hS4_N]
  · simp [hS4_A]
  · simp [okPref,hS4_G]
  · intro r; by_cases hI : r=rI
    · subst hI; simp [un0]
    · simp [hI,hS4_reg r]
  · intro j hraw hinp hrt hU hV hreg
    by_cases h9 : j=.arr 9
    · subst h9; simp
    · by_cases h8 : j=.arr 8
      · subst h8; simp [h9]
      · simp [S4,S3,S2,S1,h9,h8,hreg rI,hreg rG,hreg rA,hEmpty j hraw hinp (hreg rN) (hreg rM) (hreg rA) (hreg rB)]
 let StepB:=160*(L+2) ^ 2
 obtain ⟨t5,v5,S5,ht5,hInv5,_,hS5_M,hS5_8,hS5_9,he5⟩ :=
  epFor (by decide : rI≠rM) pParseEdgesBody m StepB Inv v3 S4 hS4_M hInit (by
   intro k hk vk Sk hInv hki hkm hk8 hk9
   rcases hInv with ⟨uL,vL,huLen,huBnd,huEq,hvLen,hvBnd,hvEq,hSk_U,hSk_V,hSk_inp,hSk_rt,hSk_raw,hSk_N,hSk_A,hSk_G,hSk_reg,hSk_emp⟩
   let e:=g.2[k]'hk
   have he_split : Sk .inp=rBk e.1++rBk e.2.1++rBk e.2.2++eRw (g.2.drop (k+1)):=by
    rw [hSk_inp,eRwD g.2 k hk]
   have he_len:=encodeNat_len_le_edgesRaw g.2 k hk
   have hed_le : (eRw g.2).length≤ L:=by
    dsimp only [L]; rw [encodeInput_eq,length_append]; omega
   have hSk_bA : Sk .bA=[]:=hSk_emp .bA d0 d0 d0 d0 d0 (fun _ h=>by cases h)
   obtain ⟨tr1,vr1,htr1,_,_,her1⟩:=epRR (by decide : Bank.inp≠.bA)
    (encodeNat e.1) (rBk e.2.1++rBk e.2.2++eRw (g.2.drop (k+1)))
    vk Sk (by simpa [rBk,append_assoc] using he_split)
   let Sr1:=update (update Sk .inp (rBk e.2.1++rBk e.2.2++eRw (g.2.drop (k+1))))
    .bA ((encodeNat e.1).map some).reverse
   obtain ⟨td1,vd1,uRes,htd1,hf11,huRes_le,huRes_eq,hed1⟩:=epDC (by decide : rA≠rB)
    (encodeNat e.1).reverse (n - 1) vr1 Sr1
    (by simp only [Sr1,uSf]; rw [map_some_reverse]) (by simp [Sr1,hSk_A])
   let Sd1:=update (update (update (update Sr1
    .bA []) (.reg rB) (un0 uRes)) (.arr 8) []) (.arr 9) []
   rw [hornerBits_rev_encodeNat] at hf11 huRes_eq
   have hu_iff : (e.1≤ n - 1)↔(e.1 < n):=by omega
   let uVal : ℕ:=if e.1 < n then e.1 else 0
   let ok1 : Bool:=okPref k && decide (e.1 < n)
   have huL_len_enc : (aE uL).length≤ m*(m+1):=by
    have h1:=aELL uL m fun x hx=>(huBnd x hx).trans (by omega)
    rw [huLen] at h1; exact h1.trans (nMR _ (le_of_lt hk))
   have hvL_len_enc : (aE vL).length≤ m*(m+1):=by
    have h1:=aELL vL m fun x hx=>(hvBnd x hx).trans (by omega)
    rw [hvLen] at h1; exact h1.trans (nMR _ (le_of_lt hk))
   have hSd1_U : Sd1 (aB aU)=aE uL:=by
    simp only [Sd1,Sr1,uNe (aN9 aU),uNe (aN8 aU),uNe (aNR aU rB),uNe (show aB aU≠.bA by decide),uNe (show aB aU≠.inp by decide),hSk_U]
   have hSd1_8 : Sd1 (.arr 8)=[]:=by simp [Sd1]
   have hSd1_9 : Sd1 (.arr 9)=[]:=by simp [Sd1]
   have hSd1_B : Sd1 (.reg rB)=un0 uRes:=by simp [Sd1]
   have hSd1_G : Sd1 (.reg rG)=un0 (if okPref k then 1 else 0):=by simp [Sd1,Sr1,hSk_G]
   let Su:=update (update (update (update (update Sd1
    (.reg rG) (un0 (if ok1 then 1 else 0))) (.reg rB) (un0 uVal))
    (aB aU) (aE (uL++[uVal]))) (.arr 8) []) (.arr 9) []
   have hstepU : ∃ (tu : ℕ) (vu : RS),tu≤ 8*(aE uL).length+18*(m+1)+45 ∧PE (cd (fun st=>st.f1) (pAppendArr aU rB) (pSetZero rG ^ pSetZero rB ^ pAppendArr aU rB))
    tu (vd1,Sd1) (vu,Su):=by
    by_cases hu : e.1 < n
    · have hf1t : vd1.f1=true:=by simp [hf11,hu_iff.mpr hu]
      have hu_eq : uRes=e.1:=huRes_eq (hu_iff.mpr hu)
      obtain ⟨ta,va,hta,_,_,hea⟩:=epAA aU rB uL e.1 vd1 Sd1 hSd1_U (by rw [hSd1_B,hu_eq])
      rw [hSd1_8,hSd1_9] at hta; simp only [length_nil] at hta
      have hSu_eq : update (update (update Sd1
       (aB aU) (aE (uL++[e.1]))) (.arr 8) []) (.arr 9) []=Su:=by
       funext j
       by_cases h9 : j=.arr 9; · subst h9; simp [Su]
       by_cases h8 : j=.arr 8; · subst h8; simp [Su,h9]
       by_cases hU' : j=aB aU; · subst hU'; simp [Su,h9,h8,uVal,hu]
       by_cases hB' : j=.reg rB; · subst hB'; simp [Su,h9,h8,rNA rB aU,hSd1_B,hu_eq,uVal,hu]
       by_cases hG' : j=.reg rG; · subst hG'; simp [Su,h9,h8,rNA rG aU,hSd1_G,ok1,hu]
       simp [Su,h9,h8,hU',hB',hG']
      rw [hSu_eq] at hea
      exact ⟨1+ta,va,by omega,pCT1 hf1t hea⟩
    · have hf1f : vd1.f1=false:=by simp [hf11,hu_iff,hu]
      obtain ⟨tz1,vz1,htz1,_,_,hez1⟩:=epSZ rG vd1 Sd1
      let Sz1:=update Sd1 (.reg rG) (un0 0)
      obtain ⟨tz2,vz2,htz2,_,_,hez2⟩:=epSZ rB vz1 Sz1
      let Sz2:=update Sz1 (.reg rB) (un0 0)
      have hSz2_U : Sz2 (aB aU)=aE uL:=by
       simp only [Sz2,Sz1,uNe (aNR aU rB),uNe (aNR aU rG),hSd1_U]
      obtain ⟨ta,va,hta,_,_,hea⟩:=epAA aU rB uL 0 vz2 Sz2 hSz2_U (by simp [Sz2])
      have hSz2_8 : Sz2 (.arr 8)=[]:=by simp [Sz2,Sz1,hSd1_8]
      have hSz2_9 : Sz2 (.arr 9)=[]:=by simp [Sz2,Sz1,hSd1_9]
      rw [hSd1_G,unL] at htz1
      have hSz1_B : (Sz1 (.reg rB)).length=uRes:=by simp [Sz1,hSd1_B,unL]
      rw [hSz1_B] at htz2; rw [hSz2_8,hSz2_9] at hta; simp only [length_nil] at hta
      have hSu_eq : update (update (update Sz2
       (aB aU) (aE (uL++[0]))) (.arr 8) []) (.arr 9) []=Su:=by
       funext j; simp [Su,Sz2,Sz1,uVal,ok1,hu]
      rw [hSu_eq] at hea
      have hok_le : (if okPref k=true then 1 else 0)≤ 1:=by split_ifs <;> omega
      exact ⟨1+(tz1+(tz2+ta)),va,by omega,pCF1 hf1f (pS hez1 (pS hez2 hea))⟩
   obtain ⟨tu,vu,htu,heu⟩:=hstepU
   have hSu_inp : Su .inp=(encodeNat e.2.1).map some++[none] ++(rBk e.2.2++eRw (g.2.drop (k+1))):=by
    simp [Su,Sd1,Sr1,rBk,append_assoc,show Bank.inp≠aB aU by decide]
   have hSu_bA : Su .bA=[]:=by simp [Su,Sd1,show Bank.bA≠aB aU by decide]
   obtain ⟨tr2,vr2,htr2,_,_,her2⟩:=epRR (by decide : Bank.inp≠.bA)
    (encodeNat e.2.1) (rBk e.2.2++eRw (g.2.drop (k+1))) vu Su hSu_inp
   let Sr2:=update (update Su .inp (rBk e.2.2++eRw (g.2.drop (k+1))))
    .bA ((encodeNat e.2.1).map some).reverse
   have hSr2_A : Sr2 (.reg rA)=un0 (n - 1):=by
    simp [Sr2,Su,Sd1,Sr1,rNA rA aU,hSk_A]
   obtain ⟨td2,vd2,vRes,htd2,hf12,hvRes_le,hvRes_eq,hed2⟩:=epDC (by decide : rA≠rB)
    (encodeNat e.2.1).reverse (n - 1) vr2 Sr2
    (by simp only [Sr2,uSf]; rw [map_some_reverse]) hSr2_A
   let Sd2:=update (update (update (update Sr2
    .bA []) (.reg rB) (un0 vRes)) (.arr 8) []) (.arr 9) []
   rw [hornerBits_rev_encodeNat] at hf12 hvRes_eq
   have hv_iff : (e.2.1≤ n - 1)↔(e.2.1 < n):=by omega
   let vVal : ℕ:=if e.2.1 < n then e.2.1 else 0
   let ok2 : Bool:=ok1 && decide (e.2.1 < n)
   have hSd2_V : Sd2 (aB aV)=aE vL:=by
    simp only [Sd2,Sr2,Su,Sd1,Sr1,uNe (aN9 aV),uNe (aN8 aV),uNe (aNR aV rB),uNe (show aB aV≠.bA by decide),uNe (show aB aV≠.inp by decide),uNe (show aB aV≠aB aU by decide),uNe (aNR aV rG),hSk_V]
   have hSd2_8 : Sd2 (.arr 8)=[]:=by simp [Sd2]
   have hSd2_9 : Sd2 (.arr 9)=[]:=by simp [Sd2]
   have hSd2_B : Sd2 (.reg rB)=un0 vRes:=by simp [Sd2]
   have hSd2_G : Sd2 (.reg rG)=un0 (if ok1 then 1 else 0):=by
    simp [Sd2,Sr2,Su,rNA rG aU]
   let Sv:=update (update (update (update (update Sd2
    (.reg rG) (un0 (if ok2 then 1 else 0))) (.reg rB) (un0 vVal))
    (aB aV) (aE (vL++[vVal]))) (.arr 8) []) (.arr 9) []
   have hstepV : ∃ (tv : ℕ) (vv : RS),tv≤ 8*(aE vL).length+18*(m+1)+45 ∧PE (cd (fun st=>st.f1) (pAppendArr aV rB) (pSetZero rG ^ pSetZero rB ^ pAppendArr aV rB))
    tv (vd2,Sd2) (vv,Sv):=by
    by_cases hv : e.2.1 < n
    · have hf1t : vd2.f1=true:=by simp [hf12,hv_iff.mpr hv]
      have hv_eq : vRes=e.2.1:=hvRes_eq (hv_iff.mpr hv)
      obtain ⟨ta,va,hta,_,_,hea⟩:=epAA aV rB vL e.2.1 vd2 Sd2 hSd2_V (by rw [hSd2_B,hv_eq])
      rw [hSd2_8,hSd2_9] at hta; simp only [length_nil] at hta
      have hSv_eq : update (update (update Sd2
       (aB aV) (aE (vL++[e.2.1]))) (.arr 8) []) (.arr 9) []=Sv:=by
       funext j
       by_cases h9 : j=.arr 9; · subst h9; simp [Sv]
       by_cases h8 : j=.arr 8; · subst h8; simp [Sv,h9]
       by_cases hV' : j=aB aV; · subst hV'; simp [Sv,h9,h8,vVal,hv]
       by_cases hB' : j=.reg rB; · subst hB'; simp [Sv,h9,h8,rNA rB aV,hSd2_B,hv_eq,vVal,hv]
       by_cases hG' : j=.reg rG; · subst hG'; simp [Sv,h9,h8,rNA rG aV,hSd2_G,ok2,hv]
       simp [Sv,h9,h8,hV',hB',hG']
      rw [hSv_eq] at hea
      exact ⟨1+ta,va,by omega,pCT1 hf1t hea⟩
    · have hf1f : vd2.f1=false:=by simp [hf12,hv_iff,hv]
      obtain ⟨tz1,vz1,htz1,_,_,hez1⟩:=epSZ rG vd2 Sd2
      let Sz1:=update Sd2 (.reg rG) (un0 0)
      obtain ⟨tz2,vz2,htz2,_,_,hez2⟩:=epSZ rB vz1 Sz1
      let Sz2:=update Sz1 (.reg rB) (un0 0)
      have hSz2_V : Sz2 (aB aV)=aE vL:=by
       simp only [Sz2,Sz1,uNe (aNR aV rB),uNe (aNR aV rG),hSd2_V]
      obtain ⟨ta,va,hta,_,_,hea⟩:=epAA aV rB vL 0 vz2 Sz2 hSz2_V (by simp [Sz2])
      have hSz2_8 : Sz2 (.arr 8)=[]:=by simp [Sz2,Sz1,hSd2_8]
      have hSz2_9 : Sz2 (.arr 9)=[]:=by simp [Sz2,Sz1,hSd2_9]
      rw [hSd2_G,unL] at htz1
      have hSz1_B : (Sz1 (.reg rB)).length=vRes:=by simp [Sz1,hSd2_B,unL]
      rw [hSz1_B] at htz2; rw [hSz2_8,hSz2_9] at hta; simp only [length_nil] at hta
      have hSv_eq : update (update (update Sz2
       (aB aV) (aE (vL++[0]))) (.arr 8) []) (.arr 9) []=Sv:=by
       funext j; simp [Sv,Sz2,Sz1,vVal,ok2,hv]
      rw [hSv_eq] at hea
      have hok_le : (if ok1=true then 1 else 0)≤ 1:=by split_ifs <;> omega
      exact ⟨1+(tz1+(tz2+ta)),va,by omega,pCF1 hf1f (pS hez1 (pS hez2 hea))⟩
   obtain ⟨tv,vv,htv,hev⟩:=hstepV
   have hSv_inp : Sv .inp=(encodeNat e.2.2).map some++[none]++eRw (g.2.drop (k+1)):=by
    simp [Sv,Sd2,Sr2,rBk,append_assoc,show Bank.inp≠aB aV by decide]
   obtain ⟨tc,vc,htc,_,_,hec⟩:=epCpR (by decide : Bank.inp≠.rTm)
    (encodeNat e.2.2) (eRw (g.2.drop (k+1))) vv Sv hSv_inp
   let Sfin:=update (update Sv .inp (eRw (g.2.drop (k+1))))
    .rTm ((rBk e.2.2).reverse++Sv .rTm)
   have hok2_eq : ok2=okPref (k+1):=by
    have hk_len : k < (List.finRange m).length:=by simp [hk]
    dsimp only [okPref]
    rw [List.take_succ_eq_append_getElem hk_len,List.all_append,List.all_cons,List.all_nil,Bool.and_true]
    simp [ok2,ok1,okPref,edgeU,edgeV,e,Bool.and_assoc]
   have htakeU : (List.ofFn (edgeU g.2)).take (k+1)=(List.ofFn (edgeU g.2)).take k++[e.1]:=by
    have hk_len : k < (List.ofFn (edgeU g.2)).length:=by simp [hk,m]
    rw [List.take_succ_eq_append_getElem hk_len]; simp [edgeU,e]
   have htakeV : (List.ofFn (edgeV g.2)).take (k+1)=(List.ofFn (edgeV g.2)).take k++[e.2.1]:=by
    have hk_len : k < (List.ofFn (edgeV g.2)).length:=by simp [hk,m]
    rw [List.take_succ_eq_append_getElem hk_len]; simp [edgeV,e]
   have hSfin_rt : (Sfin .rTm).length+(eRw (g.2.drop (k+1))).length≤ L:=by
    have hSv_rt : Sv .rTm=Sk .rTm:=by
     simp [Sv,Sd2,Sr2,Su,Sd1,Sr1,show Bank.rTm≠aB aV by decide,show Bank.rTm≠aB aU by decide]
    have hdrop_len : (eRw (g.2.drop k)).length =
     (rBk e.1).length+(rBk e.2.1).length+(rBk e.2.2).length+(eRw (g.2.drop (k+1))).length:=by
     rw [eRwD g.2 k hk]; simp [e]; omega
    simp only [Sfin,uSf,hSv_rt,length_append,length_reverse]
    omega
   have hSr1_B : (Sr1 (.reg rB)).length≤ m+1:=by simp [Sr1]; exact hSk_reg rB
   have hSr1_8 : Sr1 (.arr 8)=[]:=by simp [Sr1,hk8]
   have hSr1_9 : Sr1 (.arr 9)=[]:=by simp [Sr1,hk9]
   have hSr2_B : (Sr2 (.reg rB)).length≤ m+1:=by
    simp [Sr2,Su,rNA rB aU,unL,uVal]; split_ifs <;> omega
   have hSr2_8 : Sr2 (.arr 8)=[]:=by simp [Sr2,Su]
   have hSr2_9 : Sr2 (.arr 9)=[]:=by simp [Sr2,Su]
   rw [hSk_bA] at htr1; rw [hSu_bA] at htr2
   rw [hSr1_8,hSr1_9,length_reverse] at htd1
   rw [hSr2_8,hSr2_9,length_reverse] at htd2
   simp only [length_nil] at htr1 htr2 htd1 htd2
   have hstep_t : tr1+(td1+(tu+(tr2+(td2+(tv+tc)))))≤ StepB:=by
    have hnm' : n≤ m+1:=hnm
    have he_len' : (encodeNat e.1).length+(encodeNat e.2.1).length +(encodeNat e.2.2).length+3≤ (eRw g.2).length:=he_len
    have h1 : (70*(n - 1)+60)*((encodeNat e.1).length+(encodeNat e.2.1).length) ≤
     (70*L+60)*L:=Nat.mul_le_mul (by omega) (by omega)
    have h2 : (70*(n - 1)+60)*(encodeNat e.1).length +(70*(n - 1)+60)*(encodeNat e.2.1).length =
     (70*(n - 1)+60)*((encodeNat e.1).length+(encodeNat e.2.1).length):=by ring
    have h3 : m*(m+1)≤ L*(L+1):=Nat.mul_le_mul hm_le (by omega)
    have hpoly : (70*L+60)*L+16*(L*(L+1))+50*L+220≤ 160*(L+2) ^ 2:=by
     have ha : (70*L+60)*L+16*(L*(L+1))+50*L+220=86*L ^ 2+126*L+220:=by ring
     have hb : 160*(L+2) ^ 2=160*L ^ 2+640*L+640:=by ring
     rw [ha,hb]; have : 0≤ L ^ 2:=Nat.zero_le _; omega
    dsimp only [StepB] at htu htv ⊢
    omega
   refine ⟨tr1+(td1+(tu+(tr2+(td2+(tv+tc))))),vc,Sfin,hstep_t,
    by simp [Sfin,Sv,Sd2,Sr2,Su,Sd1,Sr1,rNA rI aV,rNA rI aU,hki],
    by simp [Sfin,Sv,Sd2,Sr2,Su,Sd1,Sr1,rNA rM aV,rNA rM aU,hkm],
    by simp [Sfin,Sv],by simp [Sfin,Sv],?_,pS her1 (pS hed1 (pS heu (pS her2 (pS hed2 (pS hev hec)))))⟩
   refine ⟨uL++[uVal],vL++[vVal],by simp [huLen],
    fun x hx=>by
     rcases List.mem_append.mp hx with h1 | h2
     · exact huBnd x h1
     · simp only [List.mem_singleton] at h2; subst h2; dsimp only [uVal]; split_ifs <;> omega,
    fun hok'=>by
     rw [← hok2_eq] at hok'
     simp only [ok2,ok1,Bool.and_eq_true,decide_eq_true_eq] at hok'
     rw [huEq hok'.1.1,htakeU]; simp [uVal,hok'.1.2],
    by simp [hvLen],
    fun x hx=>by
     rcases List.mem_append.mp hx with h1 | h2
     · exact hvBnd x h1
     · simp only [List.mem_singleton] at h2; subst h2; dsimp only [vVal]; split_ifs <;> omega,
    fun hok'=>by
     rw [← hok2_eq] at hok'
     simp only [ok2,ok1,Bool.and_eq_true,decide_eq_true_eq] at hok'
     rw [hvEq hok'.1.1,htakeV]; simp [vVal,hok'.2],
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
   · simp only [uNe (aNR aU rI),Sfin,Sv,Sd2,Sr2,Su,uNe (show aB aU≠.rTm by decide),uNe (show aB aU≠.inp by decide),uNe (aN9 aU),uNe (aN8 aU),uNe (show aB aU≠aB aV by decide),uNe (aNR aU rB),uNe (aNR aU rG),uNe (show aB aU≠.bA by decide),uSf]
   · simp only [uNe (aNR aV rI),Sfin,Sv,uNe (show aB aV≠.rTm by decide),uNe (show aB aV≠.inp by decide),uNe (aN9 aV),uNe (aN8 aV),uSf]
   · simp [Sfin]
   · simpa using hSfin_rt
   · simp [Sfin,Sv,Sd2,Sr2,Su,Sd1,Sr1,show Bank.raw≠aB aV by decide,show Bank.raw≠aB aU by decide,hSk_raw]
   · simp [Sfin,Sv,Sd2,Sr2,Su,Sd1,Sr1,rNA rN aV,rNA rN aU,hSk_N]
   · simp [Sfin,Sv,Sd2,Sr2,Su,Sd1,Sr1,rNA rA aV,rNA rA aU,hSk_A]
   · simp [Sfin,Sv,rNA rG aV,hok2_eq]
   · intro r
     by_cases hI : r=rI
     · subst hI; simp [unL]; omega
     · by_cases hG : r=rG
       · subst hG; simp [Sfin,Sv,rNA rG aV,unL]; split_ifs <;> omega
       · by_cases hB : r=rB
         · subst hB; simp [Sfin,Sv,rNA rB aV,unL,vVal]; split_ifs <;> omega
         · simp [Sfin,Sv,Sd2,Sr2,Su,Sd1,Sr1,rNA r aV,rNA r aU,hI,hG,hB,hSk_reg r]
   · intro j hraw hinp hrt hU hV hreg
     by_cases h9 : j=.arr 9
     · subst h9; simp [Sfin,Sv]
     · by_cases h8 : j=.arr 8
       · subst h8; simp [Sfin,Sv,h9]
       · by_cases hb : j=.bA
         · subst hb; simp [Sfin,Sv,Sd2,h9,h8,hV]
         · simp [Sfin,Sv,Sd2,Sr2,Su,Sd1,Sr1,h9,h8,hb,hinp,hrt,hU,hV,hreg rI,hreg rG,hreg rB,hSk_emp j hraw hinp hrt hU hV hreg])
 rcases hInv5 with ⟨uL,vL,huLen,huBnd,huEq,hvLen,hvBnd,hvEq,hS5_U,hS5_V,hS5_inp,hS5_rt,hS5_raw,hS5_N,_,hS5_G,hS5_reg,hS5_emp⟩
 obtain ⟨t6,v6,ht6,_,_,he6⟩:=epCl .rTm v5 S5
 let S6:=update S5 .rTm []
 have htake_all : (List.finRange m).take m=List.finRange m:=List.take_of_length_le (by simp)
 have htakeU_all : (List.ofFn (edgeU g.2)).take m=List.ofFn (edgeU g.2):=List.take_of_length_le (by simp [m])
 have htakeV_all : (List.ofFn (edgeV g.2)).take m=List.ofFn (edgeV g.2):=List.take_of_length_le (by simp [m])
 have hok_all : okPref m=allOk:=by dsimp only [okPref,allOk]; rw [htake_all]
 have hS5_inp_nil : S5 .inp=[]:=by rw [hS5_inp,List.drop_of_length_le (le_refl m)]; rfl
 have hS4_I : (S4 (.reg rI)).length≤ m+1:=hS4_reg rI
 have hS4_8 : S4 (.arr 8)=[]:=by simp [S4,S3,S2,S1,hEmpty (.arr 8) d0 d0 d0 d0 d0 d0]
 have hS4_9 : S4 (.arr 9)=[]:=by simp [S4,S3,S2,S1]
 have hS2_G : (S2 (.reg rG)).length≤ m+1:=by simp [S2,S1]; exact hReg rG
 rw [hS_9] at ht1; rw [hS4_8,hS4_9] at ht5; simp only [length_nil] at ht1 ht5
 have htot : t1+(1+(t3+(1+(t5+t6))))≤ 200*(L+2) ^ 3:=by
  have hnm' : n≤ m+1:=hnm
  have hA_r : (S (.reg rA)).length≤ m+1:=hReg rA
  have hmul : m*(160*(L+2) ^ 2+30*m+25) ≤
   (L+2)*(160*(L+2) ^ 2+30*(L+2)+25):=Nat.mul_le_mul (by omega) (by omega)
  have hpow2 : 2*(L+2) ^ 2≤ (L+2) ^ 3:=by
   have h1 : 2*(L+2) ^ 2≤ (L+2)*(L+2) ^ 2:=nMR _ (by omega)
   have h2 : (L+2)*(L+2) ^ 2=(L+2) ^ 3:=by ring
   omega
  have hpow12 : 2*(L+2)≤ (L+2) ^ 2:=by
   have h1 : 2*(L+2)≤ (L+2)*(L+2):=nMR _ (by omega)
   have h2 : (L+2)*(L+2)=(L+2) ^ 2:=by ring
   omega
  have hge8 : 8≤ (L+2) ^ 3:=by
   have h1 : 2 ^ 3≤ (L+2) ^ 3:=Nat.pow_le_pow_left (by omega) 3; omega
  have hexp : (L+2)*(160*(L+2) ^ 2+30*(L+2)+25) =
   160*(L+2) ^ 3+30*(L+2) ^ 2+25*(L+2):=by ring
  rw [hexp] at hmul
  dsimp only [StepB] at ht5
  omega
 refine ⟨t1+(1+(t3+(1+(t5+t6)))),v6,S6,htot,
  by simp [S6,hS5_G,hok_all],
  fun h=>by simp [S6,show aB aU≠.rTm by decide,hS5_U,huEq (by rw [hok_all]; exact h),htakeU_all],
  fun h=>by simp [S6,show aB aV≠.rTm by decide,hS5_V,hvEq (by rw [hok_all]; exact h),htakeV_all],
  by simp [S6,show aB aU≠.rTm by decide,hS5_U]
     have h1:=aELL uL (m+1) fun x hx=>(huBnd x hx).trans (by omega)
     rw [huLen] at h1; exact h1.trans (nMR _ (Nat.le_succ m)),
  by simp [S6,show aB aV≠.rTm by decide,hS5_V]
     have h1:=aELL vL (m+1) fun x hx=>(hvBnd x hx).trans (by omega)
     rw [hvLen] at h1; exact h1.trans (nMR _ (Nat.le_succ m)),
  by simp [S6,hS5_raw],by simp [S6,hS5_N],by simp [S6,hS5_M,m],
  fun r=>by simp [S6,hS5_reg r],
  fun k hraw hU hV hreg=>by
   by_cases hr : k=.rTm
   · subst hr; simp [S6]
   · by_cases hi : k=.inp
     · subst hi; simp [S6,hS5_inp_nil]
     · simp [S6,hr,hS5_emp k hraw hi hr hU hV hreg],
  pS he1 (pS he2 (pS he3 (pS he4 (pS he5 he6))))⟩
def pNormColorInner : MProg :=
 pCopyRawBlock .oRv .rTm ^ pCopyRawBlock .oRv .rTm ^ pReadRawBlock .oRv .bB ^ pCopyStack .bTm .bA .rTm ^ pEqBitStack ^ cd (fun st=>st.f1) (
  pCmpReg rB rM ^ cd (fun st=>st.f1) (pCopyReg rJ rB) pSk
 ) pSk
def pNormColorOuter : MProg :=
 pCopyRawBlock .inp .rTm ^ pCopyRawBlock .inp .rTm ^ pReadRawBlock .inp .bTm ^ pCopyReg rM rB ^ pCopyStack .raw .oRv .rTm ^ pCopyRawBlock .oRv .rTm ^ pFor rJ rM pNormColorInner ^ pAppendArr aC rB ^ pClear .bTm ^ pClear .rTm
def pNormalizeColors : MProg :=
 pCopyStack .raw .inp .rTm ^ pCopyRawBlock .inp .rTm ^ pFor rI rM pNormColorOuter ^ pClear .rTm
lemma exec_pNormColorInnerLoop (g : GraphInput) (i : Fin g.2.length)
 (v : RS) (S : Bank→ List Sym)
 (hSM : S (.reg rM)=un0 g.2.length)
 (hSB : S (.reg rB)=un0 g.2.length)
 (hOutRev : S .oRv=eRw g.2)
 (hBitTmp : S .bTm=((encodeNat (edgeC g.2 i)).map some).reverse)
 (hBitA : S .bA=[]) (hBitB : S .bB=[])
 (hRT_le : (S .rTm).length≤ (encodeInput g).length)
 (hS8 : S (.arr 8)=[]) (hS9 : S (.arr 9)=[])
 (hReg : aRB S (g.2.length+1)) :
 ∃ (t : ℕ) (v' : RS) (S' : Bank→ List Sym),t≤ 80*((encodeInput g).length+2) ^ 2 ∧S' (.reg rB)=un0 (normC g.2 i) ∧S' .oRv=[]∧S' .bA=[]∧S' .bB=[] ∧(S' .rTm).length≤ (encodeInput g).length ∧S' (.arr 8)=[]∧S' (.arr 9)=[] ∧aRB S' (g.2.length+1) ∧(∀ k,k≠.oRv→ k≠.rTm→ k≠.bA→ k≠.bB → k≠.arr 8→ k≠.arr 9→ k≠.reg rJ→ k≠.reg rB→ S' k=S k) ∧PE (pFor rJ rM pNormColorInner) t (v,S) (v',S'):=by
 let m:=g.2.length
 set L:=(encodeInput g).length
 have hm_le : m≤ L:=by have:=encodeInput_length_ge g; omega
 have hm3 : 3*m≤ L:=by have:=encodeInput_length_ge g; omega
 have hci_le : (encodeNat (edgeC g.2 i)).length≤ L:=by
  have:=encodeNat_len_le_edgesRaw g.2 i.val i.isLt
  have h2 : (eRw g.2).length≤ L:=by dsimp only [L]; rw [encodeInput_eq,length_append]; omega
  simp only [edgeC,List.get_eq_getElem]; omega
 let Inv : ℕ→ (Bank→ List Sym)→ Prop:=fun k Sk =>
  let best:=((List.finRange m).take k).foldl (normCStep g.2 i) m
  Sk (.reg rB)=un0 best ∧Sk .oRv=eRw (g.2.drop k) ∧Sk .bA=[]∧Sk .bB=[] ∧(Sk .rTm).length≤ L ∧aRB Sk (g.2.length+1) ∧(∀ j,j≠.oRv→ j≠.rTm→ j≠.bA→ j≠.bB → j≠.arr 8→ j≠.arr 9→ j≠.reg rJ→ j≠.reg rB→ Sk j=S j)
 have hInit : Inv 0 (update (update (update S
  (.reg rJ) (un0 0)) (.arr 8) []) (.arr 9) []):=by
  refine ⟨by simp [hSB,m],by simp [hOutRev],by simp [hBitA],by simp [hBitB],by simp [hRT_le],
   fun r=>by
    by_cases hJ : r=rJ
    · subst hJ; simp [un0]
    · simp [hJ,hReg r],
   fun j _ _ _ _ h8 h9 hJ _=>by simp [h8,h9,hJ]⟩
 let StepB:=60*L+120
 obtain ⟨t1,v1,S1,ht1,hInv1,_,_,hS1_8,hS1_9,he1⟩ :=
  epFor (by decide : rJ≠rM) pNormColorInner m StepB Inv v S hSM hInit (by
   intro k hk vk Sk hInv hki hkm hk8 hk9
   rcases hInv with ⟨hSk_B,hSk_or,hSk_bA,hSk_bB,hSk_rt,hSk_reg,hSk_fr⟩
   let j : Fin m:=⟨k,hk⟩
   let e:=g.2[k]'hk
   let best:=((List.finRange m).take k).foldl (normCStep g.2 i) m
   have hbest_le : best≤ m:=foldl_normCStep_le g.2 i ((List.finRange m).take k)
   have htake_succ : ((List.finRange m).take (k+1)).foldl (normCStep g.2 i) m =
    normCStep g.2 i best j:=by
    have hk_len : k < (List.finRange m).length:=by simp [hk]
    rw [List.take_succ_eq_append_getElem hk_len,List.foldl_append,List.foldl_cons,List.foldl_nil]
    simp [best,j]
   have hor_split : Sk .oRv=rBk e.1++rBk e.2.1++rBk e.2.2++eRw (g.2.drop (k+1)):=by
    rw [hSk_or,eRwD g.2 k hk]
   have he_len:=encodeNat_len_le_edgesRaw g.2 k hk
   have hed_le : (eRw g.2).length≤ L:=by dsimp only [L]; rw [encodeInput_eq,length_append]; omega
   obtain ⟨ta,va,hta,_,_,hea⟩:=epCpR (by decide : Bank.oRv≠.rTm)
    (encodeNat e.1) (rBk e.2.1++rBk e.2.2++eRw (g.2.drop (k+1)))
    vk Sk (by simpa [rBk,append_assoc] using hor_split)
   let Sa:=update (update Sk .oRv (rBk e.2.1++rBk e.2.2++eRw (g.2.drop (k+1))))
    .rTm ((rBk e.1).reverse++Sk .rTm)
   obtain ⟨tb,vb,htb,_,_,heb⟩:=epCpR (by decide : Bank.oRv≠.rTm)
    (encodeNat e.2.1) (rBk e.2.2++eRw (g.2.drop (k+1)))
    va Sa (by simp [Sa,rBk,append_assoc])
   let Sb:=update (update Sa .oRv (rBk e.2.2++eRw (g.2.drop (k+1))))
    .rTm ((rBk e.2.1).reverse++Sa .rTm)
   obtain ⟨tc,vc,htc,_,_,hec⟩:=epRR (by decide : Bank.oRv≠.bB)
    (encodeNat e.2.2) (eRw (g.2.drop (k+1)))
    vb Sb (by simp [Sb,rBk,append_assoc])
   let Sc:=update (update Sb .oRv (eRw (g.2.drop (k+1))))
    .bB ((encodeNat e.2.2).map some).reverse
   obtain ⟨td,vd,htd,_,_,hed⟩:=epCS
    (by decide : Bank.bTm≠.bA) (by decide : Bank.bTm≠.rTm) (by decide : Bank.bA≠.rTm) vc Sc
   let Sd:=update (update Sc .bA (Sc .bTm)) .rTm []
   obtain ⟨te,ve,hte,hf1e,hee⟩:=exec_pEqBitStack vd Sd
   let Se:=update (update Sd .bA []) .bB []
   have hSc_bt : Sc .bTm=((encodeNat (edgeC g.2 i)).map some).reverse:=by
    simp only [Sc,Sb,Sa,uNe (show Bank.bTm≠.bB by decide),uNe (show Bank.bTm≠.oRv by decide),uNe (show Bank.bTm≠.rTm by decide)]
    rw [hSk_fr .bTm d0 d0 d0 d0 d0 d0 d0 d0,hBitTmp]
   have hSd_bA : Sd .bA=((encodeNat (edgeC g.2 i)).map some).reverse:=by
    simp [Sd,hSc_bt]
   have hSd_bB : Sd .bB=((encodeNat (edgeC g.2 j)).map some).reverse:=by
    simp [Sd,Sc,edgeC,j,e]
   have hf1e_eq : ve.f1=decide (edgeC g.2 j=edgeC g.2 i):=by
    rw [hf1e,hSd_bA,hSd_bB]
    exact decide_eq_decide.mpr ((bitStack_rev_eq_iff _ _).trans eq_comm)
   have hSe_B : Se (.reg rB)=un0 best:=by simp [Se,Sd,Sc,Sb,Sa,hSk_B,best]
   have hSe_M : Se (.reg rM)=un0 m:=by simp [Se,Sd,Sc,Sb,Sa,hkm]
   have hSe_J : Se (.reg rJ)=un0 k:=by simp [Se,Sd,Sc,Sb,Sa,hki]
   have hSe_8 : Se (.arr 8)=[]:=by simp [Se,Sd,Sc,Sb,Sa,hk8]
   have hSe_9 : Se (.arr 9)=[]:=by simp [Se,Sd,Sc,Sb,Sa,hk9]
   let nextBest:=normCStep g.2 i best j
   let Sfin:=update Se (.reg rB) (un0 nextBest)
   have hcond : ∃ (tf : ℕ) (vf : RS),tf≤ 45*m+40 ∧PE (cd (fun st=>st.f1) (pCmpReg rB rM ^ cd (fun st=>st.f1) (pCopyReg rJ rB) pSk) pSk)
    tf (ve,Se) (vf,Sfin):=by
    by_cases hceq : edgeC g.2 j=edgeC g.2 i
    · have hf1t : ve.f1=true:=by simp [hf1e_eq,hceq]
      obtain ⟨tcmp,vcmp,htcmp,hf1c,_,hecmp⟩:=epCm (by decide : rB≠rM) best m ve Se hSe_B hSe_M
      have hSe_89 : update (update Se (.arr 8) []) (.arr 9) []=Se:=by
       funext x; by_cases h9 : x=.arr 9
       · subst h9; simp [hSe_9]
       · by_cases h8 : x=.arr 8
         · subst h8; simp [hSe_8,h9]
         · simp [h8,h9]
      rw [hSe_89] at hecmp
      rw [hSe_8,hSe_9] at htcmp; simp only [length_nil] at htcmp
      by_cases hbm : best=m
      · have hf1ct : vcmp.f1=true:=by simp [hf1c,hbm]
        obtain ⟨tcop,vcop,htcop,_,_,hecop⟩:=epCR (by decide : rJ≠rB) k vcmp Se hSe_J
        rw [hSe_B,hSe_9,unL,length_nil] at htcop
        have hSfin_eq : update (update Se (.reg rB) (un0 k)) (.arr 9) []=Sfin:=by
         funext x; by_cases h9 : x=.arr 9
         · subst h9; simp [Sfin,hSe_9]
         · by_cases hB' : x=.reg rB
           · subst hB'; simp [Sfin,nextBest,normCStep,hceq,hbm,j,m]
           · simp [Sfin,h9,hB']
        rw [hSfin_eq] at hecop
        exact ⟨1+(tcmp+(1+tcop)),vcop,by omega,pCT1 hf1t
         (pS hecmp (pCT1 hf1ct hecop))⟩
      · have hf1cf : vcmp.f1=false:=by simp [hf1c,hbm]
        have hSfin_eq : Sfin=Se:=by
         funext x; by_cases hB' : x=.reg rB
         · subst hB'; simp [Sfin,nextBest,normCStep,hbm,hSe_B,m]
         · simp [Sfin,hB']
        refine ⟨1+(tcmp+(1+1)),vcmp,by omega,?_⟩
        rw [show (vcmp,Sfin)=(vcmp,Se) from congrArg (vcmp,·) hSfin_eq]
        exact pCT1 hf1t
         (pS hecmp (pCF1 hf1cf (Prog.Exec.skip (vcmp,Se))))
    · have hf1f : ve.f1=false:=by simp [hf1e_eq,hceq]
      have hSfin_eq : Sfin=Se:=by
       funext x; by_cases hB' : x=.reg rB
       · subst hB'; simp [Sfin,nextBest,normCStep,hceq,hSe_B]
       · simp [Sfin,hB']
      refine ⟨1+1,ve,by omega,?_⟩
      rw [show (ve,Sfin)=(ve,Se) from congrArg (ve,·) hSfin_eq]
      exact pCF1 hf1f (Prog.Exec.skip (ve,Se))
   obtain ⟨tf,vf,htf,hef⟩:=hcond
   have hSb_bB : Sb .bB=[]:=by simp [Sb,Sa,hSk_bB]
   have hSc_bA : Sc .bA=[]:=by simp [Sc,Sb,Sa,hSk_bA]
   have hSc_rt : (Sc .rTm).length≤ 2*L:=by
    have he_len' : (encodeNat e.1).length+(encodeNat e.2.1).length +(encodeNat e.2.2).length+3≤ (eRw g.2).length:=he_len
    simp [Sc,Sb,Sa,rBL]; omega
   rw [hSb_bB] at htc
   rw [hSc_bt,hSc_bA] at htd
   rw [hSd_bA,hSd_bB] at hte
   simp only [length_nil,length_reverse,List.length_map] at htc htd hte
   have hstep_t : ta+(tb+(tc+(td+(te+tf))))≤ StepB:=by
    dsimp only [StepB]
    have he_len' : (encodeNat e.1).length+(encodeNat e.2.1).length +(encodeNat e.2.2).length+3≤ (eRw g.2).length:=he_len
    have hce2 : (encodeNat (edgeC g.2 j)).length=(encodeNat e.2.2).length:=by
     simp [edgeC,j,e]
    rw [hce2] at hte
    omega
   refine ⟨ta+(tb+(tc+(td+(te+tf)))),vf,Sfin,hstep_t,
    by simp [Sfin,hSe_J],by simp [Sfin,hSe_M],by simp [Sfin,hSe_8],by simp [Sfin,hSe_9],?_,pS hea (pS heb (pS hec (pS hed (pS hee hef))))⟩
   refine ⟨by simp [Sfin,htake_succ,nextBest],
    by simp [Sfin,Se,Sd,Sc],
    by simp [Sfin,Se],by simp [Sfin,Se],
    by simp [Sfin,Se,Sd],
    fun r=>by
     by_cases hJ' : r=rJ
     · subst hJ'; simp [unL]; omega
     · by_cases hB' : r=rB
       · subst hB'; simp [Sfin,unL,nextBest,normCStep]; split_ifs <;> omega
       · simp [Sfin,Se,Sd,Sc,Sb,Sa,hJ',hB',hSk_reg r],
    fun x hor hrt hbA hbB h8 h9 hJ' hB'=>by
     simp [Sfin,Se,Sd,Sc,Sb,Sa,hor,hrt,hbA,hbB,hJ',hB',hSk_fr x hor hrt hbA hbB h8 h9 hJ' hB']⟩)
 rcases hInv1 with ⟨hS1_B,hS1_or,hS1_bA,hS1_bB,hS1_rt,hS1_reg,hS1_fr⟩
 have htake_all : (List.finRange m).take m=List.finRange m:=List.take_of_length_le (by simp)
 have hS1_or_nil : S1 .oRv=[]:=by rw [hS1_or,List.drop_of_length_le (le_refl m)]; rfl
 rw [hS8,hS9] at ht1; simp only [length_nil] at ht1
 have htot : t1≤ 80*(L+2) ^ 2:=by
  have hJ_r:=hReg rJ
  have hm3 : 3*m≤ L:=by have:=encodeInput_length_ge g; omega
  have hmul2 : m*(60*L+120+30*m+25)≤ L*(70*L+145):=Nat.mul_le_mul hm_le (by omega)
  have hpoly : L*(70*L+145)+15*L+3*(L+1)+30≤ 80*(L+2) ^ 2:=by
   have h1 : L*(70*L+145)+15*L+3*(L+1)+30=70*L ^ 2+163*L+33:=by ring
   have h2 : 80*(L+2) ^ 2=80*L ^ 2+320*L+320:=by ring
   rw [h1,h2]; have : 0≤ L ^ 2:=Nat.zero_le _; omega
  dsimp only [StepB] at ht1; omega
 exact ⟨t1,v1,S1,htot,by simpa [normC,htake_all] using hS1_B,hS1_or_nil,hS1_bA,hS1_bB,hS1_rt,hS1_8,hS1_9,hS1_reg,hS1_fr,he1⟩
lemma exec_pNormalizeColors (g : GraphInput) (v : RS) (S : Bank→ List Sym)
 (hRaw : S .raw=encodeInput g) (hSM : S (.reg rM)=un0 g.2.length)
 (hSC : S (aB aC)=[])
 (hS_inp : S .inp=[]) (hS_or : S .oRv=[]) (hS_rt : S .rTm=[])
 (hS_bA : S .bA=[]) (hS_bB : S .bB=[]) (hS_bT : S .bTm=[])
 (hS8 : S (.arr 8)=[]) (hS9 : S (.arr 9)=[])
 (hReg : aRB S (g.2.length+1)) :
 ∃ (t : ℕ) (v' : RS) (S' : Bank→ List Sym),t≤ 200*((encodeInput g).length+2) ^ 3 ∧S' (aB aC)=aE (List.ofFn (normC g.2)) ∧S' .inp=[]∧S' .oRv=[]∧S' .rTm=[] ∧S' .bA=[]∧S' .bB=[]∧S' .bTm=[] ∧S' (.arr 8)=[]∧S' (.arr 9)=[] ∧aRB S' (g.2.length+1) ∧(∀ k,k≠aB aC→ k≠.inp→ k≠.oRv→ k≠.rTm → k≠.bA→ k≠.bB→ k≠.bTm→ k≠.arr 8→ k≠.arr 9 → k≠.reg rI→ k≠.reg rJ→ k≠.reg rB→ S' k=S k) ∧PE pNormalizeColors t (v,S) (v',S'):=by
 let m:=g.2.length
 set L:=(encodeInput g).length
 have hm_le : m≤ L:=by have:=encodeInput_length_ge g; omega
 have hm3 : 3*m≤ L:=by have:=encodeInput_length_ge g; omega
 have h3m_le : 3*m≤ L:=by have:=encodeInput_length_ge g; omega
 obtain ⟨t1,v1,ht1,_,_,he1⟩:=epCS
  (by decide : Bank.raw≠.inp) (by decide : Bank.raw≠.rTm) (by decide : Bank.inp≠.rTm) v S
 let S1:=update (update S .inp (S .raw)) .rTm []
 obtain ⟨t2,v2,ht2,_,_,he2⟩:=epCpR (by decide : Bank.inp≠.rTm)
  (encodeNat g.1) (eRw g.2) v1 S1
  (by simp [S1,hRaw,encodeInput_eq,rBk,append_assoc])
 let S2:=update (update S1 .inp (eRw g.2)) .rTm
  ((rBk g.1).reverse++S1 .rTm)
 have hS2_M : S2 (.reg rM)=un0 m:=by simp [S2,S1,hSM,m]
 have hS2_rt_le : (S2 .rTm).length≤ L:=by
  simp [S2,S1,rBL]; dsimp only [L]; rw [encodeInput_eq,length_append,rBL]; omega
 let Inv : ℕ→ (Bank→ List Sym)→ Prop:=fun k Sk =>
  Sk (aB aC)=aE ((List.ofFn (normC g.2)).take k) ∧Sk .inp=eRw (g.2.drop k) ∧Sk .oRv=[]∧Sk .bA=[]∧Sk .bB=[]∧Sk .bTm=[] ∧(Sk .rTm).length≤ L ∧aRB Sk (g.2.length+1) ∧(∀ j,j≠aB aC→ j≠.inp→ j≠.oRv→ j≠.rTm → j≠.bA→ j≠.bB→ j≠.bTm→ j≠.arr 8→ j≠.arr 9 → j≠.reg rI→ j≠.reg rJ→ j≠.reg rB→ Sk j=S j)
 have hInit : Inv 0 (update (update (update S2
  (.reg rI) (un0 0)) (.arr 8) []) (.arr 9) []):=by
  refine ⟨by simp [S2,S1,aN8 aC,aN9 aC,aNR aC rI,show aB aC≠.rTm by decide,show aB aC≠.inp by decide,hSC,aE],
   by simp [S2],by simp [S2,S1,hS_or],by simp [S2,S1,hS_bA],by simp [S2,S1,hS_bB],
   by simp [S2,S1,hS_bT],by simp [hS2_rt_le],
   fun r=>by
    by_cases hI : r=rI
    · subst hI; simp [un0]
    · simp [S2,S1,hI,hReg r],
   fun j _ hinp _ hrt _ _ _ h8 h9 hI _ _=>by simp [S2,S1,hinp,hrt,h8,h9,hI]⟩
 let StepB:=120*(L+2) ^ 2
 obtain ⟨t3,v3,S3,ht3,hInv3,_,_,hS3_8,hS3_9,he3⟩ :=
  epFor (by decide : rI≠rM) pNormColorOuter m StepB Inv v2 S2 hS2_M hInit (by
   intro k hk vk Sk hInv hki hkm hk8 hk9
   rcases hInv with ⟨hSk_C,hSk_inp,hSk_or,hSk_bA,hSk_bB,hSk_bT,hSk_rt,hSk_reg,hSk_fr⟩
   let i : Fin m:=⟨k,hk⟩
   let e:=g.2[k]'hk
   have hinp_sp : Sk .inp=rBk e.1++rBk e.2.1++rBk e.2.2++eRw (g.2.drop (k+1)):=by
    rw [hSk_inp,eRwD g.2 k hk]
   have he_len:=encodeNat_len_le_edgesRaw g.2 k hk
   have hed_le : (eRw g.2).length≤ L:=by dsimp only [L]; rw [encodeInput_eq,length_append]; omega
   obtain ⟨ta,va,hta,_,_,hea⟩:=epCpR (by decide : Bank.inp≠.rTm)
    (encodeNat e.1) (rBk e.2.1++rBk e.2.2++eRw (g.2.drop (k+1)))
    vk Sk (by simpa [rBk,append_assoc] using hinp_sp)
   let Sa:=update (update Sk .inp (rBk e.2.1++rBk e.2.2++eRw (g.2.drop (k+1))))
    .rTm ((rBk e.1).reverse++Sk .rTm)
   obtain ⟨tb,vb,htb,_,_,heb⟩:=epCpR (by decide : Bank.inp≠.rTm)
    (encodeNat e.2.1) (rBk e.2.2++eRw (g.2.drop (k+1)))
    va Sa (by simp [Sa,rBk,append_assoc])
   let Sb:=update (update Sa .inp (rBk e.2.2++eRw (g.2.drop (k+1))))
    .rTm ((rBk e.2.1).reverse++Sa .rTm)
   obtain ⟨tc,vc,htc,_,_,hec⟩:=epRR (by decide : Bank.inp≠.bTm)
    (encodeNat e.2.2) (eRw (g.2.drop (k+1)))
    vb Sb (by simp [Sb,rBk,append_assoc])
   let Sc:=update (update Sb .inp (eRw (g.2.drop (k+1))))
    .bTm ((encodeNat e.2.2).map some).reverse
   obtain ⟨td,vd,htd,_,_,hed⟩:=epCR (by decide : rM≠rB) m vc Sc (by simp [Sc,Sb,Sa,hkm])
   let Sd:=update (update Sc (.reg rB) (un0 m)) (.arr 9) []
   obtain ⟨te,ve,hte,_,_,hee⟩:=epCS
    (by decide : Bank.raw≠.oRv) (by decide : Bank.raw≠.rTm) (by decide : Bank.oRv≠.rTm) vd Sd
   let Se:=update (update Sd .oRv (Sd .raw)) .rTm []
   have hSd_raw : Sd .raw=encodeInput g:=by
    simp only [Sd,Sc,Sb,Sa,uNe (show Bank.raw≠.arr 9 by decide),uNe (show Bank.raw≠.reg rB by decide),uNe (show Bank.raw≠.bTm by decide),uNe (show Bank.raw≠.inp by decide),uNe (show Bank.raw≠.rTm by decide)]
    rw [hSk_fr .raw d0 d0 d0 d0 d0 d0
     d0 d0 d0 d0 d0 d0,hRaw]
   obtain ⟨tf,vf,htf,_,_,hef⟩:=epCpR (by decide : Bank.oRv≠.rTm)
    (encodeNat g.1) (eRw g.2) ve Se
    (by simp [Se,hSd_raw,encodeInput_eq,rBk,append_assoc])
   let Sf:=update (update Se .oRv (eRw g.2)) .rTm
    ((rBk g.1).reverse++Se .rTm)
   have hSf_reg : aRB Sf (g.2.length+1):=by
    intro r; by_cases hB : r=rB
    · subst hB; simp [Sf,Se,Sd,unL,m]
    · simp [Sf,Se,Sd,Sc,Sb,Sa,hB,hSk_reg r]
   have hSf_rt_le : (Sf .rTm).length≤ L:=by
    simp [Sf,Se,rBL]; dsimp only [L]; rw [encodeInput_eq,length_append,rBL]; omega
   obtain ⟨tg,vg,Sg,htg,hSg_B,hSg_or,hSg_bA,hSg_bB,hSg_rt,hSg_8,hSg_9,hSg_reg,hSg_fr,heg⟩ :=
    exec_pNormColorInnerLoop g i vf Sf
     (by simp [Sf,Se,Sd,Sc,Sb,Sa,hkm,m]) (by simp [Sf,Se,Sd,m])
     (by simp [Sf]) (by simp [Sf,Se,Sd,Sc,edgeC,i,e])
     (by simp [Sf,Se,Sd,Sc,Sb,Sa,hSk_bA]) (by simp [Sf,Se,Sd,Sc,Sb,Sa,hSk_bB])
     hSf_rt_le (by simp [Sf,Se,Sd,Sc,Sb,Sa,hk8]) (by simp [Sf,Se,Sd]) hSf_reg
   have hSg_C : Sg (aB aC)=aE ((List.ofFn (normC g.2)).take k):=by
    rw [hSg_fr (aB aC) d0 d0 d0 d0 (aN8 aC) (aN9 aC)
     (aNR aC rJ) (aNR aC rB)]
    simp [Sf,Se,Sd,Sc,Sb,Sa,aN9 aC,aNR aC rB,show aB aC≠.rTm by decide,show aB aC≠.oRv by decide,show aB aC≠.bTm by decide,show aB aC≠.inp by decide,hSk_C]
   obtain ⟨th,vh,hth,_,_,heh⟩:=epAA aC rB ((List.ofFn (normC g.2)).take k) (normC g.2 i)
    vg Sg hSg_C hSg_B
   let Sh:=update (update (update Sg
    (aB aC) (aE ((List.ofFn (normC g.2)).take k++[normC g.2 i]))) (.arr 8) []) (.arr 9) []
   obtain ⟨tcb,vcb,htcb,_,_,hecb⟩:=epCl .bTm vh Sh
   let Scb:=update Sh .bTm []
   obtain ⟨tcr,vcr,htcr,_,_,hecr⟩:=epCl .rTm vcb Scb
   let Scr:=update Scb .rTm []
   have htake_succ : (List.ofFn (normC g.2)).take (k+1)=(List.ofFn (normC g.2)).take k++[normC g.2 i]:=by
    have hk_len : k < (List.ofFn (normC g.2)).length:=by simp [hk,m]
    rw [List.take_succ_eq_append_getElem hk_len]; simp [i]
   have hpref_len : (aE ((List.ofFn (normC g.2)).take k)).length≤ m*(m+1):=by
    have h1:=aELL ((List.ofFn (normC g.2)).take k) m fun x hx=>by
     have hmem:=List.mem_of_mem_take hx
     rw [List.mem_ofFn] at hmem; rcases hmem with ⟨z,rfl⟩; exact le_of_lt (normC_lt g.2 z)
    have hlen : ((List.ofFn (normC g.2)).take k).length≤ m:=(List.length_take_le k _).trans (le_of_lt hk)
    exact h1.trans (nMR _ hlen)
   have hSb_bT : Sb .bTm=[]:=by simp [Sb,Sa,hSk_bT]
   have hSc_9 : Sc (.arr 9)=[]:=by simp [Sc,Sb,Sa,hk9]
   have hSc_B : (Sc (.reg rB)).length≤ m+1:=by simp [Sc,Sb,Sa]; exact hSk_reg rB
   have hSd_or : Sd .oRv=[]:=by simp [Sd,Sc,Sb,Sa,hSk_or]
   have he_len' : (encodeNat e.1).length+(encodeNat e.2.1).length +(encodeNat e.2.2).length+3≤ (eRw g.2).length:=he_len
   have hSd_rt : (Sd .rTm).length≤ 2*L:=by
    simp [Sd,Sc,Sb,Sa,rBL]; omega
   have hSh_bT : (Sh .bTm).length≤ L:=by
    simp only [Sh,uNe (show Bank.bTm≠.arr 9 by decide),uNe (show Bank.bTm≠.arr 8 by decide),uNe (show Bank.bTm≠aB aC by decide)]
    rw [hSg_fr .bTm d0 d0 d0 d0 d0 d0 d0 d0]
    simp [Sf,Se,Sd,Sc]; omega
   have hScb_rt : (Scb .rTm).length≤ L:=by
    simp only [Scb,Sh,uNe (show Bank.rTm≠.bTm by decide),uNe (show Bank.rTm≠.arr 9 by decide),uNe (show Bank.rTm≠.arr 8 by decide),uNe (show Bank.rTm≠aB aC by decide)]
    exact hSg_rt
   have hgn_len : (encodeNat g.1).length≤ L:=by
    dsimp only [L]; rw [encodeInput_eq,length_append,rBL]; omega
   rw [hSb_bT] at htc; rw [hSc_9] at htd; rw [hSd_raw,hSd_or] at hte
   rw [hSg_8,hSg_9] at hth
   simp only [length_nil] at htc htd hte hth
   have hstep_t : ta+(tb+(tc+(td+(te+(tf+(tg+(th+(tcb+tcr))))))))≤ StepB:=by
    have hL : (encodeInput g).length=L:=rfl
    rw [hL] at htg
    have hnc:=normC_lt g.2 i
    have hmul_c : m*(m+1)≤ (L+2) ^ 2:=by
     have : m*(m+1)≤ (L+2)*(L+2):=Nat.mul_le_mul (by omega) (by omega)
     have hsq : (L+2)*(L+2)=(L+2) ^ 2:=by ring
     omega
    have h1 : 80*(L+2) ^ 2+8*(L+2) ^ 2+60*L+120≤ 120*(L+2) ^ 2:=by
     have hsq : (L+2) ^ 2=L ^ 2+4*L+4:=by ring
     rw [hsq]; have : 0≤ L ^ 2:=Nat.zero_le _; omega
    dsimp only [StepB] at htg ⊢
    omega
   have hScr_I : Scr (.reg rI)=un0 k:=by
    simp only [Scr,Scb,Sh,uNe (show Bank.reg rI≠.rTm by decide),uNe (show Bank.reg rI≠.bTm by decide),uNe (show Bank.reg rI≠.arr 9 by decide),uNe (show Bank.reg rI≠.arr 8 by decide),uNe (rNA rI aC)]
    rw [hSg_fr (.reg rI) d0 d0 d0 d0 d0 d0 d0 d0]
    simp [Sf,Se,Sd,Sc,Sb,Sa,hki]
   have hScr_M : Scr (.reg rM)=un0 m:=by
    simp only [Scr,Scb,Sh,uNe (show Bank.reg rM≠.rTm by decide),uNe (show Bank.reg rM≠.bTm by decide),uNe (show Bank.reg rM≠.arr 9 by decide),uNe (show Bank.reg rM≠.arr 8 by decide),uNe (rNA rM aC)]
    rw [hSg_fr (.reg rM) d0 d0 d0 d0 d0 d0 d0 d0]
    simp [Sf,Se,Sd,Sc,Sb,Sa,hkm]
   refine ⟨ta+(tb+(tc+(td+(te+(tf+(tg+(th+(tcb+tcr)))))))),vcr,Scr,hstep_t,hScr_I,hScr_M,by simp [Scr,Scb,Sh],by simp [Scr,Scb,Sh],?_,pS hea (pS heb (pS hec (pS hed
    (pS hee (pS hef (pS heg (pS heh (pS hecb hecr))))))))⟩
   refine ⟨by simp [Scr,Scb,Sh,aNR aC rI,aN8 aC,aN9 aC,show aB aC≠.rTm by decide,show aB aC≠.bTm by decide,htake_succ],
    by simp only [uNe (show Bank.inp≠.reg rI by decide),Scr,Scb,Sh,uNe (show Bank.inp≠.rTm by decide),uNe (show Bank.inp≠.bTm by decide),uNe (show Bank.inp≠.arr 9 by decide),uNe (show Bank.inp≠.arr 8 by decide),uNe (show Bank.inp≠aB aC by decide)]
       rw [hSg_fr .inp d0 d0 d0 d0 d0 d0 d0 d0]
       simp [Sf,Se,Sd,Sc],
    by simp [Scr,Scb,Sh,show Bank.oRv≠aB aC by decide,hSg_or],
    by simp [Scr,Scb,Sh,show Bank.bA≠aB aC by decide,hSg_bA],
    by simp [Scr,Scb,Sh,show Bank.bB≠aB aC by decide,hSg_bB],
    by simp [Scr,Scb],by simp [Scr],
    fun r=>by
     by_cases hI' : r=rI
     · subst hI'; simp [unL]; omega
     · simp [Scr,Scb,Sh,rNA r aC,hI',hSg_reg r],
    fun j hC' hinp hor hrt hbA hbB hbT h8 h9 hI' hJ' hB'=>by
     simp only [uNe hI',Scr,Scb,Sh,uNe hrt,uNe hbT,uNe h9,uNe h8,uNe hC']
     rw [hSg_fr j hor hrt hbA hbB h8 h9 hJ' hB']
     simp only [Sf,Se,Sd,Sc,Sb,Sa,uNe hrt,uNe hor,uNe h9,uNe hB',uNe hbT,uNe hinp]
     exact hSk_fr j hC' hinp hor hrt hbA hbB hbT h8 h9 hI' hJ' hB'⟩)
 rcases hInv3 with ⟨hS3_C,hS3_inp,hS3_or,hS3_bA,hS3_bB,hS3_bT,hS3_rt,hS3_reg,hS3_fr⟩
 obtain ⟨t4,v4,ht4,_,_,he4⟩:=epCl .rTm v3 S3
 let S4:=update S3 .rTm []
 have htake_all : (List.ofFn (normC g.2)).take m=List.ofFn (normC g.2):=List.take_of_length_le (by simp [m])
 have hS3_inp_nil : S3 .inp=[]:=by rw [hS3_inp,List.drop_of_length_le (le_refl m)]; rfl
 have hS2_8 : S2 (.arr 8)=[]:=by simp [S2,S1,hS8]
 have hS2_9 : S2 (.arr 9)=[]:=by simp [S2,S1,hS9]
 have hS2_I_len : (S2 (.reg rI)).length≤ m+1:=by simp [S2,S1]; exact hReg rI
 have hgn_len : (encodeNat g.1).length≤ L:=by
  dsimp only [L]; rw [encodeInput_eq,length_append,rBL]; omega
 rw [hRaw,hS_inp,hS_rt] at ht1
 rw [hS2_8,hS2_9] at ht3
 simp only [length_nil] at ht1 ht3
 have htot : t1+(t2+(t3+t4))≤ 200*(L+2) ^ 3:=by
  have hmul : m*(120*(L+2) ^ 2+30*m+25) ≤
   (L+2)*(120*(L+2) ^ 2+10*(L+2)+25) :=
   Nat.mul_le_mul (by omega) (by omega)
  have hexp : (L+2)*(120*(L+2) ^ 2+10*(L+2)+25) =
   120*(L+2) ^ 3+10*(L+2) ^ 2+25*(L+2):=by ring
  rw [hexp] at hmul
  have hpow2 : (L+2) ^ 2≤ (L+2) ^ 3:=Nat.pow_le_pow_right (by omega) d0
  have hpow12 : L+2≤ (L+2) ^ 2:=Nat.le_self_pow d0 (L+2)
  have hpow1 : L+2≤ (L+2) ^ 3:=le_trans hpow12 hpow2
  have hge1 : 1≤ (L+2) ^ 3:=le_trans (by omega) hpow1
  dsimp only [StepB] at ht3
  omega
 refine ⟨t1+(t2+(t3+t4)),v4,S4,htot,
  by simp [S4,show aB aC≠.rTm by decide,hS3_C,htake_all],
  by simp [S4,hS3_inp_nil],by simp [S4,hS3_or],by simp [S4],
  by simp [S4,hS3_bA],by simp [S4,hS3_bB],by simp [S4,hS3_bT],
  by simp [S4,hS3_8],by simp [S4,hS3_9],
  fun r=>by simp [S4,hS3_reg r],
  fun k hC' hinp hor hrt hbA hbB hbT h8 h9 hI' hJ' hB'=>by
   simp [S4,hrt,hS3_fr k hC' hinp hor hrt hbA hbB hbT h8 h9 hI' hJ' hB'],
  pS he1 (pS he2 (pS he3 he4))⟩
lemma countP_finRange_eq_selCount {m : ℕ} (inI : Fin m→ Bool) :
 (List.finRange m).countP (fun i=>inI i)=selCount inI:=by
 unfold selCount
 rw [List.countP_eq_length_filter]
 have h1 : (Finset.univ.filter fun i : Fin m=>inI i=true) =
  ((List.finRange m).filter fun i=>inI i).toFinset:=by
  ext i; simp
 rw [h1,List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
lemma encodeOutput_some_eq (es : List ColoredEdge) :
 encodeOutput (some es)=some true :: eRw es:=by
 unfold encodeOutput eRw encodeNaturals
 induction es with
 | nil=>rfl
 | cons e rest ih=>simp [append_assoc] at ih ⊢
def pCountSelBody : MProg :=
 pGetArr aI rI rA ^ pIsNonZero rA ^ cd (fun st=>st.f1) (pInc rC) pSk
def pEmitEdgesBody : MProg :=
 pGetArr aI rI rA ^ pIsNonZero rA ^ cd (fun st=>st.f1) (
  pCopyRawBlock .inp .oRv ^ pCopyRawBlock .inp .oRv ^ pCopyRawBlock .inp .oRv
 ) (
  pCopyRawBlock .inp .rTm ^ pCopyRawBlock .inp .rTm ^ pCopyRawBlock .inp .rTm
 )
def pEmitOutput : MProg :=
 pSetZero rC ^ pFor rI rM pCountSelBody ^ pCopyReg rN rD ^ pDec rD ^ pCmpReg rC rD ^ cd (fun st=>st.f1) (
  pCopyStack .raw .inp .rTm ^ pCopyRawBlock .inp .rTm ^ pFor rI rM pEmitEdgesBody ^ pRevTransfer .oRv .out ^ pu .out (fun _=>some true)
 ) (pu .out (fun _=>some false))
lemma exec_pEmitOutput (g : GraphInput) (hn2 : 2≤ g.1) (hnm : g.1≤ g.2.length+1)
 (inI : Fin g.2.length→ Bool) (v : RS) (S : Bank→ List Sym)
 (hRaw : S .raw=encodeInput g)
 (hSN : S (.reg rN)=un0 g.1) (hSM : S (.reg rM)=un0 g.2.length)
 (hSInI : S (aB aI)=aE (bLs inI))
 (hS_out : S .out=[]) (hS_inp : S .inp=[]) (hS_or : S .oRv=[]) (hS_rt : S .rTm=[])
 (hS8 : S (.arr 8)=[]) (hS9 : S (.arr 9)=[])
 (hReg : aRB S (g.2.length+1)) :
 let outVal:=if selCount inI=g.1 - 1 then some (filterSel g.2 inI) else none
 ∃ (t : ℕ) (v' : RS) (S' : Bank→ List Sym),t≤ 250*((encodeInput g).length+2) ^ 2 ∧S' .out=encodeOutput outVal ∧PE pEmitOutput t (v,S) (v',S'):=by
 intro outVal
 set n:=g.1
 let m:=g.2.length
 set L:=(encodeInput g).length
 have hm_le : m≤ L:=by have:=encodeInput_length_ge g; omega
 have hm3 : 3*m≤ L:=by have:=encodeInput_length_ge g; omega
 have hlenI : (aE (bLs inI)).length≤ 2*(m+1) :=
  (arrEnc_boolList_length_le inI).trans (by omega)
 obtain ⟨t1,v1,ht1,_,_,he1⟩:=epSZ rC v S
 let S1:=update S (.reg rC) (un0 0)
 let InvC : ℕ→ (Bank→ List Sym)→ Prop:=fun k Sk =>
  Sk (.reg rC)=un0 (((List.finRange m).take k).countP fun i=>inI i) ∧aRB Sk (g.2.length+1) ∧(∀ j,j≠.arr 8→ j≠.arr 9→ j≠.reg rI→ j≠.reg rA→ j≠.reg rC→ Sk j=S j)
 have hS1_M : S1 (.reg rM)=un0 m:=by simp [S1,hSM,m]
 have hInitC : InvC 0 (update (update (update S1
  (.reg rI) (un0 0)) (.arr 8) []) (.arr 9) []):=by
  refine ⟨by simp [S1],fun r=>by
   by_cases hI : r=rI
   · subst hI; simp [un0]
   · by_cases hC' : r=rC
     · subst hC'; simp [S1,un0]
     · simp [S1,hI,hC',hReg r],
   fun j h8 h9 hI _ hC'=>by simp [S1,h8,h9,hI,hC']⟩
 let StepC:=60*m+80
 obtain ⟨t2,v2,S2,ht2,hInv2,_,_,hS2_8,hS2_9,he2⟩ :=
  epFor (by decide : rI≠rM) pCountSelBody m StepC InvC v1 S1 hS1_M hInitC (by
   intro k hk vk Sk hInv hki hkm hk8 hk9
   let a : Fin m:=⟨k,hk⟩
   have hSk_I : Sk (aB aI)=aE (bLs inI):=by
    rw [hInv.2.2 _ (aN8 aI) (aN9 aI) (aNR aI rI)
     (aNR aI rA) (aNR aI rC),hSInI]
   obtain ⟨ta,va,hta,_,_,hea⟩:=epGA aI (by decide : rI≠rA)
    (bLs inI) k (by simp [bLL,hk,m]) vk Sk hSk_I hki
   let Sa:=update (update (update Sk
    (.reg rA) (un0 (if inI a then 1 else 0))) (.arr 8) []) (.arr 9) []
   have hSa_eq : update (update (update Sk
    (.reg rA) (un0 ((bLs inI)[k]'(by simp [bLL,hk,m])))) (.arr 8) []) (.arr 9) []=Sa:=by
    simp only [Sa,bLs,List.getElem_ofFn,a]
   rw [hSa_eq] at hea
   obtain ⟨vb,hf1b,heb⟩:=epNZ rA (if inI a then 1 else 0) va Sa (by simp [Sa])
   rw [hk8,hk9] at hta; simp only [length_nil,bLL] at hta
   have hcnt_le : ((List.finRange m).take k).countP (fun i=>inI i)≤ k:=by
    exact (List.countP_le_length).trans (List.length_take_le _ _)
   have htake_succ : ((List.finRange m).take (k+1)).countP (fun i=>inI i) =
    ((List.finRange m).take k).countP (fun i=>inI i)+(if inI a then 1 else 0):=by
    have hk_len : k < (List.finRange m).length:=by simp [hk]
    rw [List.take_succ_eq_append_getElem hk_len,List.countP_append]
    simp [a]
   have hSa_C : Sa (.reg rC)=un0 (((List.finRange m).take k).countP fun i=>inI i):=by
    simp [Sa,hInv.1]
   have hSk_A:=hInv.2.1 rA
   cases hia : inI a with
   | true =>
    let Sc:=update Sa (.reg rC) (un0 (((List.finRange m).take k).countP (fun i=>inI i)+1))
    have heinc : PE (pInc rC) 1 (vb,Sa) (vb,Sc):=epIn rC _ vb Sa hSa_C
    refine ⟨ta+(1+(1+1)),vb,Sc,by dsimp only [StepC]; omega,
     by simp [Sc,Sa,hki],by simp [Sc,Sa,hkm],by simp [Sc,Sa],by simp [Sc,Sa],?_,pS hea (pS heb (pCT1 (by simp [hf1b,hia]) heinc))⟩
    refine ⟨by simp [Sc,htake_succ,hia],fun r=>by
     by_cases hI' : r=rI
     · subst hI'; simp [unL]; omega
     · by_cases hC' : r=rC
       · subst hC'; simp [Sc,unL]; omega
       · by_cases hA' : r=rA
         · subst hA'; simp [Sc,Sa,hia,unL]
         · simp [Sc,Sa,hI',hC',hA',hInv.2.1 r],
     fun j h8 h9 hI' hA' hC'=>by simp [Sc,Sa,h8,h9,hI',hA',hC',hInv.2.2 j h8 h9 hI' hA' hC']⟩
   | false =>
    refine ⟨ta+(1+(1+1)),vb,Sa,by dsimp only [StepC]; omega,
     by simp [Sa,hki],by simp [Sa,hkm],by simp [Sa],by simp [Sa],?_,pS hea (pS heb (pCF1 (by simp [hf1b,hia]) (Prog.Exec.skip (vb,Sa))))⟩
    refine ⟨by simp [Sa,htake_succ,hia,hInv.1],fun r=>by
     by_cases hI' : r=rI
     · subst hI'; simp [unL]; omega
     · by_cases hA' : r=rA
       · subst hA'; simp [Sa,hia,unL]
       · simp [Sa,hI',hA',hInv.2.1 r],
     fun j h8 h9 hI' hA' hC'=>by simp [Sa,h8,h9,hI',hA',hInv.2.2 j h8 h9 hI' hA' hC']⟩)
 have htake_all : (List.finRange m).take m=List.finRange m:=List.take_of_length_le (by simp)
 have hS2_C : S2 (.reg rC)=un0 (selCount inI):=by
  rw [hInv2.1,htake_all,countP_finRange_eq_selCount]
 have hS2_N : S2 (.reg rN)=un0 n:=by
  rw [hInv2.2.2 _ d0 d0 d0 d0 d0,hSN]
 have hS2_M : S2 (.reg rM)=un0 m:=by
  rw [hInv2.2.2 _ d0 d0 d0 d0 d0,hSM]
 have hS2_out : S2 .out=[]:=by
  rw [hInv2.2.2 _ d0 d0 d0 d0 d0,hS_out]
 obtain ⟨t3,v3,ht3,_,_,he3⟩:=epCR (by decide : rN≠rD) n v2 S2 hS2_N
 let S3:=update (update S2 (.reg rD) (un0 n)) (.arr 9) []
 let S4:=update S3 (.reg rD) (un0 (n - 1))
 have he4 : PE (pDec rD) 1 (v3,S3) (v3,S4):=by
  have h1 : S3 (.reg rD)=un0 ((n - 1)+1):=by simp [S3]; congr 1; omega
  simpa [S4] using epDe rD (n - 1) v3 S3 h1
 have hS4_C : S4 (.reg rC)=un0 (selCount inI):=by simp [S4,S3,hS2_C]
 have hS4_D : S4 (.reg rD)=un0 (n - 1):=by simp [S4]
 have hS4_8 : S4 (.arr 8)=[]:=by simp [S4,S3,hS2_8]
 have hS4_9 : S4 (.arr 9)=[]:=by simp [S4,S3]
 obtain ⟨t5,v5,ht5,hf15,_,he5⟩:=epCm (by decide : rC≠rD) (selCount inI) (n - 1) v3 S4 hS4_C hS4_D
 have hS4_89 : update (update S4 (.arr 8) []) (.arr 9) []=S4:=by
  funext j; by_cases h9 : j=.arr 9
  · subst h9; simp [hS4_9]
  · by_cases h8 : j=.arr 8
    · subst h8; simp [hS4_8,h9]
    · simp [h9,h8]
 rw [hS4_89] at he5
 have hS1_8 : S1 (.arr 8)=[]:=by simp [S1,hS8]
 have hS1_9 : S1 (.arr 9)=[]:=by simp [S1,hS9]
 rw [hS1_8,hS1_9] at ht2
 rw [hS2_9] at ht3
 rw [hS4_8,hS4_9] at ht5
 simp only [length_nil] at ht2 ht3 ht5
 have hsel_le : selCount inI≤ m:=by
  unfold selCount; exact (Finset.card_filter_le _ _).trans (by simp [m])
 have hpre : t1+(t2+(t3+(1+t5)))≤ 100*(L+2) ^ 2:=by
  have:=hReg rC; have:=hReg rI; have:=hInv2.2.1 rD
  have hS1_I : (S1 (.reg rI)).length≤ m+1:=by simp [S1]; exact hReg rI
  dsimp only [StepC] at ht2
  have hmul : m*(60*m+80+30*m+25)≤ L*(90*L+105):=Nat.mul_le_mul hm_le (by omega)
  have hpoly : (3*(L+1)+2)+(L*(90*L+105)+15*L+3*(L+1)+30) +(9*(L+1)+3*(L+1)+10)+1+(30*(L+1)+20)≤ 100*(L+2) ^ 2:=by
   have h1 : (3*(L+1)+2)+(L*(90*L+105)+15*L+3*(L+1)+30) +(9*(L+1)+3*(L+1)+10)+1+(30*(L+1)+20)=90*L ^ 2+168*L+111:=by ring
   have h2 : 100*(L+2) ^ 2=100*L ^ 2+400*L+400:=by ring
   rw [h1,h2]; have : 0≤ L ^ 2:=Nat.zero_le _; omega
  omega
 by_cases hhit : selCount inI=n - 1
 · have hf1t : v5.f1=true:=by simp [hf15,hhit]
   have hS4_raw : S4 .raw=encodeInput g:=by
    simp only [S4,S3,uNe (by decide : Bank.raw≠.reg rD),uNe (by decide : Bank.raw≠.arr 9)]
    rw [hInv2.2.2 _ d0 d0 d0 d0 d0,hRaw]
   have hS4_inp : S4 .inp=[]:=by
    simp only [S4,S3,uNe (by decide : Bank.inp≠.reg rD),uNe (by decide : Bank.inp≠.arr 9)]
    rw [hInv2.2.2 _ d0 d0 d0 d0 d0,hS_inp]
   have hS4_or : S4 .oRv=[]:=by
    simp only [S4,S3,uNe (by decide : Bank.oRv≠.reg rD),uNe (by decide : Bank.oRv≠.arr 9)]
    rw [hInv2.2.2 _ d0 d0 d0 d0 d0,hS_or]
   have hS4_rt : S4 .rTm=[]:=by
    simp only [S4,S3,uNe (by decide : Bank.rTm≠.reg rD),uNe (by decide : Bank.rTm≠.arr 9)]
    rw [hInv2.2.2 _ d0 d0 d0 d0 d0,hS_rt]
   have hS4_out : S4 .out=[]:=by simp [S4,S3,hS2_out]
   have hS4_I : S4 (aB aI)=aE (bLs inI):=by
    simp only [S4,S3,uNe (aNR aI rD),uNe (aN9 aI)]
    rw [hInv2.2.2 _ (aN8 aI) (aN9 aI) (aNR aI rI)
     (aNR aI rA) (aNR aI rC),hSInI]
   have hS4_M : S4 (.reg rM)=un0 m:=by simp [S4,S3,hS2_M]
   have hS4_reg : aRB S4 (g.2.length+1):=by
    intro r; by_cases hD : r=rD
    · subst hD; simp [S4,unL]; omega
    · simp [S4,S3,hD,hInv2.2.1 r]
   obtain ⟨t6,v6,ht6,_,_,he6⟩:=epCS
    (by decide : Bank.raw≠.inp) (by decide : Bank.raw≠.rTm) (by decide : Bank.inp≠.rTm) v5 S4
   let S6:=update (update S4 .inp (S4 .raw)) .rTm []
   obtain ⟨t7,v7,ht7,_,_,he7⟩:=epCpR (by decide : Bank.inp≠.rTm)
    (encodeNat g.1) (eRw g.2) v6 S6
    (by simp [S6,hS4_raw,encodeInput_eq,rBk,append_assoc])
   let S7:=update (update S6 .inp (eRw g.2)) .rTm
    ((rBk g.1).reverse++S6 .rTm)
   let selPref : ℕ→ List ColoredEdge:=fun k =>
    ((List.finRange m).take k).filterMap fun i=>if inI i then some (g.2.get i) else none
   let InvE : ℕ→ (Bank→ List Sym)→ Prop:=fun k Sk =>
    Sk .inp=eRw (g.2.drop k) ∧Sk .oRv=(eRw (selPref k)).reverse ∧Sk .out=[] ∧Sk (aB aI)=aE (bLs inI) ∧aRB Sk (g.2.length+1)
   have hInitE : InvE 0 (update (update (update S7
    (.reg rI) (un0 0)) (.arr 8) []) (.arr 9) []):=by
    refine ⟨by simp [S7],by simp [S7,S6,hS4_or,selPref,eRw,encodeNaturals],
     by simp [S7,S6,hS4_out],
     by simp [S7,S6,aN8 aI,aN9 aI,aNR aI rI,show aB aI≠.rTm by decide,show aB aI≠.inp by decide,hS4_I],
     fun r=>by
      by_cases hI : r=rI
      · subst hI; simp [un0]
      · simp [S7,S6,hI,hS4_reg r]⟩
   let StepE:=70*L+130
   obtain ⟨t8,v8,S8,ht8,hInv8,_,_,_,_,he8⟩ :=
    epFor (by decide : rI≠rM) pEmitEdgesBody m StepE InvE v7 S7 (by simp [S7,S6,hS4_M]) hInitE (by
     intro k hk vk Sk hInv hki hkm hk8 hk9
     rcases hInv with ⟨hSk_inp,hSk_or,hSk_out,hSk_I,hSk_reg⟩
     let a : Fin m:=⟨k,hk⟩
     let e:=g.2[k]'hk
     have hinp_sp : Sk .inp=rBk e.1++rBk e.2.1++rBk e.2.2++eRw (g.2.drop (k+1)):=by
      rw [hSk_inp,eRwD g.2 k hk]
     have he_len' : (encodeNat e.1).length+(encodeNat e.2.1).length +(encodeNat e.2.2).length+3≤ (eRw g.2).length:=encodeNat_len_le_edgesRaw g.2 k hk
     have hed_le : (eRw g.2).length≤ L:=by dsimp only [L]; rw [encodeInput_eq,length_append]; omega
     obtain ⟨ta,va,hta,_,_,hea⟩:=epGA aI (by decide : rI≠rA)
      (bLs inI) k (by simp [bLL,hk,m]) vk Sk hSk_I hki
     let Sa:=update (update (update Sk
      (.reg rA) (un0 (if inI a then 1 else 0))) (.arr 8) []) (.arr 9) []
     have hSa_eq : update (update (update Sk
      (.reg rA) (un0 ((bLs inI)[k]'(by simp [bLL,hk,m])))) (.arr 8) []) (.arr 9) []=Sa:=by
      simp only [Sa,bLs,List.getElem_ofFn,a]
     rw [hSa_eq] at hea
     obtain ⟨vb,hf1b,heb⟩:=epNZ rA (if inI a then 1 else 0) va Sa (by simp [Sa])
     rw [hk8,hk9] at hta; simp only [length_nil,bLL] at hta
     have hSk_A : (Sk (.reg rA)).length≤ m+1:=hSk_reg rA
     have hsel_succ : selPref (k+1)=selPref k++(if inI a then [e] else []):=by
      dsimp only [selPref]
      have hk_len : k < (List.finRange m).length:=by simp [hk]
      rw [List.take_succ_eq_append_getElem hk_len,List.filterMap_append]
      cases hia' : inI a <;> simp [a,e,hia']
     have hSa_inp : Sa .inp=rBk e.1++rBk e.2.1++rBk e.2.2++eRw (g.2.drop (k+1)):=by
      simp [Sa,hinp_sp]
     cases hia : inI a with
     | true =>
      obtain ⟨tb1,vb1,htb1,_,_,heb1⟩:=epCpR (by decide : Bank.inp≠.oRv)
       (encodeNat e.1) (rBk e.2.1++rBk e.2.2++eRw (g.2.drop (k+1)))
       vb Sa (by simpa [rBk,append_assoc] using hSa_inp)
      let Sb1:=update (update Sa .inp (rBk e.2.1++rBk e.2.2++eRw (g.2.drop (k+1))))
       .oRv ((rBk e.1).reverse++Sa .oRv)
      obtain ⟨tb2,vb2,htb2,_,_,heb2⟩:=epCpR (by decide : Bank.inp≠.oRv)
       (encodeNat e.2.1) (rBk e.2.2++eRw (g.2.drop (k+1)))
       vb1 Sb1 (by simp [Sb1,rBk,append_assoc])
      let Sb2:=update (update Sb1 .inp (rBk e.2.2++eRw (g.2.drop (k+1))))
       .oRv ((rBk e.2.1).reverse++Sb1 .oRv)
      obtain ⟨tb3,vb3,htb3,_,_,heb3⟩:=epCpR (by decide : Bank.inp≠.oRv)
       (encodeNat e.2.2) (eRw (g.2.drop (k+1)))
       vb2 Sb2 (by simp [Sb2,rBk,append_assoc])
      let Sb3:=update (update Sb2 .inp (eRw (g.2.drop (k+1))))
       .oRv ((rBk e.2.2).reverse++Sb2 .oRv)
      have hSb3_or : Sb3 .oRv=(eRw (selPref (k+1))).reverse:=by
       rw [hsel_succ,if_pos hia,eRwA,List.reverse_append,eRwC,eRwN,List.append_nil,List.reverse_append,List.reverse_append]
       simp [Sb3,Sb2,Sb1,Sa,hSk_or,append_assoc]
      refine ⟨ta+(1+(1+(tb1+(tb2+tb3)))),vb3,Sb3,by dsimp only [StepE]; omega,
       by simp [Sb3,Sb2,Sb1,Sa,hki],by simp [Sb3,Sb2,Sb1,Sa,hkm],
       by simp [Sb3,Sb2,Sb1,Sa],by simp [Sb3,Sb2,Sb1,Sa],?_,pS hea (pS heb (pCT1 (by simp [hf1b,hia])
        (pS heb1 (pS heb2 heb3))))⟩
      refine ⟨by simp [Sb3],by simp [hSb3_or],by simp [Sb3,Sb2,Sb1,Sa,hSk_out],
       by simp [Sb3,Sb2,Sb1,Sa,aN8 aI,aN9 aI,aNR aI rI,aNR aI rA,show aB aI≠.oRv by decide,show aB aI≠.inp by decide,hSk_I],
       fun r=>by
        by_cases hI' : r=rI
        · subst hI'; simp [unL]; omega
        · by_cases hA' : r=rA
          · subst hA'; simp [Sb3,Sb2,Sb1,Sa,hia,unL]
          · simp [Sb3,Sb2,Sb1,Sa,hI',hA',hSk_reg r]⟩
     | false =>
      obtain ⟨tb1,vb1,htb1,_,_,heb1⟩:=epCpR (by decide : Bank.inp≠.rTm)
       (encodeNat e.1) (rBk e.2.1++rBk e.2.2++eRw (g.2.drop (k+1)))
       vb Sa (by simpa [rBk,append_assoc] using hSa_inp)
      let Sb1:=update (update Sa .inp (rBk e.2.1++rBk e.2.2++eRw (g.2.drop (k+1))))
       .rTm ((rBk e.1).reverse++Sa .rTm)
      obtain ⟨tb2,vb2,htb2,_,_,heb2⟩:=epCpR (by decide : Bank.inp≠.rTm)
       (encodeNat e.2.1) (rBk e.2.2++eRw (g.2.drop (k+1)))
       vb1 Sb1 (by simp [Sb1,rBk,append_assoc])
      let Sb2:=update (update Sb1 .inp (rBk e.2.2++eRw (g.2.drop (k+1))))
       .rTm ((rBk e.2.1).reverse++Sb1 .rTm)
      obtain ⟨tb3,vb3,htb3,_,_,heb3⟩:=epCpR (by decide : Bank.inp≠.rTm)
       (encodeNat e.2.2) (eRw (g.2.drop (k+1)))
       vb2 Sb2 (by simp [Sb2,rBk,append_assoc])
      let Sb3:=update (update Sb2 .inp (eRw (g.2.drop (k+1))))
       .rTm ((rBk e.2.2).reverse++Sb2 .rTm)
      refine ⟨ta+(1+(1+(tb1+(tb2+tb3)))),vb3,Sb3,by dsimp only [StepE]; omega,
       by simp [Sb3,Sb2,Sb1,Sa,hki],by simp [Sb3,Sb2,Sb1,Sa,hkm],
       by simp [Sb3,Sb2,Sb1,Sa],by simp [Sb3,Sb2,Sb1,Sa],?_,pS hea (pS heb (pCF1 (by simp [hf1b,hia])
        (pS heb1 (pS heb2 heb3))))⟩
      refine ⟨by simp [Sb3],by simp [Sb3,Sb2,Sb1,Sa,hsel_succ,hia,hSk_or],
       by simp [Sb3,Sb2,Sb1,Sa,hSk_out],
       by simp [Sb3,Sb2,Sb1,Sa,aN8 aI,aN9 aI,aNR aI rI,aNR aI rA,show aB aI≠.rTm by decide,show aB aI≠.inp by decide,hSk_I],
       fun r=>by
        by_cases hI' : r=rI
        · subst hI'; simp [unL]; omega
        · by_cases hA' : r=rA
          · subst hA'; simp [Sb3,Sb2,Sb1,Sa,hia,unL]
          · simp [Sb3,Sb2,Sb1,Sa,hI',hA',hSk_reg r]⟩)
   obtain ⟨t9,v9,ht9,_,_,he9⟩:=exec_pRevTransfer (by decide : Bank.oRv≠.out) v8 S8
   let S9:=update (update S8 .oRv []) .out ((S8 .oRv).reverse++S8 .out)
   let S10:=update S9 .out (some true :: S9 .out)
   have he10 : PE (pu .out (fun _=>some true)) 1 (v9,S9) (v9,S10) :=
    Prog.Exec.push .out (fun _=>some true) v9 S9
   have hsel_all : selPref m=filterSel g.2 inI:=by
    dsimp only [selPref,filterSel]; rw [htake_all]
   have hS8_or : S8 .oRv=(eRw (filterSel g.2 inI)).reverse:=by rw [hInv8.2.1,hsel_all]
   have hS10_out : S10 .out=encodeOutput outVal:=by
    dsimp only [outVal]; rw [if_pos hhit,encodeOutput_some_eq]
    simp only [S10,S9,uSf,hS8_or,List.reverse_reverse,hInv8.2.2.1,List.append_nil]
   have hfs_len : (eRw (filterSel g.2 inI)).length≤ L:=by
    have hsub_len : ∀ L1 : List (Fin m),(eRw (L1.filterMap fun i=>if inI i then some (g.2.get i) else none)).length ≤
     (L1.map fun i=>(rBk (g.2.get i).1).length+(rBk (g.2.get i).2.1).length +(rBk (g.2.get i).2.2).length).sum:=by
     intro L1; induction L1 with
     | nil=>simp [eRw,encodeNaturals]
     | cons x xs ih =>
      simp only [List.filterMap_cons,List.map_cons,List.sum_cons]
      cases hx : inI x
      · simp only [Bool.false_eq_true,↓reduceIte]; omega
      · simp only [↓reduceIte,eRwC,length_append]; omega
    have hsum_all : ((List.finRange m).map fun i=>(rBk (g.2.get i).1).length +(rBk (g.2.get i).2.1).length+(rBk (g.2.get i).2.2).length).sum=(eRw g.2).length:=by
     have hgen : ∀ (es : List ColoredEdge),((List.finRange es.length).map fun i=>(rBk (es.get i).1).length +(rBk (es.get i).2.1).length+(rBk (es.get i).2.2).length).sum=(eRw es).length:=by
      intro es; induction es with
      | nil=>simp [eRw,encodeNaturals]
      | cons e rest ih =>
       simp only [List.length_cons,List.finRange_succ,List.map_cons,List.sum_cons,List.map_map,eRwC,Function.comp_def,List.get_eq_getElem,List.getElem_cons_zero,List.getElem_cons_succ,Fin.val_zero,Fin.val_succ,length_append] at ih ⊢
       omega
     exact hgen g.2
    have h1:=(hsub_len (List.finRange m)).trans (le_of_eq hsum_all)
    have h2 : (eRw g.2).length≤ L:=by dsimp only [L]; rw [encodeInput_eq,length_append]; omega
    exact h1.trans h2
   have hgn_len : (encodeNat g.1).length≤ L:=by
    dsimp only [L]; rw [encodeInput_eq,length_append,rBL]; omega
   have hS7_8 : S7 (.arr 8)=[]:=by simp [S7,S6,hS4_8]
   have hS7_9 : S7 (.arr 9)=[]:=by simp [S7,S6,hS4_9]
   have hS7_I : (S7 (.reg rI)).length≤ m+1:=by simp [S7,S6]; exact hS4_reg rI
   rw [hS4_raw,hS4_inp,hS4_rt] at ht6
   rw [hS7_8,hS7_9] at ht8
   rw [hS8_or,length_reverse] at ht9
   simp only [length_nil] at ht6 ht8
   have htot : t1+(t2+(t3+(1+(t5+(1+(t6+(t7+(t8+(t9+1)))))))))≤ 250*(L+2) ^ 2:=by
    dsimp only [StepE] at ht8
    have hmul : m*(70*L+130+30*m+25)≤ L*(100*L+155):=Nat.mul_le_mul hm_le (by omega)
    have hpoly : 100*(L+2) ^ 2+1+(9*L+10)+(4*L+7) +(L*(100*L+155)+15*L+3*(L+1)+30)+(4*L+2)+1≤ 250*(L+2) ^ 2:=by
     have h1 : 100*(L+2) ^ 2+1+(9*L+10)+(4*L+7) +(L*(100*L+155)+15*L+3*(L+1)+30)+(4*L+2)+1 =
      200*L ^ 2+590*L+454:=by ring
     have h2 : 250*(L+2) ^ 2=250*L ^ 2+1000*L+1000:=by ring
     rw [h1,h2]; have : 0≤ L ^ 2:=Nat.zero_le _; omega
    omega
   exact ⟨_,v9,S10,htot,hS10_out,pS he1 (pS he2 (pS he3 (pS he4 (pS he5
    (pCT1 hf1t
     (pS he6 (pS he7 (pS he8 (pS he9 he10)))))))))⟩
 · have hf1f : v5.f1=false:=by simp [hf15,hhit]
   let S6:=update S4 .out (some false :: S4 .out)
   have he6 : PE (pu .out (fun _=>some false)) 1 (v5,S4) (v5,S6) :=
    Prog.Exec.push .out (fun _=>some false) v5 S4
   have hS6_out : S6 .out=encodeOutput outVal:=by
    dsimp only [outVal]; rw [if_neg hhit]; simp [S6,S4,S3,hS2_out,encodeOutput]
   exact ⟨t1+(t2+(t3+(1+(t5+(1+1))))),v5,S6,by omega,hS6_out,pS he1 (pS he2 (pS he3 (pS he4 (pS he5
    (pCF1 hf1f he6)))))⟩
lemma Prog.Exec.stack_length_le {p : MProg} {t : ℕ} {c₁ c₂ : MConf}
 (h : PE p t c₁ c₂) (k : Bank) :
 (c₂.2 k).length≤ (c₁.2 k).length+t:=by
 induction h with
 | skip _=>omega
 | load _ _ _=>dsimp only; omega
 | peek _ _ _ _=>dsimp only; omega
 | push j f v S =>
  dsimp only
  by_cases hkj : k=j
  · subst hkj; simp
  · simp [hkj]
 | pop j f v S =>
  dsimp only
  by_cases hkj : k=j
  · subst hkj; simp; cases S k <;> simp
  · simp [hkj]
 | seq _ _ ih1 ih2=>omega
 | cond_true _ _ ih=>omega
 | cond_false _ _ ih=>omega
 | while_false _=>omega
 | while_true _ _ _ ih1 ih2=>omega
def pSolveValid : MProg :=
 pNormalizeColors ^ pMatroidIntersect ^ pEmitOutput
lemma exec_pSolveValid (g : GraphInput) (hn2 : 2≤ g.1) (hnm : g.1≤ g.2.length+1)
 (hUV : ∀ i : Fin g.2.length,edgeU g.2 i < g.1∧edgeV g.2 i < g.1)
 (v : RS) (S : Bank→ List Sym)
 (hRaw : S .raw=encodeInput g)
 (hSN : S (.reg rN)=un0 g.1) (hSM : S (.reg rM)=un0 g.2.length)
 (hSU : S (aB aU)=aE (List.ofFn (edgeU g.2)))
 (hSV : S (aB aV)=aE (List.ofFn (edgeV g.2)))
 (hReg : aRB S (g.2.length+1))
 (hEmp : ∀ k,k≠.raw→ k≠aB aU→ k≠aB aV→ (∀ r : Fin 14,k≠.reg r)→ S k=[]) :
 let inI:=mIn g.1 (edgeU g.2) (edgeV g.2) (edgeC g.2)
 let outVal:=if selCount inI=g.1 - 1 then some (filterSel g.2 inI) else none
 ∃ (t : ℕ) (v' : RS) (S' : Bank→ List Sym),t≤ 1600*((encodeInput g).length+2) ^ 7 ∧S' .out=encodeOutput outVal ∧PE pSolveValid t (v,S) (v',S'):=by
 intro inI outVal
 set n:=g.1
 let m:=g.2.length
 set L:=(encodeInput g).length
 have hm_le : m≤ L:=by have:=encodeInput_length_ge g; omega
 have hm3 : 3*m≤ L:=by have:=encodeInput_length_ge g; omega
 have hpow3_16 : 16*(L+2) ^ 3≤ (L+2) ^ 7:=by
  have h1 : 16*(L+2) ^ 3≤ (L+2) ^ 4*(L+2) ^ 3 :=
   nMR _ (by have : 2 ^ 4≤ (L+2) ^ 4:=Nat.pow_le_pow_left (by omega) 4; omega)
  have h2 : (L+2) ^ 4*(L+2) ^ 3=(L+2) ^ 7:=by ring
  omega
 have hpow2_32 : 32*(L+2) ^ 2≤ (L+2) ^ 7:=by
  have h1 : 32*(L+2) ^ 2≤ (L+2) ^ 5*(L+2) ^ 2 :=
   nMR _ (by have : 2 ^ 5≤ (L+2) ^ 5:=Nat.pow_le_pow_left (by omega) 5; omega)
  have h2 : (L+2) ^ 5*(L+2) ^ 2=(L+2) ^ 7:=by ring
  omega
 have hS_aC : S (aB aC)=[]:=hEmp _ d0 d0 d0 (fun r=>aNR aC r)
 have hS_inp : S .inp=[]:=hEmp _ d0 d0 d0 (fun _ h=>by cases h)
 have hS_or : S .oRv=[]:=hEmp _ d0 d0 d0 (fun _ h=>by cases h)
 have hS_rt : S .rTm=[]:=hEmp _ d0 d0 d0 (fun _ h=>by cases h)
 have hS_bA : S .bA=[]:=hEmp _ d0 d0 d0 (fun _ h=>by cases h)
 have hS_bB : S .bB=[]:=hEmp _ d0 d0 d0 (fun _ h=>by cases h)
 have hS_bT : S .bTm=[]:=hEmp _ d0 d0 d0 (fun _ h=>by cases h)
 have hS_8 : S (.arr 8)=[]:=hEmp _ d0 (aN8 aU).symm (aN8 aV).symm (fun r=>arr_ne_reg 8 r)
 have hS_9 : S (.arr 9)=[]:=hEmp _ d0 (aN9 aU).symm (aN9 aV).symm (fun r=>arr_ne_reg 9 r)
 obtain ⟨t9,v9,S9,ht9,hS9_C,hS9_inp,hS9_or,hS9_rt,_,_,_,hS9_8,hS9_9,hS9_reg,hS9_fr,he9⟩ :=
  exec_pNormalizeColors g v S hRaw hSM hS_aC hS_inp hS_or hS_rt hS_bA hS_bB hS_bT hS_8 hS_9 hReg
 have hS9_N : S9 (.reg rN)=un0 n:=by
  rw [hS9_fr _ d0 d0 d0 d0 d0 d0
   d0 d0 d0 d0 d0 d0,hSN]
 have hS9_M : S9 (.reg rM)=un0 m:=by
  rw [hS9_fr _ d0 d0 d0 d0 d0 d0
   d0 d0 d0 d0 d0 d0,hSM]
 have hS9_U : S9 (aB aU)=aE (List.ofFn (edgeU g.2)):=by
  rw [hS9_fr _ d0 d0 d0 d0 d0 d0
   d0 (aN8 aU) (aN9 aU) (aNR aU rI)
   (aNR aU rJ) (aNR aU rB),hSU]
 have hS9_V : S9 (aB aV)=aE (List.ofFn (edgeV g.2)):=by
  rw [hS9_fr _ d0 d0 d0 d0 d0 d0
   d0 (aN8 aV) (aN9 aV) (aNR aV rI)
   (aNR aV rJ) (aNR aV rB),hSV]
 have hS9_zero_arr : ∀ a : Fin 8,a≠aU→ a≠aV→ a≠aC→ S9 (aB a)=[]:=by
  intro a hU' hV' hC'
  rw [hS9_fr (aB a) (fun h=>hC' ((aBI _ _).mp h)) (fun h=>by cases h) (fun h=>by cases h) (fun h=>by cases h)
   (fun h=>by cases h) (fun h=>by cases h) (fun h=>by cases h) (aN8 a) (aN9 a)
   (aNR a rI) (aNR a rJ) (aNR a rB)]
  exact hEmp (aB a) (fun h=>by cases h) (fun h=>hU' ((aBI _ _).mp h)) (fun h=>hV' ((aBI _ _).mp h)) (fun r=>aNR a r)
 obtain ⟨t10,v10,S10,ht10,hS10_I,hS10_8,hS10_9,hS10_reg,hS10_st,he10⟩ :=
  exec_pMatroidIntersect hUV (normC_lt g.2) hnm v9 S9 hS9_N hS9_M hS9_U hS9_V hS9_C
   (by rw [hS9_zero_arr aI d0 d0 d0]; simp)
   (by rw [hS9_zero_arr aCp d0 d0 d0]; simp)
   (by rw [hS9_zero_arr aCN d0 d0 d0]; simp)
   (by rw [hS9_zero_arr aDs d0 d0 d0]; simp)
   (by rw [hS9_zero_arr aPr d0 d0 d0]; simp)
   hS9_8 hS9_9 hS9_reg
 have hmi_eq : mIn n (edgeU g.2) (edgeV g.2) (normC g.2)=inI :=
  matroidIntersect_congr_colors (normC_eq_iff g.2)
 rw [hmi_eq] at hS10_I
 have hS10_raw : S10 .raw=encodeInput g:=by
  rw [hS10_st .raw ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
   fun _ _ _ h=>by cases h⟩,hS9_fr .raw d0 d0 d0 d0 d0 d0
   d0 d0 d0 d0 d0 d0,hRaw]
 have hS10_N : S10 (.reg rN)=un0 n:=by
  rw [hS10_st (.reg rN) ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
   fun r hN _ h=>hN (Bank.reg.inj h).symm⟩,hS9_N]
 have hS10_M : S10 (.reg rM)=un0 m:=by
  rw [hS10_st (.reg rM) ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
   fun r _ hM h=>hM (Bank.reg.inj h).symm⟩,hS9_M]
 have hS10_out : S10 .out=[]:=by
  rw [hS10_st .out ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
   fun _ _ _ h=>by cases h⟩,hS9_fr .out d0 d0 d0 d0 d0 d0
   d0 d0 d0 d0 d0 d0,hEmp .out d0 d0 d0 (fun _ h=>by cases h)]
 have hS10_inp : S10 .inp=[]:=by
  rw [hS10_st .inp ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
   fun _ _ _ h=>by cases h⟩,hS9_inp]
 have hS10_or : S10 .oRv=[]:=by
  rw [hS10_st .oRv ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
   fun _ _ _ h=>by cases h⟩,hS9_or]
 have hS10_rt : S10 .rTm=[]:=by
  rw [hS10_st .rTm ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
   fun _ _ _ h=>by cases h⟩,hS9_rt]
 obtain ⟨t11,v11,S11,ht11,hS11_out,he11⟩ :=
  exec_pEmitOutput g hn2 hnm inI v10 S10 hS10_raw hS10_N hS10_M hS10_I hS10_out hS10_inp hS10_or hS10_rt hS10_8 hS10_9 hS10_reg
 have hL : (encodeInput g).length=L:=rfl
 rw [hL] at ht9 ht11
 have hm7 : (g.2.length+2) ^ 7≤ (L+2) ^ 7:=Nat.pow_le_pow_left (by omega) 7
 exact ⟨t9+(t10+t11),v11,S11,by omega,hS11_out,pS he9 (pS he10 he11)⟩
def pSolveCore : MProg :=
 pCountEdges ^ pDecodeN ^ cd (fun st=>st.f1) (
  pIsNonZero rN ^ cd (fun st=>st.f1) (
   pSetZero rA ^ pInc rA ^ pCmpReg rN rA ^ cd (fun st=>st.f1)
    (pu .out (fun _=>some true))
    (pParseEdges ^ pIsNonZero rG ^ cd (fun st=>st.f1)
     pSolveValid
     (pu .out (fun _=>some false)))
  ) (pu .out (fun _=>some false))
 ) (pu .out (fun _=>some false))
def pSolve : MProg :=
 pSolveCore ^ pClearAllExceptOut
lemma exec_pSolveCore (g : GraphInput) :
 let S0 : Bank→ List Sym:=fun k=>if k=.inp then encodeInput g else []
 ∃ (t : ℕ) (v' : RS) (S' : Bank→ List Sym),t≤ 2000*((encodeInput g).length+2) ^ 7 ∧S' .out=encodeOutput (solveCore g) ∧PE pSolveCore t (initRegState,S0) (v',S'):=by
 intro S0
 set n:=g.1
 let m:=g.2.length
 set L:=(encodeInput g).length
 have hm_le : m≤ L:=by have:=encodeInput_length_ge g; omega
 have hm3 : 3*m≤ L:=by have:=encodeInput_length_ge g; omega
 have hpow2 : (L+2) ^ 2≤ (L+2) ^ 7:=Nat.pow_le_pow_right (by omega) d0
 have hpow3 : (L+2) ^ 3≤ (L+2) ^ 7:=Nat.pow_le_pow_right (by omega) d0
 have hpow12 : L+2≤ (L+2) ^ 2:=Nat.le_self_pow d0 (L+2)
 have hpow1 : L+2≤ (L+2) ^ 7:=le_trans hpow12 hpow2
 have hge1 : 1≤ (L+2) ^ 7:=le_trans (by omega) hpow1
 have hpow3_16 : 16*(L+2) ^ 3≤ (L+2) ^ 7:=by
  have h1 : 16*(L+2) ^ 3≤ (L+2) ^ 4*(L+2) ^ 3 :=
   nMR _ (by have : 2 ^ 4≤ (L+2) ^ 4:=Nat.pow_le_pow_left (by omega) 4; omega)
  have h2 : (L+2) ^ 4*(L+2) ^ 3=(L+2) ^ 7:=by ring
  omega
 have hpow2_32 : 32*(L+2) ^ 2≤ (L+2) ^ 7:=by
  have h1 : 32*(L+2) ^ 2≤ (L+2) ^ 5*(L+2) ^ 2 :=
   nMR _ (by have : 2 ^ 5≤ (L+2) ^ 5:=Nat.pow_le_pow_left (by omega) 5; omega)
  have h2 : (L+2) ^ 5*(L+2) ^ 2=(L+2) ^ 7:=by ring
  omega
 have hL : (encodeInput g).length=L:=rfl
 obtain ⟨t1,v1,S1,ht1,hS1_raw,hS1_M,hS1_emp,he1⟩:=exec_pCountEdges g
 obtain ⟨t2,v2,S2,nRes,ht2,hf12,_,hnRes_eq,hS2_raw,hS2_inp,hS2_M,hS2_A,hS2_N,hS2_emp,he2⟩ :=
  exec_pDecodeN g v1 S1 hS1_raw hS1_M hS1_emp
 rw [hL] at ht1 ht2
 have hS2_out : S2 .out=[]:=hS2_emp .out d0 d0 d0 d0 d0
 by_cases hnm : n≤ m+1
 · have hnm' : g.1≤ g.2.length+1:=hnm
   have hf12t : v2.f1=true:=by simp [hf12,hnm']
   have hS2_N' : S2 (.reg rN)=un0 n:=by rw [hS2_N,hnRes_eq hnm]
   obtain ⟨v3,hf13,he3⟩:=epNZ rN n v2 S2 hS2_N'
   by_cases hn0 : n=0
   · have hf13f : v3.f1=false:=by simp [hf13,hn0]
     let Sf:=update S2 .out (some false :: S2 .out)
     have hef : PE (pu .out (fun _=>some false)) 1 (v3,S2) (v3,Sf) :=
      Prog.Exec.push .out (fun _=>some false) v3 S2
     have hsol : solveCore g=none:=by
      have hn0' : g.1=0:=hn0
      unfold solveCore; simp [hn0']
     exact ⟨t1+(t2+(1+(1+(1+1)))),v3,Sf,by omega,
      by simp [Sf,hS2_out,hsol,encodeOutput],pS he1 (pS he2 (pCT1 hf12t
       (pS he3 (pCF1 hf13f hef))))⟩
   · have hf13t : v3.f1=true:=by simp [hf13,hn0]
     obtain ⟨t4,v4,ht4,_,_,he4⟩:=epSZ rA v3 S2
     let S4:=update S2 (.reg rA) (un0 0)
     let S5:=update S4 (.reg rA) (un0 1)
     have he5 : PE (pInc rA) 1 (v4,S4) (v4,S5):=epIn rA 0 v4 S4 (by simp [S4])
     have hS5_N : S5 (.reg rN)=un0 n:=by simp [S5,S4,hS2_N']
     have hS5_A : S5 (.reg rA)=un0 1:=by simp [S5]
     have hS5_8 : S5 (.arr 8)=[]:=by simp [S5,S4,hS2_emp (.arr 8) d0 d0 d0 d0 d0]
     have hS5_9 : S5 (.arr 9)=[]:=by simp [S5,S4,hS2_emp (.arr 9) d0 d0 d0 d0 d0]
     obtain ⟨t6,v6,ht6,hf16,_,he6⟩:=epCm (by decide : rN≠rA) n 1 v4 S5 hS5_N hS5_A
     have hS5_89 : update (update S5 (.arr 8) []) (.arr 9) []=S5:=by
      funext j; by_cases h9 : j=.arr 9
      · subst h9; simp [hS5_9]
      · by_cases h8 : j=.arr 8
        · subst h8; simp [hS5_8,h9]
        · simp [h9,h8]
     rw [hS5_89] at he6
     rw [hS2_A,unL] at ht4
     rw [hS5_8,hS5_9] at ht6
     simp only [length_nil] at ht6
     by_cases hn1 : n=1
     · have hf16t : v6.f1=true:=by simp [hf16,hn1]
       let Sf:=update S5 .out (some true :: S5 .out)
       have hef : PE (pu .out (fun _=>some true)) 1 (v6,S5) (v6,Sf) :=
        Prog.Exec.push .out (fun _=>some true) v6 S5
       have hsol : solveCore g=some []:=by
        have hn1' : g.1=1:=hn1
        unfold solveCore; simp [hn1']
       exact ⟨t1+(t2+(1+(1+(1+(t4+(1+(t6+(1+1)))))))),v6,Sf,by omega,
        by simp [Sf,S5,S4,hS2_out,hsol,encodeOutput,encodeNaturals],pS he1 (pS he2 (pCT1 hf12t
         (pS he3 (pCT1 hf13t
          (pS he4 (pS he5 (pS he6
           (pCT1 hf16t hef))))))))⟩
     · have hf16f : v6.f1=false:=by simp [hf16,hn1]
       have hn2 : 2≤ n:=by omega
       have hS5_emp : ∀ k,k≠.raw→ k≠.inp→ k≠.reg rN→ k≠.reg rM→ k≠.reg rA→ k≠.reg rB→ S5 k=[]:=by
        intro k hraw hinp hN hM hA _
        simp [S5,S4,hA,hS2_emp k hraw hinp hM hA hN]
       have hS5_reg : aRB S5 (g.2.length+1):=by
        intro r
        by_cases hA : r=rA
        · subst hA; simp [S5,unL]
        · by_cases hN : r=rN
          · subst hN; simp [hS5_N,unL]; exact hnm
          · by_cases hM : r=rM
            · subst hM; simp [S5,S4,hS2_M,unL]
            · simp only [S5,S4,uNe (fun h=>hA (Bank.reg.inj h))]
              rw [hS2_emp (.reg r) (fun h=>by cases h) (fun h=>by cases h) (fun h=>hM (Bank.reg.inj h))
               (fun h=>hA (Bank.reg.inj h)) (fun h=>hN (Bank.reg.inj h))]
              simp
       obtain ⟨t7,v7,S7,ht7,hS7_G,hS7_U,hS7_V,_,_,hS7_raw,hS7_N,hS7_M,hS7_reg,hS7_emp,he7⟩ :=
        exec_pParseEdges g hn2 hnm v6 S5 (by simp [S5,S4,hS2_raw]) (by simp [S5,S4,hS2_inp])
         hS5_N (by simp [S5,S4,hS2_M]) hS5_emp hS5_reg
       rw [hL] at ht7
       let allOk:=(List.finRange m).all fun i=>decide (edgeU g.2 i < n∧edgeV g.2 i < n)
       obtain ⟨v8,hf18,he8⟩:=epNZ rG (if allOk then 1 else 0) v7 S7 hS7_G
       cases hok : allOk with
       | false =>
        have hf18f : v8.f1=false:=by simp [hf18,hok]
        let Sf:=update S7 .out (some false :: S7 .out)
        have hef : PE (pu .out (fun _=>some false)) 1 (v8,S7) (v8,Sf) :=
         Prog.Exec.push .out (fun _=>some false) v8 S7
        have hS7_out : S7 .out=[]:=hS7_emp .out d0 d0 d0 (fun _ h=>by cases h)
        have hnotshort : ¬ (g.2.length+1 < g.1):=by omega
        have hn0' : g.1≠0:=hn0
        have hn1' : g.1≠1:=hn1
        have hsol : solveCore g=none:=by
         unfold solveCore
         have hok' : (List.finRange g.2.length).all (fun i=>decide (edgeU g.2 i < g.1∧edgeV g.2 i < g.1))=false:=hok
         simp only [hn0',hn1',hnotshort,hok',Bool.false_eq_true,↓reduceIte]
        exact ⟨t1+(t2+(1+(1+(1+(t4+(1+(t6+(1+(t7+(1+(1+1))))))))))),v8,Sf,by omega,
         by simp [Sf,hS7_out,hsol,encodeOutput],pS he1 (pS he2 (pCT1 hf12t
          (pS he3 (pCT1 hf13t
           (pS he4 (pS he5 (pS he6
            (pCF1 hf16f
             (pS he7 (pS he8
              (pCF1 hf18f hef)))))))))))⟩
       | true =>
        have hf18t : v8.f1=true:=by simp [hf18,hok]
        have hUV : ∀ i : Fin g.2.length,edgeU g.2 i < n∧edgeV g.2 i < n:=by
         intro i
         have h1:=List.all_eq_true.mp hok i (List.mem_finRange i)
         exact decide_eq_true_eq.mp h1
        obtain ⟨tv,vv,Sv,htv,hSv_out,hev⟩ :=
         exec_pSolveValid g hn2 hnm hUV v8 S7 hS7_raw hS7_N hS7_M (hS7_U hok) (hS7_V hok) hS7_reg hS7_emp
        rw [hL] at htv
        have hnotshort : ¬ (g.2.length+1 < g.1):=by omega
        have hn0' : g.1≠0:=hn0
        have hn1' : g.1≠1:=hn1
        have hsol : solveCore g =
         if selCount (mIn g.1 (edgeU g.2) (edgeV g.2) (edgeC g.2))=g.1 - 1 then
          some (filterSel g.2 (mIn g.1 (edgeU g.2) (edgeV g.2) (edgeC g.2)))
         else none:=by
         unfold solveCore
         have hok' : (List.finRange g.2.length).all (fun i=>decide (edgeU g.2 i < g.1∧edgeV g.2 i < g.1))=true:=hok
         simp only [hn0',hn1',hnotshort,hok',↓reduceIte]
        exact ⟨t1+(t2+(1+(1+(1+(t4+(1+(t6+(1+(t7+(1+(1+tv))))))))))),vv,Sv,by omega,
         by rw [hSv_out,← hsol],pS he1 (pS he2 (pCT1 hf12t
          (pS he3 (pCT1 hf13t
           (pS he4 (pS he5 (pS he6
            (pCF1 hf16f
             (pS he7 (pS he8
              (pCT1 hf18t hev)))))))))))⟩
 · have hnm' : ¬ (g.1≤ g.2.length+1):=hnm
   have hf12f : v2.f1=false:=by simp [hf12,hnm']
   let Sf:=update S2 .out (some false :: S2 .out)
   have hef : PE (pu .out (fun _=>some false)) 1 (v2,S2) (v2,Sf) :=
    Prog.Exec.push .out (fun _=>some false) v2 S2
   have hshort : g.2.length+1 < g.1:=by omega
   have hn0' : g.1≠0:=by omega
   have hn1' : g.1≠1:=by omega
   have hsol : solveCore g=none:=by unfold solveCore; simp [hn0',hn1',hshort]
   exact ⟨t1+(t2+(1+1)),v2,Sf,by omega,
    by simp [Sf,hS2_out,hsol,encodeOutput],pS he1 (pS he2 (pCF1 hf12f hef))⟩
lemma exec_pSolve (g : GraphInput) :
 ∃ t : ℕ,t+1≤ 200000*((encodeInput g).length+2) ^ 7 ∧PE pSolve t
  (initRegState,fun k=>if k=.inp then encodeInput g else [])
  (initRegState,fun k=>if k=.out then encodeOutput (solveCore g) else []):=by
 set L:=(encodeInput g).length
 have hL : (encodeInput g).length=L:=rfl
 obtain ⟨t1,v1,S1,ht1,hS1_out,he1⟩:=exec_pSolveCore g
 rw [hL] at ht1
 have hpow1 : L+2≤ (L+2) ^ 7:=Nat.le_self_pow d0 (L+2)
 have hge1 : 1≤ (L+2) ^ 7:=le_trans (by omega) hpow1
 have hstk : ∀ k : Bank,k≠.out→ (S1 k).length≤ L+2000*(L+2) ^ 7:=by
  intro k _
  have h1:=Prog.Exec.stack_length_le he1 k
  dsimp only at h1
  by_cases hi : k=.inp
  · subst hi; simp [hL] at h1; omega
  · simp [hi] at h1; omega
 obtain ⟨t2,ht2,he2⟩:=exec_pClearAllExceptOut v1 S1 (L+2000*(L+2) ^ 7) hstk
 have hfinal : (fun j=>if j=Bank.out then S1 .out else []) =
  (fun j=>if j=Bank.out then encodeOutput (solveCore g) else []):=by
  funext j; split_ifs <;> simp [hS1_out]
 rw [hfinal] at he2
 exact ⟨t1+t2,by omega,pS he1 he2⟩
noncomputable def solveCore_polytime :
 Turing.TM2ComputableInPolyTime encodeInput encodeOutput solveCore where
 tm:=Prog.toFinTM2 Bank.inp Bank.out initRegState pSolve
 inputAlphabet:=Equiv.refl Sym
 outputAlphabet:=Equiv.refl Sym
 time:=Polynomial.C 200000*(Polynomial.X+Polynomial.C 2) ^ 7
 outputsFun g:=by
  have heval : Polynomial.eval (encodeInput g).length
   (Polynomial.C 200000*(Polynomial.X+Polynomial.C 2) ^ 7) =
   200000*((encodeInput g).length+2) ^ 7:=by
   simp [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X]
  have hspec:=Prog.outputsInTime_of_exec Bank.inp Bank.out initRegState pSolve
   (encodeInput g) (encodeOutput (solveCore g))
   (Classical.choose (exec_pSolve g)) _
   (Classical.choose_spec (exec_pSolve g)).1
   (Classical.choose_spec (exec_pSolve g)).2
  rw [heval]
  exact (congrArg₂ (fun x y=>Turing.TM2OutputsInTime (Prog.toFinTM2 Bank.inp Bank.out initRegState pSolve)
   x (some y) (200000*((encodeInput g).length+2) ^ 7)) (List.map_id _) (List.map_id _)).mpr hspec
theorem main_proof :
 ∃ solve : GraphInput→ Option (List ColoredEdge),Nonempty (Turing.TM2ComputableInPolyTime encodeInput encodeOutput solve) ∧∀ g,ValidInput g → (∀ es,solve g=some es→ RainbowSpanningTree g es) ∧(solve g=none↔¬ ∃ es,RainbowSpanningTree g es) :=
 ⟨solveCore,⟨solveCore_polytime⟩,solveCore_correct⟩
end MO130469
theorem OMA.solution : type_of% @OMA.S_mo_130469.main := MO130469.main_proof
