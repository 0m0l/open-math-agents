import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H2_R2

/-! A chain of bridgeless two-terminal graphs and its path lengths.

Uses the admissible-path proof in proofs/Arxiv.2605.02731.dean_conjecture.R1.H1.lean
and induced-graph lemmas in reductions/Erdos64.erdos_64.R1.H1.R1.H2.R1.lean,
both from open-math-agents under Apache-2.0. -/

namespace Chain64
open SimpleGraph
open scoped BigOperators Classical
theorem crossWalk {V : Type} {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (S : Set V) (ha : a ∈ S) (hb : b ∉ S) : ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v w uv p ih =>
    by_cases hv : v ∈ S
    · exact ih hv hb
    · exact ⟨u,ha,v,hv,uv⟩

theorem crossing {V : Type} (G : SimpleGraph V) (conn : G.Connected)
    (safe : ∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a,b))
    (T : Set V) (hi : T.Nonempty) (ho : Tᶜ.Nonempty) (a b : V) :
    ∃ u ∈ T, ∃ v ∉ T, G.Adj u v ∧ s(u,v) ≠ s(a,b) := by
  classical
  obtain ⟨i,hi⟩ := hi
  obtain ⟨o,ho⟩ := ho
  by_cases adj : G.Adj a b
  · obtain ⟨p⟩ := (conn.connected_delete_edge_of_not_isBridge (safe adj)).preconnected i o
    obtain ⟨u,hu,v,hv,e⟩ := crossWalk p T hi ho
    obtain ⟨uv,diff⟩ := deleteEdges_adj.mp e
    exact ⟨u,hu,v,hv,uv,diff⟩
  · obtain ⟨p⟩ := conn.preconnected i o
    obtain ⟨u,hu,v,hv,e⟩ := crossWalk p T hi ho
    exact ⟨u,hu,v,hv,e,fun h => adj (show s(a,b) ∈ G.edgeSet from h ▸ e)⟩

theorem networkCuts {V : Type} (G : SimpleGraph V) (conn : G.Connected)
    (safe : ∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a,b))
    (W : Set V) (x y : W) (dx dy : V)
    (ports : ∀ u : W, ∀ v ∉ W, G.Adj u v → (u = x ∧ v = dx) ∨ (u = y ∧ v = dy))
    (S : Set W) (hi : S.Nonempty) (ho : Sᶜ.Nonempty) (a b : W) :
    ∃ u ∈ S, ∃ v ∉ S, (G.induce W).Adj u v ∧ ((x ∈ S ↔ y ∈ S) → s(u,v) ≠ s(a,b)) := by
  classical
  let T : Set V := {v | if h : v ∈ W then (⟨v,h⟩ : W) ∈ S else x ∈ S}
  have inside (u : W) : u.val ∈ T ↔ u ∈ S := by simp [T,u.property]
  have outside (v : V) (hv : v ∉ W) : v ∈ T ↔ x ∈ S := by simp [T,hv]
  obtain ⟨i,hi⟩ := hi
  obtain ⟨o,ho⟩ := ho
  let side := x ∈ S ↔ y ∈ S
  let l : V := if side then a else y
  let r : V := if side then b else dy
  obtain ⟨u,hu,v,hv,uv,diff⟩ := crossing G conn safe T ⟨i,(inside i).2 hi⟩
    ⟨o,fun h => ho ((inside o).1 h)⟩ l r
  have stay (w : W) (t : V) (ht : t ∉ W) (wt : G.Adj w t)
      (across : ¬ (w.val ∈ T ↔ t ∈ T)) (ne : s(w.val,t) ≠ s(l,r)) : False := by
    rw [inside, outside t ht] at across
    rcases ports w t ht wt with ⟨rfl,_⟩ | ⟨rfl,rfl⟩
    · exact across Iff.rfl
    · have ns : ¬ side := fun h => across (Iff.symm h)
      exact ne (by simp [l,r,ns])
  have uw : u ∈ W := by
    by_contra un
    by_cases vw : v ∈ W
    · exact stay ⟨v,vw⟩ u un uv.symm (fun h => hv (h.mpr hu)) (by rwa [Sym2.eq_swap])
    · exact hv ((outside v vw).2 ((outside u un).1 hu))
  have vw : v ∈ W := by
    by_contra vn
    exact stay ⟨u,uw⟩ v vn uv (fun h => hv (h.mp hu)) diff
  refine ⟨⟨u,uw⟩,(inside _).1 hu,⟨v,vw⟩,fun h => hv ((inside _).2 h),uv,?_⟩
  intro hs eq
  have e := congrArg (Sym2.map (Subtype.val : W → V)) eq
  exact diff (by simpa [l,r,show side from hs] using e)

theorem oneLost {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Set V) [DecidablePred (· ∈ W)] (v : W) (d : V) (hd : d ∉ W)
    (vd : G.Adj v d) (only : ∀ t, G.Adj v t → t ∉ W → t = d) :
    (G.induce W).degree v + 1 = G.degree v.val := by
  classical
  let e := Function.Embedding.subtype W
  have eq : G.neighborFinset v.val = insert d (((G.induce W).neighborFinset v).map e) := by
    ext t
    simp only [mem_neighborFinset,Finset.mem_insert,Finset.mem_map]
    constructor
    · intro h
      by_cases ht : t ∈ W
      · exact Or.inr ⟨⟨t,ht⟩,h,rfl⟩
      · exact Or.inl (only t h ht)
    · rintro (rfl | ⟨w,hw,rfl⟩)
      · exact vd
      · exact hw
  have fresh : d ∉ ((G.induce W).neighborFinset v).map e := by
    rintro h
    obtain ⟨w,_,hw⟩ := Finset.mem_map.mp h
    exact hd (hw ▸ w.property)
  rw [← G.card_neighborFinset_eq_degree v.val,eq,Finset.card_insert_of_notMem fresh,Finset.card_map,
    card_neighborFinset_eq_degree]

theorem exits {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {v r b : V} (vr : G.Adj v r) (vb : G.Adj v b) (rb : r ≠ b) (h : G.degree v = 3) :
    ∃ x, x ≠ r ∧ x ≠ b ∧ G.Adj v x ∧ ∀ t, G.Adj v t → t = r ∨ t = b ∨ t = x := by
  classical
  let N := G.neighborFinset v
  have nr : r ∈ N := by simpa [N] using vr
  have nb : b ∈ N.erase r := Finset.mem_erase.mpr ⟨rb.symm,by simpa [N] using vb⟩
  have card : ((N.erase r).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem nb,Finset.card_erase_of_mem nr]
    simp [N,h]
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp card
  have spec (t : V) : (t ≠ b ∧ t ≠ r ∧ G.Adj v t) ↔ t = x := by
    simpa [N] using (show t ∈ (N.erase r).erase b ↔ t ∈ ({x} : Finset V) by rw [hx])
  obtain ⟨xb,xr,vx⟩ := (spec x).2 rfl
  exact ⟨x,xr,xb,vx,fun t ht => by
    by_cases tr : t = r
    · exact Or.inl tr
    by_cases tb : t = b
    · exact Or.inr (Or.inl tb)
    exact Or.inr (Or.inr ((spec t).1 ⟨tb,tr,ht⟩))⟩

theorem closePath {V : Type} {G : SimpleGraph V} {r a b : V} (ha : G.Adj r a)
    (hb : G.Adj r b) (p : G.Walk a b) (hp : p.IsPath) (hr : r ∉ p.support)
    (hab : a ≠ b) :
    ∃ c : G.Walk r r, c.IsCycle ∧ c.length = p.length + 2 := by
  have hlen : 0 < p.length := by
    by_contra! h
    exact hab ((Walk.length_eq_zero_iff.mp (by omega : p.length = 0)).eq)
  refine ⟨.cons ha (p.concat hb.symm), ?_, by simp [Nat.add_assoc]⟩
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  constructor
  · rw [Walk.tail_cons]
    exact (Walk.isPath_copy _ _ _).mpr (hp.concat hr hb.symm)
  · simp only [Walk.length_cons, Walk.length_concat]
    omega

theorem networkDegrees {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Set V) [DecidablePred (· ∈ W)] (x y : W) (xy : x ≠ y) (dx dy : V)
    (dxo : dx ∉ W) (dyo : dy ∉ W) (xd : G.Adj x dx) (yd : G.Adj y dy)
    (ports : ∀ u : W, ∀ v ∉ W, G.Adj u v → (u = x ∧ v = dx) ∨ (u = y ∧ v = dy))
    (cub : ∀ u : W, G.degree u.val = 3) :
    (G.induce W).degree x = 2 ∧ (G.induce W).degree y = 2 ∧
      ∀ u, u ≠ x → u ≠ y → (G.induce W).degree u = 3 := by
  classical
  constructor
  · have h := oneLost G W x dx dxo xd (fun t ht out =>
      (ports x t out ht).elim And.right (fun e => (xy e.1).elim))
    rw [cub] at h
    omega
  constructor
  · have h := oneLost G W y dy dyo yd (fun t ht out =>
      (ports y t out ht).elim (fun e => (xy e.1.symm).elim) And.right)
    rw [cub] at h
    omega
  · intro u ux uy
    rw [degree_induce_of_neighborSet_subset (show G.neighborSet u.val ⊆ W by
      intro t ht
      by_contra out
      exact (ports u t out ht).elim (fun h => ux h.1) (fun h => uy h.1))]
    exact cub u


structure Ports {V : Type} (G : SimpleGraph V) (W : Set V) (a b d e : V) : Prop where
  ain : a ∈ W
  bin : b ∈ W
  dout : d ∉ W
  eout : e ∉ W
  ad : G.Adj a d
  be : G.Adj b e
  diff : a = b → d ≠ e
  only : ∀ u ∈ W, ∀ v ∉ W, G.Adj u v → (u = a ∧ v = d) ∨ (u = b ∧ v = e)

theorem Ports.ne {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {W : Set V} {a b d e : V} (P : Ports G W a b d e)
    (cub : ∀ u ∈ W, G.degree u = 3) (conn : G.Connected)
    (safe : ∀ ⦃u v⦄, G.Adj u v → ¬ G.IsBridge s(u,v)) : a ≠ b := by
  rintro rfl
  obtain ⟨z, zd, ze, az, neighbors⟩ := exits G P.ad P.be (P.diff rfl) (cub a P.ain)
  have zw : z ∈ W := by
    by_contra out
    exact (P.only a P.ain z out az).elim (fun h => zd h.2) (fun h => ze h.2)
  let S : Set V := W \ {a}
  obtain ⟨u,hu,v,hv,uv,other⟩ := crossing G conn safe S ⟨z,zw,az.ne.symm⟩
    ⟨a,fun h => h.2 rfl⟩ z a
  have ua : u ≠ a := hu.2
  have vw : v ∈ W := by
    by_contra out
    exact (P.only u hu.1 v out uv).elim (fun h => ua h.1) (fun h => ua h.1)
  have va : v = a := by by_contra h; exact hv ⟨vw,h⟩
  subst v
  rcases neighbors u uv.symm with h | h | h
  · exact P.dout (h ▸ hu.1)
  · exact P.eout (h ▸ hu.1)
  · exact other (by rw [h])

theorem connectedOfCross {V : Type} {G : SimpleGraph V} (x : V)
    (h : ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → ∃ u ∈ S, ∃ v ∉ S, G.Adj u v) :
    G.Connected := by
  apply (connected_iff_exists_forall_reachable _).2
  refine ⟨x, fun y => ?_⟩
  by_contra hy
  obtain ⟨u,(hu : G.Reachable x u),v,hv,uv⟩ :=
    h {z | G.Reachable x z} ⟨x,Reachable.rfl⟩ ⟨y,hy⟩
  exact hv (hu.trans uv.reachable)

structure Block where
  n : ℕ
  graph : SimpleGraph (Fin n)
  a : Fin n
  b : Fin n

def Block.PathLen (B : Block) (l : ℕ) : Prop :=
  ∃ p : B.graph.Walk B.a B.b, p.IsPath ∧ p.length = l

def Block.Good (B : Block) : Prop :=
  B.graph.Connected ∧ (∀ ⦃x y⦄, B.graph.Adj x y → ¬ B.graph.IsBridge s(x,y)) ∧
  B.a ≠ B.b ∧ B.graph.degree B.a = 2 ∧ B.graph.degree B.b = 2 ∧
  (∀ v, v ≠ B.a → v ≠ B.b → B.graph.degree v = 3) ∧
  (¬ ∃ (k : ℕ) (v : Fin B.n) (c : B.graph.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) ∧
  (∃ l d, (d = 1 ∨ d = 2) ∧ B.PathLen l ∧ B.PathLen (l+d))

def Network {V : Type} (G : SimpleGraph V) (W : Set V) (a b : V) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (F : I → Block), (∀ i, (F i).Good) ∧
    ∀ l : I → ℕ, (∀ i, (F i).PathLen (l i)) →
      ∃ p : G.Walk a b, p.IsPath ∧ (∀ v ∈ p.support, v ∈ W) ∧
        p.length + 1 = Fintype.card I + ∑ i, l i
end Chain64


namespace Chain64
open SimpleGraph
open scoped Classical BigOperators

theorem isoSafe {V T : Type} {G : SimpleGraph V} {J : SimpleGraph T} (f : G ≃g J)
    (safe : ∀ ⦃u v⦄, G.Adj u v → ¬ G.IsBridge s(u,v)) :
    ∀ ⦃u v⦄, J.Adj u v → ¬ J.IsBridge s(u,v) := by
  intro u v uv
  let x := f.symm u
  let y := f.symm v
  have xy : G.Adj x y := f.symm.map_rel_iff.mpr uv
  have reach := not_not.mp (isBridge_iff.not.mp (safe xy))
  let g : G.deleteEdges {s(x,y)} →g J.deleteEdges {s(u,v)} :=
    ⟨f,fun {a b} ab => by
      obtain ⟨edge,ne⟩ := deleteEdges_adj.mp ab
      apply deleteEdges_adj.mpr
      refine ⟨f.map_rel_iff.mpr edge,?_⟩
      intro h
      change s(f a,f b) = s(u,v) at h
      apply ne
      change s(a,b) = s(x,y)
      simpa [x,y] using congrArg (Sym2.map f.symm) h⟩
  intro br
  apply isBridge_iff.mp br
  simpa [g,x,y] using reach.map g

theorem singleNetwork {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {W : Set V} {a b d e : V} (P : Ports G W a b d e) (ab : a ≠ b)
    (cub : ∀ u ∈ W, G.degree u = 3)
    (conn : (G.induce W).Connected)
    (safe : ∀ ⦃x y⦄, (G.induce W).Adj x y → ¬ (G.induce W).IsBridge s(x,y))
    (avoid : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (pair : ∀ (U : Type) [Fintype U] (J : SimpleGraph U) [DecidableRel J.Adj] (a b : U),
      a ≠ b → J.degree a = 2 → J.degree b = 2 → (∀ v, v ≠ a → v ≠ b → J.degree v = 3) →
      J.Connected → (∀ ⦃u v⦄, J.Adj u v → ¬ J.IsBridge s(u,v)) →
      ∃ l d, (d=1 ∨ d=2) ∧ (∃ p:J.Walk a b, p.IsPath ∧ p.length=l) ∧
        (∃ p:J.Walk a b, p.IsPath ∧ p.length=l+d)) : Network G W a b := by
  classical
  let A : W := ⟨a,P.ain⟩
  let B : W := ⟨b,P.bin⟩
  have ne : A ≠ B := fun h => ab (congrArg Subtype.val h)
  obtain ⟨da,db,rest⟩ := networkDegrees G W A B ne d e P.dout P.eout P.ad P.be
    (fun u v hv uv => (P.only u u.2 v hv uv).imp
      (fun h => ⟨Subtype.ext h.1,h.2⟩) (fun h => ⟨Subtype.ext h.1,h.2⟩)) (fun u => cub u u.2)
  let f := Fintype.equivFin W
  let J := (G.induce W).comap f.symm
  let instJ : DecidableRel J.Adj := fun _ _ => Classical.propDecidable _
  let iso : G.induce W ≃g J := (Iso.comap f.symm _).symm
  let block : Block := ⟨Fintype.card W,J,iso A,iso B⟩
  let inc := Embedding.induce (G := G) W
  have good : block.Good := by
    have a2 : J.degree (iso A) = 2 := (iso.degree_eq A).trans da
    have b2 : J.degree (iso B) = 2 := (iso.degree_eq B).trans db
    have other (v : Fin (Fintype.card W)) (va : v ≠ iso A) (vb : v ≠ iso B) : J.degree v = 3 := by
      obtain ⟨w,rfl⟩ := iso.surjective v
      exact (iso.degree_eq w).trans (rest w (fun h => va (congrArg iso h)) (fun h => vb (congrArg iso h)))
    have js := isoSafe iso safe
    have jc := iso.connected_iff.mp conn
    refine ⟨jc,@js,iso.injective.ne ne,a2,b2,other,?_,pair _ J _ _ (iso.injective.ne ne) a2 b2 other jc (@js)⟩
    rintro ⟨k,v,c,hk,hc,hl⟩
    let h := inc.toHom.comp iso.symm.toHom
    exact avoid ⟨k,_,c.map h,hk,hc.map (inc.injective.comp iso.symm.injective),(c.length_map h).trans hl⟩
  refine ⟨Unit,inferInstance,⟨()⟩,fun _ => block,fun _ => good,?_⟩
  intro l paths
  obtain ⟨p,hp,hl⟩ := paths ()
  let q := p.map iso.symm.toHom
  have hq : q.IsPath := hp.map iso.symm.injective
  let q' : (G.induce W).Walk A B := q.copy (iso.symm_apply_apply _) (iso.symm_apply_apply _)
  have hq' : q'.IsPath := (Walk.isPath_copy _ _ _).mpr hq
  refine ⟨q'.map inc.toHom,hq'.map inc.injective,?_,?_⟩
  · intro z hz
    change z ∈ (q'.map inc.toHom).support at hz
    rw [Walk.support_map,List.mem_map] at hz
    obtain ⟨v,_,rfl⟩ := hz
    exact v.2
  · have eql : q'.length = p.length := by simp [q',q]
    change (q'.map inc.toHom).length + 1 = Fintype.card Unit + ∑ i, l i
    simp [eql,hl,Nat.add_comm]
end Chain64


namespace Chain64
open SimpleGraph
open scoped Classical

theorem Ports.networkCuts' {V : Type} {G : SimpleGraph V} {W : Set V} {a b d e : V}
    (P : Ports G W a b d e) (conn : G.Connected)
    (safe : ∀ ⦃u v⦄, G.Adj u v → ¬ G.IsBridge s(u,v))
    (S : Set W) (hi : S.Nonempty) (ho : Sᶜ.Nonempty) (u v : W) :
    ∃ x ∈ S, ∃ y ∉ S, (G.induce W).Adj x y ∧
      ((⟨a,P.ain⟩ ∈ S ↔ ⟨b,P.bin⟩ ∈ S) → s(x,y) ≠ s(u,v)) := by
  apply networkCuts G conn safe W ⟨a,P.ain⟩ ⟨b,P.bin⟩ d e _ S hi ho u v
  intro p q hq hpq
  exact (P.only p p.property q hq hpq).imp
    (fun h => ⟨Subtype.ext h.1,h.2⟩) (fun h => ⟨Subtype.ext h.1,h.2⟩)

theorem Ports.networkConnected {V : Type} {G : SimpleGraph V} {W : Set V} {a b d e : V}
    (P : Ports G W a b d e) (conn : G.Connected)
    (safe : ∀ ⦃u v⦄, G.Adj u v → ¬ G.IsBridge s(u,v)) : (G.induce W).Connected := by
  apply connectedOfCross ⟨a,P.ain⟩
  intro S hi ho
  obtain ⟨u,hu,v,hv,adj,_⟩ := P.networkCuts' conn safe S hi ho ⟨a,P.ain⟩ ⟨b,P.bin⟩
  exact ⟨u,hu,v,hv,adj⟩

private theorem Ports.partitionOfCut {V : Type} {G : SimpleGraph V} {W : Set V} {a b d e : V}
    (P : Ports G W a b d e) (S : Set W) (u v : W)
    (ha : ⟨a,P.ain⟩ ∈ S) (hb : ⟨b,P.bin⟩ ∉ S)
    (hu : u ∈ S) (hv : v ∉ S) (uv : (G.induce W).Adj u v)
    (unique : ∀ x ∈ S, ∀ y ∉ S, (G.induce W).Adj x y → x = u ∧ y = v) :
    ∃ (A B : Set V) (u v : V), A ⊆ W ∧ B ⊆ W ∧ Disjoint A B ∧ G.Adj u v ∧
      Ports G A a u d v ∧ Ports G B v b u e := by
  let A : Set V := Subtype.val '' S
  let B : Set V := W \ A
  have ain (z : W) : z.val ∈ A ↔ z ∈ S := by
    constructor
    · rintro ⟨w,hw,h⟩
      exact (Subtype.ext h : w = z) ▸ hw
    · exact fun h => ⟨z,h,rfl⟩
  have subA : A ⊆ W := by rintro z ⟨w,_,rfl⟩; exact w.property
  have subB : B ⊆ W := fun _ hz => hz.1
  have aA : a ∈ A := (ain ⟨a,P.ain⟩).2 ha
  have bA : b ∉ A := fun h => hb ((ain ⟨b,P.bin⟩).1 h)
  have uA : u.val ∈ A := (ain u).2 hu
  have vA : v.val ∉ A := fun h => hv ((ain v).1 h)
  have meet (x y : V) (hx : x ∈ A) (hy : y ∈ B) (hxy : G.Adj x y) :
      x = u.val ∧ y = v.val := by
    let X : W := ⟨x,subA hx⟩
    let Y : W := ⟨y,subB hy⟩
    obtain ⟨ex,ey⟩ := unique X ((ain X).1 hx) Y (fun h => hy.2 ((ain Y).2 h)) hxy
    exact ⟨congrArg Subtype.val ex,congrArg Subtype.val ey⟩
  refine ⟨A,B,u.val,v.val,subA,subB,Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx),uv,?_,?_⟩
  · refine ⟨aA,uA,(fun h => P.dout (subA h)),vA,P.ad,uv,(fun _ h => P.dout (h ▸ v.property)),?_⟩
    intro x hx y hy xy
    by_cases yw : y ∈ W
    · exact Or.inr (meet x y hx ⟨yw,hy⟩ xy)
    · rcases P.only x (subA hx) y yw xy with h | h
      · exact Or.inl h
      · exact (bA (h.1 ▸ hx)).elim
  · refine ⟨⟨v.property,vA⟩,⟨P.bin,bA⟩,fun h => h.2 uA,(fun h => P.eout (subB h)),uv.symm,
      P.be,(fun _ h => P.eout (h ▸ u.property)),?_⟩
    intro x hx y hy xy
    by_cases yw : y ∈ W
    · have yA : y ∈ A := by by_contra h; exact hy ⟨yw,h⟩
      obtain ⟨ey,ex⟩ := meet y x yA hx xy.symm
      exact Or.inl ⟨ex,ey⟩
    · rcases P.only x (subB hx) y yw xy with h | h
      · exact (hx.2 (h.1.symm ▸ aA)).elim
      · exact Or.inr h

theorem Ports.partition {V : Type} {G : SimpleGraph V} {W : Set V} {a b d e : V}
    (P : Ports G W a b d e) (conn : G.Connected)
    (safe : ∀ ⦃u v⦄, G.Adj u v → ¬ G.IsBridge s(u,v))
    {u v : W} (uv : (G.induce W).Adj u v) (bridge : (G.induce W).IsBridge s(u,v)) :
    ∃ (A B : Set V) (u v : V), A ⊆ W ∧ B ⊆ W ∧ Disjoint A B ∧ G.Adj u v ∧
      Ports G A a u d v ∧ Ports G B v b u e := by
  classical
  let D := (G.induce W).deleteEdges {s(u,v)}
  let S : Set W := {x | D.Reachable u x}
  have hu : u ∈ S := Reachable.rfl
  have hv : v ∉ S := isBridge_iff.mp bridge
  have unique (x : W) (hx : x ∈ S) (y : W) (hy : y ∉ S) (xy : (G.induce W).Adj x y) :
      x = u ∧ y = v := by
    have eq : s(x,y) = s(u,v) := by
      by_contra h
      have ed : D.Adj x y := (deleteEdges_adj).mpr ⟨xy,by simpa using h⟩
      exact hy ((show D.Reachable u x from hx).trans ed.reachable)
    rcases Sym2.eq_iff.mp eq with h | h
    · exact h
    · exact (hv (h.1 ▸ hx)).elim
  have diff : ¬ ((⟨a,P.ain⟩ : W) ∈ S ↔ (⟨b,P.bin⟩ : W) ∈ S) := by
    intro h
    obtain ⟨x,hx,y,hy,xy,ne⟩ := P.networkCuts' conn safe S ⟨u,hu⟩ ⟨v,hv⟩ u v
    obtain ⟨rfl,rfl⟩ := unique x hx y hy xy
    exact ne h rfl
  by_cases ha : (⟨a,P.ain⟩ : W) ∈ S
  · have hb : (⟨b,P.bin⟩ : W) ∉ S := fun h => diff ⟨fun _ => h,fun _ => ha⟩
    exact P.partitionOfCut S u v ha hb hu hv uv unique
  · have hb : (⟨b,P.bin⟩ : W) ∈ S := by by_contra h; exact diff ⟨fun x => (ha x).elim,fun y => (h y).elim⟩
    apply P.partitionOfCut Sᶜ v u ha (fun h => h hb) hv (fun h => h hu) uv.symm
    intro x hx y hy xy
    have hyS : y ∈ S := by by_contra hy'; exact hy hy'
    obtain ⟨h₁,h₂⟩ := unique y hyS x hx xy.symm
    exact ⟨h₂,h₁⟩
end Chain64


namespace Chain64
open SimpleGraph
open scoped Classical BigOperators

theorem joinNetwork {V : Type} {G : SimpleGraph V} {W A B : Set V} {a u v b : V}
    (hA : A ⊆ W) (hB : B ⊆ W) (dis : Disjoint A B) (uv : G.Adj u v)
    (hL : Network G A a u) (hR : Network G B v b) : Network G W a b := by
  classical
  obtain ⟨I,_,i0,L,hL,left⟩ := hL
  obtain ⟨J,_,j0,R,hR,right⟩ := hR
  refine ⟨I ⊕ J, inferInstance, ⟨Sum.inl i0.some⟩,Sum.elim L R,?_,?_⟩
  · rintro (i | j)
    · exact hL i
    · exact hR j
  intro l hl
  obtain ⟨p,hp,pA,lp⟩ := left (l ∘ Sum.inl) (fun i => hl (.inl i))
  obtain ⟨q,hq,qB,lq⟩ := right (l ∘ Sum.inr) (fun j => hl (.inr j))
  have uA := pA u p.end_mem_support
  have uvB : u ∉ B := Set.disjoint_left.mp dis uA
  let s := Walk.cons uv q
  have hs : s.IsPath := (Walk.cons_isPath_iff _ _).2 ⟨hq,fun h => uvB (qB _ h)⟩
  refine ⟨p.append s,?_,?_,?_⟩
  · rw [Walk.isPath_def,Walk.support_append,List.nodup_append']
    refine ⟨hp.support_nodup,?_,?_⟩
    · simpa [s] using hq.support_nodup
    · intro z hz hz'
      exact Set.disjoint_left.mp dis (pA z hz) (qB z (by simpa [s] using hz'))
  · intro z hz
    rw [Walk.support_append,List.mem_append] at hz
    exact hz.elim (fun h => hA (pA _ h)) (fun h => hB (qB _ (by simpa [s] using h)))
  · simp only [Fintype.card_sum,Fintype.sum_sum_type,Walk.length_append, s, Walk.length_cons]
    simp only [Function.comp_apply] at lp lq
    omega
end Chain64


namespace Chain64
open scoped BigOperators Classical

private theorem gapMod (base q j : ℕ) (hj : j < q) :
    ∃ x < q, (base + x) % q = j := by
  have hr := Nat.mod_lt base (by omega : 0 < q)
  let y := j + q - base % q
  have sum : base % q + y = j + q := by dsimp [y]; omega
  refine ⟨y % q, Nat.mod_lt _ (by omega), ?_⟩
  rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod, sum]
  simp [Nat.mod_eq_of_lt hj]

private theorem pickCounts {ones twos x : ℕ} (one : 0 < ones) (bound : x ≤ ones + twos) :
    ∃ u ≤ ones, ∃ v ≤ twos, u + 2*v = x := by
  by_cases h : x ≤ ones
  · exact ⟨x,h,0,by omega,by omega⟩
  let v := (x - ones + 1) / 2
  exact ⟨x - 2*v, by dsimp [v]; omega, v, by dsimp [v]; omega, by dsimp [v]; omega⟩


theorem blockResidues {I : Type} [Fintype I] (F : I → Block) (good : ∀ i, (F i).Good)
    (q j : ℕ) (oddq : Odd q) (small : q ≤ Fintype.card I + 1) (hj : j < q) :
    ∃ l : I → ℕ, (∀ i, (F i).PathLen (l i)) ∧ (1 + Fintype.card I + ∑ i, l i) % q = j := by
  classical
  choose lo d hd hlo hhi using fun i => (good i).2.2.2.2.2.2.2
  let A := Finset.univ.filter (fun i => d i = 1)
  let B := Finset.univ \ A
  have count : A.card + B.card = Fintype.card I := by
    simp [B,Finset.card_sdiff_of_subset]
    exact Nat.add_sub_of_le (Finset.card_le_univ A)
  let base := 1 + Fintype.card I + ∑ i, lo i
  obtain ⟨x, hx, hit⟩ := gapMod base q j hj
  have sel : ∃ u ≤ A.card, ∃ v ≤ B.card, (base + (u + 2*v)) % q = j := by
    by_cases one : 0 < A.card
    · obtain ⟨u,hu,v,hv,eq⟩ := pickCounts one (by omega : x ≤ A.card + B.card)
      exact ⟨u,hu,v,hv,eq ▸ hit⟩
    · obtain ⟨k,hk⟩ := oddq
      by_cases even : x % 2 = 0
      · refine ⟨0,by omega,x/2,by omega,?_⟩
        rwa [show 0+2*(x/2)=x by omega]
      · refine ⟨0,by omega,(x+q)/2,by omega,?_⟩
        rw [show 0+2*((x+q)/2)=x+q by omega, ← Nat.add_assoc]
        simpa using hit
  obtain ⟨u,hu,v,hv,sel⟩ := sel
  obtain ⟨U,hU,cardU⟩ := Finset.exists_subset_card_eq hu
  obtain ⟨T,hT,cardT⟩ := Finset.exists_subset_card_eq hv
  let l (i : I) := lo i + (if i ∈ U then 1 else 0) + (if i ∈ T then 2 else 0)
  refine ⟨l,?_,?_⟩
  · intro i
    by_cases ui : i ∈ U
    · have ai := (Finset.mem_filter.mp (hU ui)).2
      have ti : i ∉ T := fun h => (Finset.mem_sdiff.mp (hT h)).2 (hU ui)
      simpa [l,ui,ti,ai] using hhi i
    · by_cases ti : i ∈ T
      · have ai : d i ≠ 1 := fun h => (Finset.mem_sdiff.mp (hT ti)).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)
        have di := (hd i).resolve_left ai
        simpa [l,ui,ti,di] using hhi i
      · simpa [l,ui,ti] using hlo i
  · have inc1 : (∑ i : I, if i ∈ U then 1 else 0) = u := by simpa using cardU
    have inc2 : (∑ i : I, if i ∈ T then 2 else 0) = 2*v := by
      simp [cardT,Nat.mul_comm]
    change (1 + Fintype.card I + ∑ i, (lo i + _ + _)) % q = j
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, inc1, inc2]
    simpa [base,Nat.add_assoc] using sel

end Chain64

section M0
namespace DeanK5
open SimpleGraph
def Kc0 {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧
    ∀ S : Finset V,S.card < k →
      (G.induce ((S : Set V)ᶜ)).Connected
def Rt0 {V : Type} [Fintype V] (G : SimpleGraph V) (x y : V) : Prop :=
  x≠y∧Kc0 (G ⊔ SimpleGraph.edge x y) 2
def Adm0 {V : Type} (G : SimpleGraph V) (x y : V) (q : ℕ) : Prop :=
  ∃ a d : ℕ,2≤ a∧(d=1∨d=2) ∧
    ∀ i : Fin q,∃ p : G.Walk x y,p.IsPath∧p.length=a+i.val*d
variable {V W : Type} {G : SimpleGraph V}
theorem qb8 {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f)
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) : (p.map f).IsPath :=
  (Walk.isPath_map_iff_of_injective hf).mpr hp
theorem qd3 (s : Set V) {u v : s} {p : (G.induce s).Walk u v}
    (hp : p.IsPath) :
    ∃ q : G.Walk u v,q.IsPath∧q.length=p.length ∧
      q.support=p.support.map Subtype.val∧∀ a∈q.support,a∈s:=by
  let e : G.induce s ↪g G:=SimpleGraph.Embedding.induce s
  obtain ⟨q,hq,hl,hs⟩ : ∃ q : G.Walk u v,q.IsPath∧q.length=p.length ∧
      q.support=p.support.map Subtype.val :=
    ⟨p.map e.toHom,qb8 _ e.injective hp,Walk.length_map _ _,
      Walk.support_map _ _⟩
  refine ⟨q,hq,hl,hs,fun a ha=>?_⟩
  rw [hs,List.mem_map] at ha
  obtain ⟨b,-,rfl⟩:=ha
  exact b.property
theorem qo4 [Fintype V] {x y : V} (h : Rt0 G x y) : Rt0 G y x:=by
  obtain ⟨hne,hk⟩:=h
  refine ⟨hne.symm,?_⟩
  rwa [SimpleGraph.edge_comm]
theorem qn4 {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    u∉p.support.tail∧p.support.tail.Nodup:=by
  have h:=hp.support_nodup
  rw [← Walk.cons_tail_support] at h
  exact List.nodup_cons.mp h
theorem qd0 {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    u∉p.support.tail :=
  (qn4 hp).1
theorem qa3 {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hp : p.IsPath) (hq : q.IsPath) (hpq : ∀ a,a∈p.support→ a∈q.support→ a=v) :
    (p.append q).IsPath∧(p.append q).length=p.length+q.length ∧
      (p.append q).support=p.support ++ q.support.tail:=by
  refine ⟨?_,Walk.length_append p q,Walk.support_append p q⟩
  rw [Walk.isPath_def,Walk.support_append,List.nodup_append']
  refine ⟨hp.support_nodup,(qn4 hq).2,?_⟩
  intro a ha hb
  have hav:=hpq a ha (List.mem_of_mem_tail hb)
  subst hav
  exact qd0 hq hb
theorem qg1 {x y : V} {q : ℕ} (h : Adm0 G x y q) :
    Adm0 G y x q:=by
  obtain ⟨a,d,ha,hd,hP⟩:=h
  refine ⟨a,d,ha,hd,fun i=>?_⟩
  obtain ⟨p,hp,hl⟩:=hP i
  exact ⟨p.reverse,hp.reverse,by rw [Walk.length_reverse,hl]⟩
theorem qj2 {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f)
    {x y : V} {q : ℕ} (h : Adm0 G x y q) : Adm0 H (f x) (f y) q:=by
  obtain ⟨a,d,ha,hd,hP⟩:=h
  refine ⟨a,d,ha,hd,fun i=>?_⟩
  obtain ⟨p,hp,hl⟩:=hP i
  exact ⟨p.map f,qb8 f hf hp,by rw [Walk.length_map,hl]⟩
theorem qp2 {H : SimpleGraph V} (hle : H≤ G) {x y : V} {q : ℕ}
    (h : Adm0 H x y q) : Adm0 G x y q :=
  qj2 (SimpleGraph.Hom.ofLE hle) (fun _ _ hab=>hab) h
end DeanK5
end M0
section M1
namespace Dt
open SimpleGraph
variable {V : Type} {J : SimpleGraph V}
private def TracePath (J : SimpleGraph V) (f : ℕ→ V) (n : ℕ) : Prop :=
  (∀ k < n,J.Adj (f k) (f (k+1)))∧Set.InjOn f (Set.Iic n)
private structure Route (J : SimpleGraph V) (A : Set V) (a b : V) (n : ℕ) where
  walk : J.Walk a b
  simple : walk.IsPath
  length : walk.length=n
  within : ∀ x∈walk.support,x∈A
namespace Route
variable {A B : Set V} {a b c x y : V} {n m : ℕ}
private def mono (p : Route J A a b n) (h : A⊆B) : Route J B a b n :=
  { p with within:=fun x hx=>h (p.within x hx) }
private def f (p : Route J A a b n):=p.walk.getVert
private theorem path (p : Route J A a b n) : TracePath J p.f n:=by
  rcases p with ⟨w,hw,rfl,_⟩
  exact ⟨fun _=>w.adj_getVert_succ,hw.getVert_injOn⟩
private theorem first (p : Route J A a b n) : p.f 0=a:=p.walk.getVert_zero
private theorem last (p : Route J A a b n) : p.f n=b:=by
  exact (congrArg p.walk.getVert p.length.symm).trans p.walk.getVert_length
private theorem ne (p : Route J A a b n) (hn : 0 < n) : a≠b:=by
  intro e
  have:=p.path.2 (show n≤ n from le_rfl) (Nat.zero_le _) (p.last.trans (e.symm.trans p.first.symm))
  omega
private def reverse (p : Route J A a b n) : Route J A b a n :=
  ⟨p.walk.reverse,p.simple.reverse,by simp [p.length],fun x hx=>p.within x (by simpa using hx)⟩
private def edge (h : J.Adj a b) : Route J ({a,b} : Set V) a b 1 :=
  ⟨.cons h .nil,by simp [Walk.isPath_def,h.ne],rfl,by simp⟩
end Route
private structure Theta (J : SimpleGraph V) where
  a : V
  b : V
  l : Fin 3→ ℕ
  p : ∀ i,Route J Set.univ a b (l i)
  pos : ∀ i,0 < l i
  two : ∀ i j,i≠j→ 3≤ l i+l j
  cross : ∀ i j,i≠j→ ∀ x∈(p i).walk.support,x∈(p j).walk.support→ x=a∨x=b
namespace Theta
variable (T : Theta J)
private def f (i : Fin 3):=(T.p i).f
private theorem start (i : Fin 3) : T.f i 0=T.a:=(T.p i).first
private theorem stop (i : Fin 3) : T.f i (T.l i)=T.b:=(T.p i).last
private theorem adj (i : Fin 3) : ∀ k < T.l i,J.Adj (T.f i k) (T.f i (k+1)) :=
  (T.p i).path.1
variable {T}
private theorem qw3 {i : Fin 3} {k m : ℕ} (hk : k≤ T.l i) (hm : m≤ T.l i)
    (h : T.f i k=T.f i m) : k=m:=(T.p i).path.2 hk hm h
private theorem qaq9 {i : Fin 3} {k : ℕ} (hk : k≤ T.l i) (h : T.f i k=T.a) : k=0 :=
  qw3 hk (Nat.zero_le _) (h.trans (T.start i).symm)
private theorem qap3 {i : Fin 3} {k : ℕ} (hk : k≤ T.l i) (h : T.f i k=T.b) : k=T.l i :=
  qw3 hk le_rfl (h.trans (T.stop i).symm)
private theorem qab1 {i : Fin 3} {k : ℕ} (hk : k≤ T.l i) :
    T.f i k∈(T.p i).walk.support :=
  Walk.mem_support_iff_exists_getVert.mpr ⟨k,rfl,by simpa only [(T.p i).length] using hk⟩
private theorem qam1 {i j : Fin 3} (hij : i≠j) {k m : ℕ} (hk : k≤ T.l i) (hm : m≤ T.l j)
    (h : T.f i k=T.f j m) : (k=0∧m=0)∨(k=T.l i∧m=T.l j):=by
  rcases T.cross i j hij _ (qab1 hk) (h ▸ qab1 hm) with e|e
  · exact Or.inl ⟨qaq9 hk e,qaq9 hm (h.symm.trans e)⟩
  · exact Or.inr ⟨qap3 hk e,qap3 hm (h.symm.trans e)⟩
private theorem inj (i j : Fin 3) (k m : ℕ) (hk : k≤ T.l i) (hm : m≤ T.l j)
    (h : T.f i k=T.f j m) : (i=j∧k=m)∨(k=0∧m=0)∨(k=T.l i∧m=T.l j):=by
  by_cases e : i=j
  · subst j
    exact Or.inl ⟨rfl,qw3 hk hm h⟩
  · exact Or.inr (qam1 e hk hm h)
end Theta
namespace Theta
end Theta
namespace Theta
variable (T : Theta J)
end Theta
namespace Theta
variable {T : Theta J}
variable [DecidableEq V]
end Theta
private def Route.inside {A B : Set V} {a b : V} {n : ℕ}
    (p : Route J A a b n) (ha : a∈B) (hb : b∈B) (h : A⊆B) :
    (J.induce B).Walk ⟨a,ha⟩ ⟨b,hb⟩ :=
  p.walk.induce B fun _ hx=>h (p.within _ hx)
namespace Theta
variable [DecidableEq V] (T : Theta J)
end Theta
private abbrev Routes (J : SimpleGraph V) (A : Set V) :=
  ∃ x y : V,x≠y∧∃ n : Fin 3→ ℕ,Function.Injective (fun i=>n i % 5) ∧
    Nonempty (∀ i,Route J A x y (n i))
namespace Theta
variable [DecidableEq V] (T : Theta J)
end Theta
private def kn (v : Fin 10) : List (Fin 10) :=
  ![[1,5,8],[0,2],[1,3,9],[2,4],[3,7,8],[0,6],[5,7,9],[4,6],[0,4],[2,6]] v
private def Certificate (a b : Fin 10) (n : ℕ) (p : List (Fin 10)) : Prop :=
  p[0]! = a∧p[n]! = b∧(∀ i : Fin n,p[i.val+1]!∈kn p[i.val]!) ∧
    ∀ i j : Fin (n+1),p[i.val]! = p[j.val]!→ i=j
private instance (a b : Fin 10) (n : ℕ) (p : List (Fin 10)) :
    Decidable (Certificate a b n p):=by unfold Certificate;infer_instance
namespace Theta
variable [DecidableEq V] {T : Theta J} {i j k : Fin 3} {w : V}
end Theta
end Dt
end M1
section M2
namespace DeanK5
open SimpleGraph
variable {V W : Type}
section Rc0
variable {G : SimpleGraph V}
def Rc0 (G : SimpleGraph V) (t : Finset V) (u v : V) : Prop :=
  ∃ p : G.Walk u v,∀ a∈p.support,a∈t
def Lk0 (G : SimpleGraph V) (t : Finset V) : Prop :=
  ∀ u∈t,∀ v∈t,Rc0 G t u v
theorem Rc0.refl {t : Finset V} {u : V} (hu : u∈t) : Rc0 G t u u :=
  ⟨Walk.nil,fun a ha=>by rw [Walk.mem_support_nil_iff] at ha;exact ha ▸ hu⟩
theorem Rc0.symm {t : Finset V} {u v : V} (h : Rc0 G t u v) : Rc0 G t v u:=by
  obtain ⟨p,hp⟩:=h
  exact ⟨p.reverse,fun a ha=>hp a (by simpa using ha)⟩
theorem Rc0.trans {t : Finset V} {u v w : V} (h₁ : Rc0 G t u v) (h₂ : Rc0 G t v w) :
    Rc0 G t u w:=by
  obtain ⟨p,hp⟩:=h₁
  obtain ⟨q,hq⟩:=h₂
  refine ⟨p.append q,fun a ha=>?_⟩
  rcases (Walk.mem_support_append_iff p q).mp ha with ha|ha
  exacts [hp a ha,hq a ha]
theorem Rc0.adj {t : Finset V} {u v : V} (hu : u∈t) (hv : v∈t) (h : G.Adj u v) :
    Rc0 G t u v :=
  ⟨Walk.cons h Walk.nil,fun a ha=>by
    simp only [Walk.support_cons,Walk.support_nil,List.mem_cons,List.not_mem_nil,
      or_false] at ha
    rcases ha with rfl|rfl <;> assumption⟩
theorem Rc0.mono {s t : Finset V} {u v : V} (hst : s⊆t) (h : Rc0 G s u v) :
    Rc0 G t u v:=by
  obtain ⟨p,hp⟩:=h
  exact ⟨p,fun a ha=>hst (hp a ha)⟩
theorem qai3 {H : SimpleGraph W} (f : V→ W) {u v : V} (p : G.Walk u v)
    (hf : ∀ a∈p.support,∀ b∈p.support,G.Adj a b→ f a=f b∨H.Adj (f a) (f b)) :
    ∃ q : H.Walk (f u) (f v),∀ c∈q.support,∃ a∈p.support,f a=c:=by
  induction p with
  | nil=>exact ⟨Walk.nil,fun c hc =>
      ⟨_,Walk.start_mem_support _,(Walk.mem_support_nil_iff.mp hc).symm⟩⟩
  | @cons a b w h p ih =>
    obtain ⟨q,hq⟩:=ih fun x hx y hy hxy=>hf x (by simp [hx]) y (by simp [hy]) hxy
    have hq' : ∀ c∈q.support,∃ x∈(Walk.cons h p).support,f x=c:=fun c hc=>by
      obtain ⟨x,hx,rfl⟩:=hq c hc
      exact ⟨x,by simp [hx],rfl⟩
    rcases hf a (by simp) b (by simp) h with he|he
    · exact ⟨q.copy he.symm rfl,fun c hc=>hq' c (by simpa using hc)⟩
    · refine ⟨Walk.cons he q,fun c hc=>?_⟩
      rw [Walk.support_cons,List.mem_cons] at hc
      rcases hc with rfl|hc
      exacts [⟨a,by simp,rfl⟩,hq' c hc]
theorem Rc0.proj {H : SimpleGraph W} (f : V→ W) {s : Finset V}
    {t : Finset W} {u v : V}
    (hf : ∀ a∈s,∀ b∈s,G.Adj a b→ f a=f b∨H.Adj (f a) (f b))
    (hst : ∀ a∈s,f a∈t) (h : Rc0 G s u v) : Rc0 H t (f u) (f v):=by
  obtain ⟨p,hp⟩:=h
  obtain ⟨q,hq⟩:=qai3 (H:=H) f p fun a ha b hb=>hf a (hp a ha) b (hp b hb)
  refine ⟨q,fun c hc=>?_⟩
  obtain ⟨a,ha,rfl⟩:=hq c hc
  exact hst a (hp a ha)
theorem Rc0.map {H : SimpleGraph W} (f : G →g H) {s : Finset V}
    {t : Finset W} {u v : V} (hst : ∀ a∈s,f a∈t) (h : Rc0 G s u v) :
    Rc0 H t (f u) (f v) :=
  h.proj f (fun _ _ _ _ hab=>Or.inr (f.map_adj hab)) hst
theorem Rc0.mono_graph {H : SimpleGraph V} (hle : G≤ H) {t : Finset V} {u v : V}
    (h : Rc0 G t u v) : Rc0 H t u v:=by
  obtain ⟨p,hp⟩:=h
  exact ⟨p.mapLe hle,fun a ha=>hp a (by simpa using ha)⟩
theorem qa4 {t : Finset V} (c : V) (h : ∀ v∈t,Rc0 G t c v) : Lk0 G t :=
  fun u hu v hv=>(h u hu).symm.trans (h v hv)
theorem Lk0.mono_graph {H : SimpleGraph V} (hle : G≤ H) {t : Finset V}
    (h : Lk0 G t) : Lk0 H t :=
  fun u hu v hv=>(h u hu v hv).mono_graph hle
theorem qg2 (t : Finset V) {u : V} (hu : u∈t) :
    ∃ R⊆t,u∈R∧(∀ a∈R,∀ d∈t,G.Adj a d→ d∈R)∧∀ a∈R,Rc0 G t u a:=by
  classical
  refine ⟨t.filter (Rc0 G t u),Finset.filter_subset _ _,
    Finset.mem_filter.mpr ⟨hu,Rc0.refl hu⟩,fun a ha d hd had=>?_,
    fun a ha=>(Finset.mem_filter.mp ha).2⟩
  have ha':=Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨hd,ha'.2.trans (Rc0.adj ha'.1 hd had)⟩
theorem qb9 {C : Finset V} {D : V→ Prop}
    (hC : ∀ c∈C,∀ w,G.Adj c w→ w∈C∨D w) :
    ∀ {u v : V} (p : G.Walk u v),u∈C→ (∀ a∈p.support,¬ D a) →
      ∀ a∈p.support,a∈C:=by
  intro u v p
  induction p with
  | nil =>
    intro hu _ a ha
    rw [Walk.mem_support_nil_iff] at ha
    exact ha ▸ hu
  | @cons a b c h p ih =>
    intro hu hD x hx
    have hb : b∈C:=(hC a hu b h).resolve_right (hD b (by simp))
    rw [Walk.support_cons,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact hu
    · exact ih hb (fun y hy=>hD y (by simp [hy])) x hx
theorem qv2 {H : SimpleGraph W} (f : G ↪g H) :
    ∀ {a b : W} (p : H.Walk a b) (u v : V),f u=a→ f v=b →
      (∀ c∈p.support,c∈Set.range f) →
      ∃ q : G.Walk u v,q.length=p.length∧q.support.map f=p.support:=by
  intro a b p
  induction p with
  | nil =>
    intro u v hu hv _
    obtain rfl : u=v:=f.injective (hu.trans hv.symm)
    exact ⟨Walk.nil,rfl,by simp [hu]⟩
  | @cons a c b h p ih =>
    intro u v hu hv hr
    obtain ⟨t,rfl⟩:=hr c (by simp)
    obtain ⟨q,hl,hs⟩:=ih t v rfl hv fun x hx=>hr x (by simp [hx])
    subst hu
    exact ⟨Walk.cons (f.map_adj_iff.mp h) q,by simp [hl],by simp [hs]⟩
theorem qe9 (S : V→ Prop) :
    ∀ {u v : V} (p : G.Walk u v),S v→ ∃ r,S r∧∃ q : G.Walk u r,
      (∀ t∈q.support,t∈p.support)∧(∀ t∈q.support,S t→ t=r) ∧
      (p.IsPath→ q.IsPath):=by
  classical
  intro u v p
  induction p with
  | nil=>exact fun hv=>⟨_,hv,Walk.nil,fun t ht=>ht,fun t ht _=>by simpa using ht,
      fun _=>Walk.IsPath.nil⟩
  | @cons a b c h p ih =>
    intro hc
    by_cases ha : S a
    · exact ⟨a,ha,Walk.nil,fun t ht=>by simp_all,fun t ht _=>by simpa using ht,
        fun _=>Walk.IsPath.nil⟩
    obtain ⟨r,hr,q,hq,hqS,hqp⟩:=ih hc
    refine ⟨r,hr,Walk.cons h q,fun t ht=>?_,fun t ht hS=>?_,fun hp=>?_⟩
    · rw [Walk.support_cons,List.mem_cons] at ht ⊢
      exact ht.imp_right (hq t)
    · rw [Walk.support_cons,List.mem_cons] at ht
      rcases ht with rfl|ht
      exacts [absurd hS ha,hqS t ht hS]
    · rw [Walk.cons_isPath_iff] at hp ⊢
      exact ⟨hqp hp.1,fun hm=>hp.2 (hq a hm)⟩
theorem qg3 {s : Finset V} (h : (G.induce (s : Set V)).Connected) :
    Lk0 G s:=by
  intro u hu v hv
  obtain ⟨p⟩:=h ⟨u,hu⟩ ⟨v,hv⟩
  let e : G.induce (s : Set V) ↪g G:=Embedding.induce _
  refine ⟨p.map e.toHom,fun a ha=>?_⟩
  have ha' : a∈(p.map e.toHom).support:=ha
  rw [Walk.support_map,List.mem_map] at ha'
  obtain ⟨b,-,rfl⟩:=ha'
  exact b.2
theorem qd1 {s : Finset V} (hne : s.Nonempty) (h : Lk0 G s) :
    (G.induce (s : Set V)).Connected:=by
  obtain ⟨c,hc⟩:=hne
  have key : ∀ v : (s : Set V),(G.induce (s : Set V)).Reachable ⟨c,hc⟩ v:=fun v=>by
    obtain ⟨p,hp⟩:=h c hc v.1 v.2
    exact ⟨p.induce _ fun a ha=>Finset.mem_coe.mpr (hp a ha)⟩
  have : Nonempty (s : Set V):=⟨⟨c,hc⟩⟩
  exact ⟨fun u v=>(key u).symm.trans (key v)⟩
end Rc0
section KConnBasics
variable {G : SimpleGraph V}
theorem qf8 [Fintype V] (h : 2 < Fintype.card V) (u v : V) : ∃ w,w≠u∧w≠v:=by
  classical
  obtain ⟨w,-,hw⟩:=Finset.exists_mem_notMem_of_card_lt_card (s:={u,v})
    (t:=Finset.univ) (by rw [Finset.card_univ];exact lt_of_le_of_lt Finset.card_le_two h)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hw
  exact ⟨w,hw.1,hw.2⟩
theorem kConn_iff_linked [Fintype V] [DecidableEq V] {k : ℕ} :
    Kc0 G k↔k < Fintype.card V∧∀ S : Finset V,S.card < k→ Lk0 G Sᶜ:=by
  refine and_congr_right fun hk=>forall_congr' fun S=>imp_congr_right fun hS=>?_
  have hcoe : ((Sᶜ : Finset V) : Set V)=(S : Set V)ᶜ:=Finset.coe_compl S
  constructor
  · intro h
    apply qg3
    rw [hcoe]
    exact h
  · intro h
    have hne : (Sᶜ : Finset V).Nonempty:=by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty,Finset.compl_eq_empty_iff] at hne
      rw [hne,Finset.card_univ] at hS
      omega
    rw [← hcoe]
    exact qd1 hne h
theorem kConn_two_iff [Fintype V] [DecidableEq V] :
    Kc0 G 2↔2 < Fintype.card V∧∀ w : V,Lk0 G (Finset.univ.erase w):=by
  rw [kConn_iff_linked]
  refine and_congr_right fun hc=>⟨fun h w=>?_,fun h S hS=>?_⟩
  · have:=h {w} (by simp)
    rwa [Finset.compl_singleton] at this
  · rcases (by omega : S.card=0∨S.card=1) with h0|h1
    · rw [Finset.card_eq_zero] at h0
      subst h0
      intro u _ v _
      obtain ⟨w,hwu,hwv⟩:=qf8 hc u v
      exact (h w u (by simp [hwu.symm]) v (by simp [hwv.symm])).mono (by simp)
    · obtain ⟨w,rfl⟩:=Finset.card_eq_one.mp h1
      rw [Finset.compl_singleton]
      exact h w
theorem qe8 [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {k : ℕ}
    (h : Kc0 G k) (v : V) : k≤ G.degree v:=by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨hk,hl⟩:=kConn_iff_linked.mp h
  have hN : (G.neighborFinset v).card < k:=by rwa [card_neighborFinset_eq_degree]
  obtain ⟨w,-,hw⟩:=Finset.exists_mem_notMem_of_card_lt_card
    (s:=insert v (G.neighborFinset v)) (t:=Finset.univ)
    (by rw [Finset.card_univ];exact lt_of_le_of_lt (Finset.card_insert_le _ _) (by omega))
  rw [Finset.mem_insert,not_or] at hw
  obtain ⟨p,hp⟩:=hl _ hN v (by simp) w (Finset.mem_compl.mpr hw.2)
  cases p with
  | nil=>exact hw.1 rfl
  | cons ha q =>
    exact Finset.mem_compl.mp (hp _ (by simp)) ((G.mem_neighborFinset _ _).mpr ha)
theorem ql8 (hG : G.Connected) {Q S : Finset V} (hQ : Q.Nonempty) (hS : S.Nonempty)
    (hQS : Disjoint Q S) (hcl : ∀ q∈Q,∀ w,G.Adj q w→ w∈Q∨w∈S) :
    ∃ q∈Q,∃ s∈S,G.Adj q s:=by
  obtain ⟨q,hq⟩:=hQ
  obtain ⟨s,hs⟩:=hS
  obtain ⟨p⟩:=hG.preconnected q s
  obtain ⟨d,-,hd1,hd2⟩ :=
    p.exists_boundary_dart (Q : Set V) hq fun h=>Finset.disjoint_left.mp hQS h hs
  exact ⟨d.fst,hd1,d.snd,(hcl _ hd1 _ d.adj).resolve_left hd2,d.adj⟩
end KConnBasics
section Adjoin
variable {G : SimpleGraph V}
def av0 (G : SimpleGraph V) (Z : Finset V) : SimpleGraph (Option V) where
  Adj a b:=match a,b with
    | some u,some v=>G.Adj u v
    | none,some v=>v∈Z
    | some u,none=>u∈Z
    | none,none=>False
  symm:=⟨by
    rintro (_|a) (_|b) h
    exacts [h,h,h,h.symm]⟩
  loopless:=⟨by
    rintro (_|a) h
    exacts [h,G.irrefl h]⟩
@[simp] theorem adjoin_adj_some {Z : Finset V} {u v : V} :
    (av0 G Z).Adj (some u) (some v)↔G.Adj u v:=Iff.rfl
@[simp] theorem adjoin_adj_none_some {Z : Finset V} {v : V} :
    (av0 G Z).Adj none (some v)↔v∈Z:=Iff.rfl
@[simp] theorem adjoin_adj_some_none {Z : Finset V} {v : V} :
    (av0 G Z).Adj (some v) none↔v∈Z:=Iff.rfl
@[simp] theorem adjoin_not_adj_none {Z : Finset V} : ¬ (av0 G Z).Adj none none:=id
instance [DecidableEq V] [DecidableRel G.Adj] (Z : Finset V) :
    DecidableRel (av0 G Z).Adj:=fun a b =>
  match a,b with
  | some u,some v=>inferInstanceAs (Decidable (G.Adj u v))
  | none,some v=>inferInstanceAs (Decidable (v∈Z))
  | some u,none=>inferInstanceAs (Decidable (u∈Z))
  | none,none=>inferInstanceAs (Decidable False)
def qab2 (G : SimpleGraph V) (Z : Finset V) : G ↪g av0 G Z where
  toFun:=some
  inj':=Option.some_injective V
  map_rel_iff':=Iff.rfl
@[simp] theorem coe_someEmb {Z : Finset V} : ⇑(qab2 G Z)=some:=rfl
end Adjoin
section Induced
variable {G : SimpleGraph V}
theorem qg8 [DecidableEq V] (s : Finset V) (hc : 2 < s.card)
    (h : ∀ w∈s,Lk0 G (s.erase w)) : Kc0 (G.induce (s : Set V)) 2:=by
  classical
  refine kConn_two_iff.mpr ⟨by simpa using hc,fun w u hu v hv=>?_⟩
  obtain ⟨p,hp⟩:=h w.1 w.2 u.1
    (Finset.mem_erase.mpr ⟨fun h'=>Finset.ne_of_mem_erase hu (Subtype.ext h'),u.2⟩) v.1
    (Finset.mem_erase.mpr ⟨fun h'=>Finset.ne_of_mem_erase hv (Subtype.ext h'),v.2⟩)
  have hps : ∀ a∈p.support,a∈(s : Set V):=fun a ha =>
    Finset.mem_coe.mpr (Finset.mem_of_mem_erase (hp a ha))
  refine ⟨p.induce _ hps,fun a ha=>?_⟩
  have ha' : a∈(p.induce _ hps).support:=ha
  rw [Walk.support_induce,List.mem_attachWith] at ha'
  exact Finset.mem_erase.mpr
    ⟨fun h'=>Finset.ne_of_mem_erase (hp _ ha') (congrArg Subtype.val h'),Finset.mem_univ _⟩
theorem qac1 (s : Set V) {x y : V} (hx : x∈s) (hy : y∈s) :
    (G ⊔ edge x y).induce s=G.induce s ⊔ edge ⟨x,hx⟩ ⟨y,hy⟩:=by
  ext a b
  simp [edge_adj,Subtype.ext_iff]
theorem qb4 [DecidableEq V] {s : Finset V} {x y : V} (hxy : x≠y)
    (hc : 2 < s.card) (h : ∀ w∈s,Lk0 (G ⊔ edge x y) (s.erase w)) (hx : x∈s)
    (hy : y∈s) : Rt0 (G.induce (s : Set V)) ⟨x,hx⟩ ⟨y,hy⟩ :=
  ⟨fun h'=>hxy (congrArg Subtype.val h'),by
    rw [← qac1]
    exact qg8 s hc h⟩
def de0 (G : SimpleGraph V) (u v : V) : SimpleGraph V:=G\edge u v
theorem rooted_delEdge_iff [Fintype V] {x y : V} : Rt0 (de0 G x y) x y↔Rt0 G x y:=by
  unfold Rt0 de0
  rw [sdiff_sup_self]
theorem qe3 {x y : V} {t : Finset V} {u v : V} (hx : x∉t∨y∉t)
    (h : Rc0 (G ⊔ edge x y) t u v) : Rc0 G t u v :=
  h.proj (H:=G) id (fun a ha b hb hab=>by
    simp only [sup_adj,edge_adj] at hab
    rcases hab with hab|⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,-⟩
    · exact Or.inr hab
    · exact (hx.elim (fun h=>h ha) (fun h=>h hb)).elim
    · exact (hx.elim (fun h=>h hb) (fun h=>h ha)).elim) (fun a ha=>ha)
theorem qu9 [Fintype V] [DecidableEq V] {x y : V} (h : Rt0 G x y) :
    G.Connected:=by
  obtain ⟨hc,hl⟩:=kConn_two_iff.mp h.2
  have hx : ∀ a,a≠y→ G.Reachable a x:=fun a ha =>
    (qe3 (Or.inr (Finset.notMem_erase y _))
      (hl y a (by simp [ha]) x (by simp [h.1]))).elim fun p _=>⟨p⟩
  have hy : ∀ a,a≠x→ G.Reachable a y:=fun a ha =>
    (qe3 (Or.inl (Finset.notMem_erase x _))
      (hl x a (by simp [ha]) y (by simp [h.1.symm]))).elim fun p _=>⟨p⟩
  obtain ⟨t,htx,hty⟩:=qf8 hc x y
  have hxy : G.Reachable x y:=(hx t hty).symm.trans (hy t htx)
  have : Nonempty V:=⟨x⟩
  have hall : ∀ a,G.Reachable a x:=fun a =>
    if hay : a=y then hay ▸ hxy.symm else hx a hay
  exact ⟨fun a b=>(hall a).trans (hall b).symm⟩
end Induced
section EndBlocks
variable {G : SimpleGraph V}
end EndBlocks
section RootedSides
variable {G : SimpleGraph V}
def qar6 (G : SimpleGraph V) (b : V) : Prop :=
  ∃ u v,u≠b∧v≠b∧∀ p : G.Walk u v,b∈p.support
theorem qh7 [Fintype V] [DecidableEq V] (hc : 2 < Fintype.card V)
    (h : ¬ Kc0 G 2) : ∃ b,qar6 G b:=by
  by_contra hno
  refine h (kConn_two_iff.mpr ⟨hc,fun w u hu v hv=>?_⟩)
  by_contra hr
  refine hno ⟨w,u,v,Finset.ne_of_mem_erase hu,Finset.ne_of_mem_erase hv,fun p=>?_⟩
  by_contra hp
  exact hr ⟨p,fun a ha=>Finset.mem_erase.mpr ⟨fun h'=>hp (h' ▸ ha),Finset.mem_univ a⟩⟩
theorem qq0 [Fintype V] [DecidableEq V] {x y b : V} (h : Rt0 G x y)
    (hbx : b≠x) (hby : b≠y) {C : Finset V} (hxC : x∈C) (hyC : y∉C) (hbC : b∉C)
    (hcl : ∀ c∈C,∀ w,G.Adj c w→ w∈C∨w=b) (hlink : Lk0 G C) (hC : C≠{x})
    (hx : x∈insert b C) (hb : b∈insert b C) :
    Rt0 (G.induce ((insert b C : Finset V) : Set V)) ⟨x,hx⟩ ⟨b,hb⟩:=by
  obtain ⟨-,hl⟩:=kConn_two_iff.mp h.2
  have hcard : 2 < (insert b C).card:=by
    rw [Finset.card_insert_of_notMem hbC]
    have : 1 < C.card:=by
      by_contra h'
      exact hC (Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hxC,fun a ha=>Finset.card_le_one.mp (by omega) a ha x hxC⟩)
    omega
  have hyB : y∉insert b C:=by simp [hby.symm,hyC]
  have key : ∀ a d,G.Adj a d→ a∈insert b C→ d∉insert b C→ a=b:=fun a d had ha hd=>by
    rcases Finset.mem_insert.mp ha with rfl|haC
    · rfl
    · rcases hcl a haC d had with h'|rfl
      · exact absurd (Finset.mem_insert_of_mem h') hd
      · exact absurd (Finset.mem_insert_self _ _) hd
  refine qb4 hbx.symm hcard (fun w hw=>?_) hx hb
  by_cases hwb : w=b
  · subst hwb
    rw [Finset.erase_insert hbC]
    exact hlink.mono_graph le_sup_left
  refine qa4 b fun v hv=>?_
  have hr:=hl w b (by simp [Ne.symm hwb]) v (by simp [Finset.ne_of_mem_erase hv])
  have hπ:=hr.proj (H:=G ⊔ edge x b) (t:=(insert b C).erase w)
    (fun a=>if a∈insert b C then a else b)
    (fun a _ d _ had=>?_) (fun a ha=>?_)
  · rwa [if_pos (Finset.mem_insert_self b C),if_pos (Finset.mem_of_mem_erase hv)] at hπ
  · simp only [sup_adj,edge_adj] at had
    rcases had with had|⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,-⟩
    · split_ifs with ha hd hd
      · exact Or.inr (Or.inl had)
      · exact Or.inl (key a d had ha hd)
      · exact Or.inl (key d a had.symm hd ha).symm
      · exact Or.inl rfl
    · rw [if_pos hx,if_neg hyB]
      exact Or.inr (Or.inr (by simp [edge_adj,hbx,hbx.symm]))
    · rw [if_pos hx,if_neg hyB]
      exact Or.inr (Or.inr (by simp [edge_adj,hbx,hbx.symm]))
  · split_ifs with ha'
    · exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase ha,ha'⟩
    · exact Finset.mem_erase.mpr ⟨Ne.symm hwb,Finset.mem_insert_self b C⟩
theorem qm4 [Fintype V] [DecidableEq V] {x y b : V} (h : Rt0 G x y)
    (hb : qar6 G b) :
    b≠x∧b≠y∧∃ Cx Cy : Finset V,x∈Cx∧y∈Cy∧b∉Cx∧b∉Cy ∧
      Disjoint Cx Cy∧(∀ a,a≠b→ a∈Cx∨a∈Cy) ∧
      (∀ c∈Cx,∀ w,G.Adj c w→ w∈Cx∨w=b) ∧
      (∀ c∈Cy,∀ w,G.Adj c w→ w∈Cy∨w=b)∧Lk0 G Cx∧Lk0 G Cy ∧
      (Cx={x}∨∀ (h₁ : x∈insert b Cx) (h₂ : b∈insert b Cx),
        Rt0 (G.induce ((insert b Cx : Finset V) : Set V)) ⟨x,h₁⟩ ⟨b,h₂⟩) ∧
      (Cy={y}∨∀ (h₁ : b∈insert b Cy) (h₂ : y∈insert b Cy),
        Rt0 (G.induce ((insert b Cy : Finset V) : Set V)) ⟨b,h₁⟩ ⟨y,h₂⟩):=by
  classical
  obtain ⟨u₀,v₀,hu₀,hv₀,hsep⟩:=hb
  obtain ⟨-,hl⟩:=kConn_two_iff.mp h.2
  set t:=Finset.univ.erase b with ht
  have hmt : ∀ a,a≠b→ a∈t:=fun a ha=>Finset.mem_erase.mpr ⟨ha,Finset.mem_univ a⟩
  have hsep' : ¬ Rc0 G t u₀ v₀:=fun ⟨p,hp⟩=>Finset.notMem_erase b _ (hp b (hsep p))
  have hbx : b≠x:=by
    rintro rfl
    exact hsep' (qe3 (Or.inl (Finset.notMem_erase _ _))
      (hl b u₀ (hmt _ hu₀) v₀ (hmt _ hv₀)))
  have hby : b≠y:=by
    rintro rfl
    exact hsep' (qe3 (Or.inr (Finset.notMem_erase _ _))
      (hl b u₀ (hmt _ hu₀) v₀ (hmt _ hv₀)))
  have hxy_or : ∀ a∈t,Rc0 G t a x∨Rc0 G t a y:=fun a ha=>by
    obtain ⟨p,hp⟩:=hl b a ha x (hmt _ hbx.symm)
    obtain ⟨r,hr,q,hqs,hqS,-⟩:=qe9 (fun z=>z=x∨z=y) p (Or.inl rfl)
    obtain ⟨q',hq'⟩:=qai3 (H:=G) id q fun a' ha' d' hd' had=>by
      simp only [sup_adj] at had
      rcases had with had|had
      · exact Or.inr had
      · rw [edge_adj] at had
        obtain ⟨hh,-⟩:=had
        have h1:=hqS a' ha' (by rcases hh with ⟨rfl,-⟩|⟨rfl,-⟩ <;> simp)
        have h2:=hqS d' hd' (by rcases hh with ⟨-,rfl⟩|⟨-,rfl⟩ <;> simp)
        exact Or.inl (h1.trans h2.symm)
    have hreach : Rc0 G t a r:=⟨q',fun z hz=>by
      obtain ⟨z',hz',rfl⟩:=hq' z hz
      exact hp z' (hqs z' hz')⟩
    rcases hr with rfl|rfl
    exacts [Or.inl hreach,Or.inr hreach]
  have hnxy : ¬ Rc0 G t x y:=fun hxy=>hsep' (by
    have hx' : ∀ a∈t,Rc0 G t a x:=fun a ha =>
      (hxy_or a ha).elim id fun h'=>h'.trans hxy.symm
    exact (hx' u₀ (hmt _ hu₀)).trans (hx' v₀ (hmt _ hv₀)).symm)
  have side : ∀ r,r≠b→ r∈t.filter (Rc0 G t r)∧b∉t.filter (Rc0 G t r) ∧
      (∀ c∈t.filter (Rc0 G t r),∀ w,G.Adj c w→ w∈t.filter (Rc0 G t r)∨w=b) ∧
      Lk0 G (t.filter (Rc0 G t r)):=by
    intro r hrb
    set C:=t.filter (Rc0 G t r) with hC
    have hrC : r∈C:=Finset.mem_filter.mpr ⟨hmt _ hrb,Rc0.refl (hmt _ hrb)⟩
    have hcl : ∀ c∈C,∀ w,G.Adj c w→ w∈C∨w=b:=fun c hc w hw=>by
      by_cases hwb : w=b
      · exact Or.inr hwb
      · have hc':=Finset.mem_filter.mp hc
        exact Or.inl (Finset.mem_filter.mpr
          ⟨hmt _ hwb,hc'.2.trans (Rc0.adj hc'.1 (hmt _ hwb) hw)⟩)
    refine ⟨hrC,fun h'=>Finset.notMem_erase b _ (Finset.mem_filter.mp h').1,hcl,
      qa4 r fun a ha=>?_⟩
    obtain ⟨p,hp⟩:=(Finset.mem_filter.mp ha).2
    exact ⟨p,qb9 (D:=(·=b)) hcl p hrC
      (fun z hz hzb=>Finset.notMem_erase b _ (hzb ▸ hp z hz))⟩
  obtain ⟨hxC,hbCx,hclx,hlx⟩:=side x hbx.symm
  obtain ⟨hyC,hbCy,hcly,hly⟩:=side y hby.symm
  have hdisj : Disjoint (t.filter (Rc0 G t x)) (t.filter (Rc0 G t y)) :=
    Finset.disjoint_left.mpr fun a hax hay =>
      hnxy ((Finset.mem_filter.mp hax).2.trans (Finset.mem_filter.mp hay).2.symm)
  refine ⟨hbx,hby,_,_,hxC,hyC,hbCx,hbCy,hdisj,fun a hab=>?_,hclx,hcly,hlx,hly,
    ?_,?_⟩
  · rcases hxy_or a (hmt _ hab) with h'|h'
    · exact Or.inl (Finset.mem_filter.mpr ⟨hmt _ hab,h'.symm⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hmt _ hab,h'.symm⟩)
  · by_cases hCx : t.filter (Rc0 G t x)={x}
    · exact Or.inl hCx
    · exact Or.inr fun h₁ h₂=>qq0 h hbx hby hxC
        (Finset.disjoint_right.mp hdisj hyC) hbCx hclx hlx hCx h₁ h₂
  · by_cases hCy : t.filter (Rc0 G t y)={y}
    · exact Or.inl hCy
    · exact Or.inr fun h₁ h₂=>qo4 (qq0 (qo4 h) hby hbx hyC
        (Finset.disjoint_left.mp hdisj hxC) hbCy hcly hly hCy h₂ h₁)
end RootedSides
section Boundary
variable {Q : SimpleGraph W} {A₁ A₂ : Finset W}
theorem qa8 (i : Fin 2) : i=0∨i=1:=by
  revert i
  decide
def qm8 (A₁ A₂ : Finset W) (i : Fin 2) : Finset W:=if i=0 then A₁ else A₂
@[simp] theorem rootSet_zero : qm8 A₁ A₂ 0=A₁:=by simp [qm8]
@[simp] theorem rootSet_one : qm8 A₁ A₂ 1=A₂:=by simp [qm8]
def bg0 (Q : SimpleGraph W) (A₁ A₂ : Finset W) : SimpleGraph (Fin 2 ⊕ W) where
  Adj a b:=match a,b with
    | Sum.inr u,Sum.inr v=>Q.Adj u v
    | Sum.inl i,Sum.inr u=>u∈qm8 A₁ A₂ i
    | Sum.inr u,Sum.inl i=>u∈qm8 A₁ A₂ i
    | Sum.inl _,Sum.inl _=>False
  symm:=⟨by
    rintro (i|u) (j|v) h
    exacts [h,h,h,h.symm]⟩
  loopless:=⟨by
    rintro (i|u) h
    exacts [h,Q.irrefl h]⟩
@[simp] theorem bnd_adj_inr {u v : W} :
    (bg0 Q A₁ A₂).Adj (Sum.inr u) (Sum.inr v)↔Q.Adj u v:=Iff.rfl
@[simp] theorem bnd_adj_inl_inr {i : Fin 2} {u : W} :
    (bg0 Q A₁ A₂).Adj (Sum.inl i) (Sum.inr u)↔u∈qm8 A₁ A₂ i:=Iff.rfl
@[simp] theorem bnd_adj_inr_inl {i : Fin 2} {u : W} :
    (bg0 Q A₁ A₂).Adj (Sum.inr u) (Sum.inl i)↔u∈qm8 A₁ A₂ i:=Iff.rfl
@[simp] theorem bnd_not_adj_inl {i j : Fin 2} :
    ¬ (bg0 Q A₁ A₂).Adj (Sum.inl i) (Sum.inl j):=id
end Boundary
section Contract
variable {G : SimpleGraph V}
theorem qf4 {Z : Finset V} {v : V} {p : (av0 G Z).Walk none (some v)}
    (hp : p.IsPath) :
    ∃ a∈Z,∃ m : G.Walk a v,m.IsPath∧p.length=m.length+1 ∧
      p.support=none :: m.support.map some:=by
  cases p with
  | @cons _ c _ h q =>
    rw [Walk.cons_isPath_iff] at hp
    cases c with
    | none=>exact absurd h adjoin_not_adj_none
    | some a =>
      obtain ⟨m,hl,hs⟩:=qv2 (qab2 G Z) q a v rfl rfl fun c hc=>by
        cases c with
        | none=>exact absurd hc hp.2
        | some c=>exact ⟨c,rfl⟩
      have hs' : m.support.map some=q.support:=by simpa using hs
      refine ⟨a,h,m,?_,by simp [hl],by simp [hs']⟩
      have hnd:=hp.1.support_nodup
      rw [← hs'] at hnd
      exact Walk.IsPath.mk' (hnd.of_map _)
end Contract
section Links
variable {G : SimpleGraph V}
theorem qd2 {u v : V} (p : G.Walk u v) (h : u≠v) : 0 < p.length :=
  Nat.pos_of_ne_zero fun h0=>h (Walk.eq_of_length_eq_zero h0)
end Links
end DeanK5
end M2
section M3
namespace DeanK5
open SimpleGraph
section Families
variable {V W : Type} {G : SimpleGraph V}
def AdmH (G : SimpleGraph V) (x y : V) (q : ℕ) (S : Set V) : Prop :=
  ∃ a d : ℕ,2≤ a∧(d=1∨d=2) ∧
    ∀ i : Fin q,∃ p : G.Walk x y,p.IsPath∧p.length=a+i.val*d∧∀ v∈p.support,v∈S
theorem AdmH.mono {x y : V} {q : ℕ} {S T : Set V} (h : AdmH G x y q S) (hST : S⊆T) :
    AdmH G x y q T:=by
  obtain ⟨a,d,ha,hd,h⟩:=h
  exact ⟨a,d,ha,hd,fun i=>(h i).elim fun p hp=>⟨p,hp.1,hp.2.1,fun v hv =>
    hST (hp.2.2 v hv)⟩⟩
end Families
section Restore
variable {V W : Type}
variable {B : SimpleGraph V}
end Restore
section Sides
variable {V : Type} {B : SimpleGraph V}
end Sides
structure H40 {V : Type} [Fintype V] [DecidableEq V] (B : SimpleGraph V)
    [DecidableRel B.Adj] where
  U : Finset V
  c : Option V
  hc_not_mem : ∀ v,c=some v→ v∉U
  hc_compl : ∀ v,v∈U∨c=some v
  hconn4 : Kc0 (B.induce (U : Set V)) 4
  hdeg4 : ∀ v : (U : Set V),4≤ (B.induce (U : Set V)).degree v
  D : Finset (U : Set V)
  hD_def : ∀ v : (U : Set V),v∈D↔(B.induce (U : Set V)).degree v=4
  hD_card : D.card≤ 4
  hD_adj : ∀ v∈D,∃ cv,c=some cv∧B.Adj cv v.val
  hdeg5_off_D : ∀ v : (U : Set V),v∉D→ 5≤ (B.induce (U : Set V)).degree v
section Host
variable {V : Type} [Fintype V] [DecidableEq V] {B : SimpleGraph V} [DecidableRel B.Adj]
namespace H40
variable (h : H40 B)
end H40
end Host
end DeanK5
end M3
section M4
namespace DeanK5
open SimpleGraph
section Host
variable {V : Type} [Fintype V] [DecidableEq V] {B : SimpleGraph V} [DecidableRel B.Adj]
end Host
end DeanK5
end M4
section M5
namespace DeanK5
open SimpleGraph
private def Route {X : Type} [DecidableEq X] (G : SimpleGraph X) (F : Finset X)
    (a b : X) (n : ℕ) : Prop :=
  ∃ p : G.Walk a b,p.IsPath∧p.length=n∧∀ v∈p.support,v∈F
section Routes
variable {X : Type} [DecidableEq X] {G : SimpleGraph X} {F S T : Finset X}
private theorem Route.mono {K : Finset X} {a b : X} {n : ℕ}
    (h : Route G F a b n) (hK : F⊆K) : Route G K a b n:=by
  obtain ⟨p,hp,hl,hs⟩:=h
  exact ⟨p,hp,hl,fun v hv=>hK (hs v hv)⟩
private theorem Route.edge {a b : X} (ha : a∈F) (hb : b∈F) (e : G.Adj a b) :
    Route G F a b 1 :=
  ⟨e.toWalk,(Adj.isPath_toWalk e),rfl,by simp [Adj.toWalk,ha,hb]⟩
end Routes
section Cores
variable {X : Type} [DecidableEq X] {G : SimpleGraph X} {S T : Finset X}
variable [DecidableRel G.Adj]
end Cores
section Components
variable {X : Type} [Fintype X] [DecidableEq X] {G : SimpleGraph X} [DecidableRel G.Adj]
variable {S T F Q : Finset X}
end Components
section BoundaryLift
variable {X W V : Type} {I : SimpleGraph W} {B : SimpleGraph V}
end BoundaryLift
section Boundary
variable {X : Type} [Fintype X] [DecidableEq X] {G : SimpleGraph X} [DecidableRel G.Adj]
variable {F Q O : Finset X}
end Boundary
section Host
variable {V : Type} [Fintype V] [DecidableEq V] {B : SimpleGraph V} [DecidableRel B.Adj]
variable (h : H40 B)
private abbrev U:=(h.U : Set V)
private abbrev J:=B.induce (h.U : Set V)
end Host
end DeanK5
end M5
section M6
namespace DeanK5
open SimpleGraph
variable {V : Type} {B : SimpleGraph V}
private structure Ep0 (B : SimpleGraph V) (x y : V) (S : Set V) where
  walk : B.Walk x y
  isPath : walk.IsPath
  inside : ∀ v∈walk.support,v∈S
private def Ep0.reverse {a b : V} {S : Set V} (P : Ep0 B a b S) : Ep0 B b a S :=
  ⟨P.walk.reverse,P.isPath.reverse,fun z hz =>
    P.inside z (by simpa only [Walk.support_reverse,List.mem_reverse] using hz)⟩
section Host
variable [Fintype V] [DecidableEq V] [DecidableRel B.Adj]
end Host
end DeanK5
end M6
section M7
namespace DeanK5
end DeanK5
end M7
section M8
namespace DeanK5
open SimpleGraph
def Ch0 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V) (z : Option V) (q : ℕ) : Prop :=
  1≤ q∧Rt0 G x y ∧
  (∃ v : V,v≠x∧v≠y∧z≠some v) ∧
  (∀ v : V,v≠x→ v≠y→ z≠some v→ q+1≤ G.degree v)
def Ca0 (q N : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (z : Option V),Fintype.card V+G.edgeFinset.card < N →
    Ch0 G x y z q→ Adm0 G x y q
theorem Ca0.mono {q N M : ℕ} (h : Ca0 q N) (hM : M≤ N) : Ca0 q M:=by
  intro V _ _ G _ x y z hlt hH
  exact h V G x y z (by omega) hH
variable {V W : Type}
theorem qu8 [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y : V} {z : Option V} {q : ℕ} (h : Ch0 G x y z q) : Ch0 G y x z q :=
  ⟨h.1,qo4 h.2.1,h.2.2.1.imp fun _ hv=>⟨hv.2.1,hv.1,hv.2.2⟩,
    fun v h1 h2 h3=>h.2.2.2 v h2 h1 h3⟩
namespace Cb
section Generic
variable {G : SimpleGraph V}
theorem qh0 {H : SimpleGraph W} [Fintype G.edgeSet] [Fintype H.edgeSet]
    (f : W→ V) (hf : Function.Injective f) (hadj : ∀ a b,H.Adj a b→ G.Adj (f a) (f b)) :
    H.edgeFinset.card≤ G.edgeFinset.card:=by
  refine Finset.card_le_card_of_injOn (Sym2.map f) (fun e he=>?_)
    (Sym2.map.injective hf).injOn
  revert he
  refine Sym2.ind (fun a b=>?_) e
  intro he
  simp only [Finset.mem_coe,mem_edgeFinset,mem_edgeSet] at he ⊢
  exact hadj a b he
theorem card_edge_le_of_proj {H : SimpleGraph W} [Fintype G.edgeSet] [Fintype H.edgeSet]
    (π : V→ W) (h : ∀ a b,H.Adj a b→ ∃ u v,G.Adj u v∧π u=a∧π v=b) :
    H.edgeFinset.card≤ G.edgeFinset.card:=by
  classical
  refine le_trans (Finset.card_le_card fun e he=>?_)
    (Finset.card_image_le (s:=G.edgeFinset) (f:=Sym2.map π))
  revert he
  refine Sym2.ind (fun a b=>?_) e
  intro he
  rw [mem_edgeFinset,mem_edgeSet] at he
  obtain ⟨u,v,huv,rfl,rfl⟩:=h a b he
  exact Finset.mem_image.mpr ⟨s(u,v),by rwa [mem_edgeFinset,mem_edgeSet],rfl⟩
theorem qj6 {H : SimpleGraph W} {v : V} {w : W} [Fintype (G.neighborSet v)]
    [Fintype (H.neighborSet w)] (g : V→ W) (hg : ∀ u,G.Adj v u→ H.Adj w (g u))
    (hinj : ∀ u₁ u₂,G.Adj v u₁→ G.Adj v u₂→ g u₁=g u₂→ u₁=u₂) :
    G.degree v≤ H.degree w:=by
  rw [← card_neighborFinset_eq_degree,← card_neighborFinset_eq_degree]
  refine Finset.card_le_card_of_injOn g (fun u hu=>?_) (fun u₁ h₁ u₂ h₂ h=>?_)
  · simp only [Finset.mem_coe,mem_neighborFinset] at hu ⊢
    exact hg u hu
  · simp only [Finset.mem_coe,mem_neighborFinset] at h₁ h₂
    exact hinj u₁ u₂ h₁ h₂ h
theorem qo9 [DecidableEq V] (s : Finset V) {u : V} (hu : u∈s)
    (hcl : ∀ w,G.Adj u w→ w∈s) [Fintype (G.neighborSet u)]
    [Fintype ((G.induce (s : Set V)).neighborSet ⟨u,hu⟩)] :
    G.degree u≤ (G.induce (s : Set V)).degree ⟨u,hu⟩ :=
  qj6 (fun w=>if h : w∈s then ⟨w,h⟩ else ⟨u,hu⟩)
    (fun w hw=>by simp only [dif_pos (hcl w hw)];exact hw)
    (fun w₁ w₂ h₁ h₂ h=>by
      simp only [dif_pos (hcl w₁ h₁),dif_pos (hcl w₂ h₂),Subtype.mk.injEq] at h
      exact h)
theorem qs9 {a b v : V} [Fintype (G.neighborSet v)]
    [Fintype ((de0 G a b).neighborSet v)] (hva : v≠a) (hvb : v≠b) :
    G.degree v≤ (de0 G a b).degree v :=
  qj6 id (fun w hw=>by
    simp only [de0,sdiff_adj,edge_adj,id]
    refine ⟨hw,?_⟩
    rintro ⟨⟨h,-⟩|⟨h,-⟩,-⟩
    exacts [hva h,hvb h]) (fun _ _ _ _ h=>h)
theorem qj8 {a b : V} [Fintype G.edgeSet] [Fintype (de0 G a b).edgeSet]
    (h : G.Adj a b) : (de0 G a b).edgeFinset.card < G.edgeFinset.card:=by
  refine Finset.card_lt_card (edgeFinset_ssubset_edgeFinset.mpr
    (lt_of_le_of_ne sdiff_le fun he=>?_))
  have h' : (de0 G a b).Adj a b:=by rw [he];exact h
  simp [de0,edge_adj,h.ne] at h'
theorem qaa6 [Fintype V] [DecidableEq V] {H : SimpleGraph V} (hle : G≤ H)
    {k : ℕ} (h : Kc0 G k) : Kc0 H k:=by
  obtain ⟨hk,hl⟩:=kConn_iff_linked.mp h
  exact kConn_iff_linked.mpr ⟨hk,fun S hS=>(hl S hS).mono_graph hle⟩
theorem card_lt_of_notMem [Fintype V] {s : Finset V} {a : V} (h : a∉s) :
    s.card < Fintype.card V:=by
  rw [← Finset.card_univ]
  exact Finset.card_lt_card ⟨Finset.subset_univ _,fun h'=>h (h' (Finset.mem_univ a))⟩
theorem exists_pull {ι : W→ V} (hι : Function.Injective ι) (z : Option V) :
    ∃ z' : Option W,∀ w,z'=some w↔z=some (ι w):=by
  by_cases h : ∃ w,z=some (ι w)
  · obtain ⟨w₀,hw₀⟩:=h
    refine ⟨some w₀,fun w=>⟨fun h'=>?_,fun h'=>?_⟩⟩
    · rw [Option.some.inj h'] at hw₀
      exact hw₀
    · rw [hw₀,Option.some.injEq] at h'
      rw [hι h']
  · exact ⟨none,fun w=>⟨fun h'=>absurd h' (by simp),fun h'=>absurd ⟨w,h'⟩ h⟩⟩
theorem map_some_iff {o : Option W} {a : W} : o.map some=some (some a)↔o=some a:=by
  cases o <;> simp
theorem qaj1 [Fintype V] [DecidableEq V] (z : Option V) (a b c : V)
    (h : 4 < Fintype.card V) : ∃ v,v≠a∧v≠b∧v≠c∧z≠some v:=by
  have key : ∀ s : Finset V,s.card≤ 4→ ∃ v,v∉s:=fun s hs=>by
    obtain ⟨v,-,hv⟩:=Finset.exists_mem_notMem_of_card_lt_card (s:=s) (t:=Finset.univ)
      (by rw [Finset.card_univ];omega)
    exact ⟨v,hv⟩
  cases z with
  | none =>
    obtain ⟨v,hv⟩:=key {a,b,c} (Finset.card_le_three.trans (by norm_num))
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hv
    exact ⟨v,hv.1,hv.2.1,hv.2.2,by simp⟩
  | some w =>
    obtain ⟨v,hv⟩:=key {a,b,c,w} Finset.card_le_four
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hv
    exact ⟨v,hv.1,hv.2.1,hv.2.2.1,fun h=>hv.2.2.2 (Option.some.inj h).symm⟩
theorem qr5 {a b u w : V} (h : (G ⊔ edge a b).Adj u w)
    (hn : ¬ (u=a∧w=b∨u=b∧w=a)) : G.Adj u w:=by
  rw [sup_adj,edge_adj] at h
  exact h.resolve_right fun h'=>hn h'.1
theorem exists_adj_ne [Fintype V] [DecidableEq V] (hK : Kc0 G 2) (u b : V) :
    ∃ w,G.Adj u w∧w≠b:=by
  classical
  have h:=qe8 hK u
  rw [← card_neighborFinset_eq_degree] at h
  obtain ⟨w,hw,hwb⟩:=Finset.exists_mem_ne (by omega : 1 < (G.neighborFinset u).card) b
  exact ⟨w,(mem_neighborFinset _ _ _).mp hw,hwb⟩
theorem qr3 [Fintype V] [DecidableEq V] (hK : Kc0 G 2) {w r u : V} {R : Finset V}
    (hr : r∈R) (hu : u∉R) (hrw : r≠w) (huw : u≠w) :
    ∃ c∈R,∃ d,d∉R∧d≠w∧G.Adj c d:=by
  obtain ⟨p,hp⟩:=(kConn_two_iff.mp hK).2 w r (by simp [hrw]) u (by simp [huw])
  obtain ⟨d,hd,h1,h2⟩:=p.exists_boundary_dart (R : Set V) hr hu
  exact ⟨d.fst,h1,d.snd,h2,
    Finset.ne_of_mem_erase (hp _ (p.dart_snd_mem_support_of_mem_darts hd)),d.adj⟩
theorem qal1 (t : Finset V) {u : V} (hu : u∈t) :
    ∃ R⊆t,u∈R∧(∀ a∈R,∀ d,G.Adj a d→ d∈R∨d∉t)∧Lk0 G R:=by
  obtain ⟨R,hRt,huR,hcl,hr⟩:=qg2 (G:=G) t hu
  have hcl' : ∀ a∈R,∀ d,G.Adj a d→ d∈R∨d∉t:=fun a ha d hd=>by
    by_cases hdt : d∈t
    · exact Or.inl (hcl a ha d hdt hd)
    · exact Or.inr hdt
  refine ⟨R,hRt,huR,hcl',qa4 u fun v hv=>?_⟩
  obtain ⟨p,hp⟩:=hr v hv
  exact ⟨p,qb9 (D:=(·∉t)) hcl' p huR fun a ha h=>h (hp a ha)⟩
theorem qe6 [DecidableEq V] {D : Finset V} {t c : V} (hl : Lk0 G D) (hc : c∈D)
    (h : G.Adj t c) : Lk0 G (insert t D):=by
  refine qa4 t fun v hv=>?_
  rcases Finset.mem_insert.mp hv with rfl|hv
  · exact Rc0.refl (Finset.mem_insert_self _ _)
  · exact (Rc0.adj (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hc) h).trans
      ((hl c hc v hv).mono (Finset.subset_insert _ _))
theorem adj_of_linked {C : Finset V} {y c : V} (hl : Lk0 G C) (hy : y∈C) (hc : c∈C)
    (hcy : c≠y) : ∃ w∈C,G.Adj y w:=by
  obtain ⟨p,hp⟩:=hl y hy c hc
  cases p with
  | nil=>exact absurd rfl hcy
  | cons h p=>exact ⟨_,hp _ (by simp),h⟩
theorem qah9 {x y : V} {P₁ P₂ : G.Walk x y} (h₁ : P₁.IsPath) (h₂ : P₂.IsPath)
    (hl : 2≤ P₁.length) (hd : P₂.length=P₁.length+1∨P₂.length=P₁.length+2) :
    Adm0 G x y 2:=by
  refine ⟨P₁.length,P₂.length - P₁.length,hl,by omega,fun i=>?_⟩
  rcases qa8 i with rfl|rfl
  · exact ⟨P₁,h₁,by rw [show ((0 : Fin 2) : ℕ)=0 from rfl];omega⟩
  · exact ⟨P₂,h₂,by rw [show ((1 : Fin 2) : ℕ)=1 from rfl];omega⟩
end Generic
section Calls
variable {G : SimpleGraph V}
def qan7 (G : SimpleGraph V) (s : Finset V) (x y : V) (q : ℕ) : Prop :=
  ∃ a d : ℕ,2≤ a∧(d=1∨d=2) ∧
    ∀ i : Fin q,∃ p : G.Walk x y,p.IsPath∧p.length=a+i.val*d∧∀ v∈p.support,v∈s
theorem qm2 {s : Finset V} {x y : V} {q : ℕ} (h : qan7 G s x y q) :
    Adm0 G x y q:=by
  obtain ⟨a,d,ha,hd,hP⟩:=h
  exact ⟨a,d,ha,hd,fun i=>(hP i).elim fun p hp=>⟨p,hp.1,hp.2.1⟩⟩
theorem qr4 {s : Finset V} {x r y : V} {q : ℕ} (h : qan7 G s x r q) (Q : G.Walk r y)
    (hQ : Q.IsPath) (hQs : ∀ a∈Q.support,a∈s→ a=r) : Adm0 G x y q:=by
  obtain ⟨a,d,ha,hd,hP⟩:=h
  refine ⟨a+Q.length,d,by omega,hd,fun i=>?_⟩
  obtain ⟨p,hp,hl,hs⟩:=hP i
  obtain ⟨hpath,hlen,-⟩:=qa3 hp hQ fun b hb hb'=>hQs b hb' (hs b hb)
  exact ⟨p.append Q,hpath,by rw [hlen,hl];ring⟩
theorem induce_call {q N : ℕ} (ih : Ca0 q N) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (s : Finset V) {x r : V} (hx : x∈s) (hr : r∈s) (z : Option V) (hq : 1≤ q)
    (hR : Rt0 (G.induce (s : Set V)) ⟨x,hx⟩ ⟨r,hr⟩) (hN : s.card+G.edgeFinset.card < N)
    (hdeg : ∀ u∈s,u≠x→ u≠r→ z≠some u →
      q+1≤ G.degree u∧∀ w,G.Adj u w→ w∈s)
    (hwit : ∃ u∈s,u≠x∧u≠r∧z≠some u) : qan7 G s x r q:=by
  classical
  obtain ⟨z',hz'⟩:=exists_pull (W:=↥(s : Set V)) Subtype.val_injective z
  have hmeas : Fintype.card (s : Set V)+(G.induce (s : Set V)).edgeFinset.card < N:=by
    have h1 : Fintype.card (s : Set V)=s.card:=by simp
    have h2:=qh0 (G:=G) (H:=G.induce (s : Set V)) Subtype.val
      Subtype.val_injective fun _ _ h=>h
    omega
  have hwit' : ∃ u : (s : Set V),u≠⟨x,hx⟩∧u≠⟨r,hr⟩∧z'≠some u:=by
    obtain ⟨u,hu,hux,hur,huz⟩:=hwit
    exact ⟨⟨u,hu⟩,fun h=>hux (congrArg Subtype.val h),fun h=>hur (congrArg Subtype.val h),
      fun h=>huz ((hz' _).mp h)⟩
  have hdeg' : ∀ u : (s : Set V),u≠⟨x,hx⟩→ u≠⟨r,hr⟩→ z'≠some u →
      q+1≤ (G.induce (s : Set V)).degree u:=by
    intro u hux hur huz
    obtain ⟨hd,hcl⟩:=hdeg u.1 u.2 (fun h=>hux (Subtype.ext h)) (fun h=>hur (Subtype.ext h))
      (fun h=>huz ((hz' u).mpr h))
    exact hd.trans (qo9 s u.2 hcl)
  obtain ⟨a,d,ha,hd,hP⟩ :=
    ih _ (G.induce (s : Set V)) ⟨x,hx⟩ ⟨r,hr⟩ z' hmeas ⟨hq,hR,hwit',hdeg'⟩
  refine ⟨a,d,ha,hd,fun i=>?_⟩
  obtain ⟨p,hp,hl⟩:=hP i
  obtain ⟨p',hp',hl',-,hs⟩:=qd3 (G:=G) (s : Set V) hp
  exact ⟨p',hp',hl'.trans hl,fun v hv=>hs v hv⟩
theorem rooted_adjoin [Fintype V] [DecidableEq V] {A : Finset V} (Z : Finset (A : Set V)) {r : V}
    (hr : r∈A) (hcard : 2≤ A.card) (hA : Lk0 G A)
    (hcut : ∀ w∈A,∀ v∈A.erase w,∃ c∈A.erase w,
      (c=r∨∃ h : c∈A,(⟨c,h⟩ : (A : Set V))∈Z)∧Rc0 G (A.erase w) c v) :
    Rt0 (av0 (G.induce (A : Set V)) Z) none (some ⟨r,hr⟩):=by
  classical
  obtain ⟨g,hg⟩ : ∃ g : V→ Option (A : Set V),∀ w (h : w∈A),g w=some ⟨w,h⟩ :=
    ⟨fun w=>if h : w∈A then some ⟨w,h⟩ else none,fun w h=>dif_pos h⟩
  have hproj : ∀ (t : Finset V) (T : Finset (Option (A : Set V))) (u v : V),t⊆A →
      (∀ a∈t,g a∈T)→ Rc0 G t u v →
      Rc0 (av0 (G.induce (A : Set V)) Z ⊔ edge none (some ⟨r,hr⟩)) T (g u) (g v) :=
    fun t T u v htA hT h=>h.proj g (fun a ha b hb hab=>Or.inr (Or.inl (by
      rw [hg a (htA ha),hg b (htA hb)];exact hab))) hT
  have hcA : Fintype.card (A : Set V)=A.card:=by simp
  refine ⟨by simp,kConn_two_iff.mpr ⟨by rw [Fintype.card_option,hcA];omega,fun w=>?_⟩⟩
  cases w with
  | none =>
    refine qa4 (some ⟨r,hr⟩) fun v hv=>?_
    obtain ⟨v,rfl⟩:=Option.ne_none_iff_exists'.mp (Finset.ne_of_mem_erase hv)
    have h:=hproj A (Finset.univ.erase none) r v.1 subset_rfl (fun a ha=>by simp [hg a ha])
      (hA r hr v.1 v.2)
    rwa [hg r hr,hg v.1 v.2] at h
  | some w =>
    refine qa4 none fun v hv=>?_
    cases v with
    | none=>exact Rc0.refl (by simp)
    | some v =>
      have hvw : v.1∈A.erase w.1:=Finset.mem_erase.mpr
        ⟨fun h=>Finset.ne_of_mem_erase hv (congrArg some (Subtype.ext h)),v.2⟩
      obtain ⟨c,hc,hcz,hcv⟩:=hcut w.1 w.2 v.1 hvw
      have hcA:=Finset.mem_of_mem_erase hc
      have hT : ∀ a∈A.erase w.1,g a∈Finset.univ.erase (some w):=fun a ha=>by
        rw [hg a (Finset.mem_of_mem_erase ha)]
        refine Finset.mem_erase.mpr ⟨fun h=>Finset.ne_of_mem_erase ha ?_,Finset.mem_univ _⟩
        exact congrArg Subtype.val (Option.some.inj h)
      have h2:=hproj _ _ c v.1 (Finset.erase_subset _ _) hT hcv
      rw [hg v.1 v.2] at h2
      have hcT:=hT c hc
      rw [hg c hcA] at h2 hcT
      refine Rc0.trans (Rc0.adj (by simp) hcT ?_) h2
      rcases hcz with hcr|⟨h,hcZ⟩
      · exact Or.inr (by simp [edge_adj,hcr])
      · exact Or.inl hcZ
theorem qae0 {q N : ℕ} (ih : Ca0 q N) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (A K : Finset V) {r : V} (hr : r∈A) (z : Option V) (hq : 1≤ q)
    (hKA : ∀ k∈K,k∉A) (hA : Lk0 G A) (hcard : 2≤ A.card)
    (hcut : ∀ w∈A,∀ R⊆A.erase w,R.Nonempty →
      (∀ c∈R,∀ d∈A.erase w,G.Adj c d→ d∈R)→ ∃ c∈R,c=r∨∃ k∈K,G.Adj c k)
    (hN : A.card+1+G.edgeFinset.card < N)
    (hdeg : ∀ u∈A,u≠r→ z≠some u→ q+1≤ G.degree u ∧
      (∀ w,G.Adj u w→ w∈A∨w∈K)∧∀ k₁∈K,∀ k₂∈K,G.Adj u k₁→ G.Adj u k₂→ k₁=k₂)
    (hwit : ∃ u∈A,u≠r∧z≠some u) :
    ∃ a d : ℕ,2≤ a∧(d=1∨d=2)∧∀ i : Fin q,∃ k∈K,∃ p : G.Walk k r,
      p.IsPath∧p.length=a+i.val*d∧∀ v∈p.support.tail,v∈A:=by
  classical
  obtain ⟨Z,hZ⟩ : ∃ Z : Finset (A : Set V),∀ a,a∈Z↔∃ k∈K,G.Adj a.1 k :=
    ⟨Finset.univ.filter fun a=>∃ k∈K,G.Adj a.1 k,fun a=>by simp⟩
  obtain ⟨g,hg,hg'⟩ : ∃ g : V→ Option (A : Set V),(∀ w (h : w∈A),g w=some ⟨w,h⟩) ∧
      ∀ w,w∉A→ g w=none :=
    ⟨fun w=>if h : w∈A then some ⟨w,h⟩ else none,fun w h=>dif_pos h,fun w h=>dif_neg h⟩
  have hroot:=rooted_adjoin (G:=G) Z hr hcard hA fun w hw v hv=>by
    obtain ⟨R,hRs,hvR,hRcl,hRr⟩:=qg2 (G:=G) (A.erase w) hv
    obtain ⟨c,hc,hcz⟩:=hcut w hw R hRs ⟨v,hvR⟩ hRcl
    refine ⟨c,hRs hc,?_,(hRr c hc).symm⟩
    rcases hcz with h|⟨k,hk,hck⟩
    · exact Or.inl h
    · exact Or.inr ⟨Finset.mem_of_mem_erase (hRs hc),(hZ _).mpr ⟨k,hk,hck⟩⟩
  obtain ⟨z',hz'⟩:=exists_pull (W:=↥(A : Set V)) Subtype.val_injective z
  have hmeas : Fintype.card (Option (A : Set V)) +
      (av0 (G.induce (A : Set V)) Z).edgeFinset.card < N:=by
    have h1 : Fintype.card (A : Set V)=A.card:=by simp
    have h2:=card_edge_le_of_proj (G:=G) (H:=av0 (G.induce (A : Set V)) Z) g
      fun a b hab=>by
        cases a with
        | none =>
          cases b with
          | none=>exact absurd hab adjoin_not_adj_none
          | some b =>
            obtain ⟨k,hk,hbk⟩:=(hZ b).mp hab
            exact ⟨k,b.1,hbk.symm,hg' k (hKA k hk),hg b.1 b.2⟩
        | some a =>
          cases b with
          | none =>
            obtain ⟨k,hk,hak⟩:=(hZ a).mp hab
            exact ⟨a.1,k,hak,hg a.1 a.2,hg' k (hKA k hk)⟩
          | some b=>exact ⟨a.1,b.1,hab,hg a.1 a.2,hg b.1 b.2⟩
    rw [Fintype.card_option,h1]
    omega
  have hwit' : ∃ o : Option (A : Set V),o≠none∧o≠some ⟨r,hr⟩∧z'.map some≠some o:=by
    obtain ⟨u,hu,hur,huz⟩:=hwit
    exact ⟨some ⟨u,hu⟩,by simp,fun h=>hur (by simpa using h),
      fun h=>huz ((hz' _).mp (map_some_iff.mp h))⟩
  have hdeg' : ∀ o : Option (A : Set V),o≠none→ o≠some ⟨r,hr⟩→ z'.map some≠some o →
      q+1≤ (av0 (G.induce (A : Set V)) Z).degree o:=by
    intro o hon hor hoz
    cases o with
    | none=>exact absurd rfl hon
    | some u =>
      obtain ⟨hd,hcl,huniq⟩:=hdeg u.1 u.2 (fun h=>hor (congrArg some (Subtype.ext h)))
        fun h=>hoz (map_some_iff.mpr ((hz' u).mpr h))
      refine hd.trans (qj6 g (fun w hw=>?_) fun w₁ w₂ h₁ h₂ h=>?_)
      · by_cases hwA : w∈A
        · rw [hg w hwA]
          exact hw
        · rw [hg' w hwA]
          exact (hZ u).mpr ⟨w,(hcl w hw).resolve_left hwA,hw⟩
      · by_cases h₁A : w₁∈A <;> by_cases h₂A : w₂∈A
        · rw [hg _ h₁A,hg _ h₂A] at h
          simpa using h
        · rw [hg _ h₁A,hg' _ h₂A] at h
          exact absurd h (by simp)
        · rw [hg' _ h₁A,hg _ h₂A] at h
          exact absurd h (by simp)
        · exact huniq w₁ ((hcl w₁ h₁).resolve_left h₁A) w₂ ((hcl w₂ h₂).resolve_left h₂A) h₁ h₂
  obtain ⟨a,d,ha,hd,hP⟩:=ih _ (av0 (G.induce (A : Set V)) Z) none
    (some ⟨r,hr⟩) (z'.map some) hmeas ⟨hq,hroot,hwit',hdeg'⟩
  refine ⟨a,d,ha,hd,fun i=>?_⟩
  obtain ⟨p,hp,hl⟩:=hP i
  obtain ⟨c,hc,m,hm,hml,-⟩:=qf4 hp
  obtain ⟨k,hk,hck⟩:=(hZ c).mp hc
  obtain ⟨m',hm',hml',-,hms⟩:=qd3 (G:=G) (A : Set V) hm
  refine ⟨k,hk,Walk.cons hck.symm m',
    (Walk.cons_isPath_iff _ _).mpr ⟨hm',fun h=>hKA k hk (hms k h)⟩,?_,fun v hv=>?_⟩
  · rw [Walk.length_cons,hml',← hml,hl]
  · rw [Walk.support_cons,List.tail_cons] at hv
    exact hms v hv
theorem qq1 [Fintype V] [DecidableEq V] (hK : Kc0 G 2) {R : Finset V} {x v : V}
    (hxv : x≠v) (hxR : x∉R) (hvR : v∉R)
    (hcl : ∀ c∈R,∀ w,G.Adj c w→ w∈R∨w=x∨w=v) (hc : 2 < Rᶜ.card) :
    Rt0 (G.induce ((Rᶜ : Finset V) : Set V)) ⟨x,Finset.mem_compl.mpr hxR⟩
      ⟨v,Finset.mem_compl.mpr hvR⟩:=by
  obtain ⟨-,hl⟩:=kConn_two_iff.mp hK
  refine qb4 hxv hc (fun w hw=>?_) _ _
  obtain ⟨ρ,hρR,hρw,hρxv⟩ : ∃ ρ,ρ∉R∧ρ≠w∧(ρ=x∨ρ=v):=by
    by_cases h : w=x
    · exact ⟨v,hvR,fun h'=>hxv (h ▸ h').symm,Or.inr rfl⟩
    · exact ⟨x,hxR,Ne.symm h,Or.inl rfl⟩
  have hedge : ∀ b,(b=x∨b=v)→ ρ=b∨(G ⊔ edge x v).Adj ρ b:=fun b hb=>by
    by_cases h : ρ=b
    · exact Or.inl h
    · refine Or.inr (Or.inr ?_)
      rw [edge_adj]
      refine ⟨?_,h⟩
      rcases hρxv with h1|h1 <;> rcases hb with h2|h2
      · exact absurd (h1.trans h2.symm) h
      · exact Or.inl ⟨h1,h2⟩
      · exact Or.inr ⟨h1,h2⟩
      · exact absurd (h1.trans h2.symm) h
  intro u hu u' hu'
  have hm : ∀ a,a∈Rᶜ.erase w→ a∈Finset.univ.erase w:=fun a ha =>
    Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase ha,Finset.mem_univ a⟩
  have h:=(hl w u (hm u hu) u' (hm u' hu')).proj (H:=G ⊔ edge x v) (t:=Rᶜ.erase w)
    (fun a=>if a∈R then ρ else a) (fun a _ b _ hab=>?_) (fun a ha=>?_)
  · have hu1 : u∉R:=Finset.mem_compl.mp (Finset.mem_of_mem_erase hu)
    have hu2 : u'∉R:=Finset.mem_compl.mp (Finset.mem_of_mem_erase hu')
    simp only [if_neg hu1,if_neg hu2] at h
    exact h
  · by_cases haR : a∈R <;> by_cases hbR : b∈R
    · left
      simp [haR,hbR]
    · rw [if_pos haR,if_neg hbR]
      exact hedge b ((hcl a haR b hab).resolve_left hbR)
    · rw [if_neg haR,if_pos hbR]
      exact (hedge a ((hcl b hbR a hab.symm).resolve_left haR)).imp Eq.symm fun h=>h.symm
    · rw [if_neg haR,if_neg hbR]
      exact Or.inr (Or.inl hab)
  · split_ifs with h'
    · exact Finset.mem_erase.mpr ⟨hρw,Finset.mem_compl.mpr hρR⟩
    · exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase ha,Finset.mem_compl.mpr h'⟩
end Calls
section Normalise
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
  {z : Option V} {q : ℕ}
theorem qq3 (ih : Ca0 q (Fintype.card V+G.edgeFinset.card))
    (hH : Ch0 G x y z q) (hf : ¬ Adm0 G x y q) : ¬ G.Adj x y:=by
  intro hxy
  classical
  have hlt:=qj8 (G:=G) hxy
  exact hf (qp2 (show de0 G x y≤ G from sdiff_le)
    (ih V (de0 G x y) x y z (by omega) ⟨hH.1,rooted_delEdge_iff.mpr hH.2.1,hH.2.2.1,
      fun v h1 h2 h3=>(hH.2.2.2 v h1 h2 h3).trans (qs9 h1 h2)⟩))
theorem qal7 {N : ℕ} (ih : Ca0 q N) (hq : 1≤ q) {b : V} {Cx Cy : Finset V}
    (hdeg : ∀ v,v≠x→ v≠y→ z≠some v→ q+1≤ G.degree v)
    (hxC : x∈Cx) (hyC : y∈Cy) (hbCy : b∉Cy) (hdisj : Disjoint Cx Cy)
    (hclx : ∀ c∈Cx,∀ w,G.Adj c w→ w∈Cx∨w=b)
    (hcly : ∀ c∈Cy,∀ w,G.Adj c w→ w∈Cy∨w=b) (hly : Lk0 G Cy)
    (hconn : G.Connected)
    (hrx : ∀ h₁ h₂,Rt0 (G.induce ((insert b Cx : Finset V) : Set V)) ⟨x,h₁⟩ ⟨b,h₂⟩)
    (hN : (insert b Cx).card+G.edgeFinset.card < N) {v : V} (hv : v∈Cx) (hvx : v≠x)
    (hvb : v≠b) (hvz : z≠some v) : Adm0 G x y q:=by
  have hxs : x∈insert b Cx:=Finset.mem_insert_of_mem hxC
  have hbs : b∈insert b Cx:=Finset.mem_insert_self b Cx
  have hdeg' : ∀ u∈insert b Cx,u≠x→ u≠b→ z≠some u →
      q+1≤ G.degree u∧∀ w,G.Adj u w→ w∈insert b Cx:=fun u hu hux hub huz=>by
    have huC:=(Finset.mem_insert.mp hu).resolve_left hub
    refine ⟨hdeg u hux (fun h=>Finset.disjoint_left.mp hdisj huC (h ▸ hyC)) huz,
      fun w hw=>?_⟩
    rcases hclx u huC w hw with h|h
    · exact Finset.mem_insert_of_mem h
    · exact h ▸ hbs
  have hA:=induce_call ih (insert b Cx) hxs hbs z hq (hrx hxs hbs) hN hdeg'
    ⟨v,Finset.mem_insert_of_mem hv,hvx,hvb,hvz⟩
  obtain ⟨c,hc,b',hb',hcb⟩:=ql8 hconn ⟨y,hyC⟩
    ⟨b,Finset.mem_singleton_self b⟩ (Finset.disjoint_singleton_right.mpr hbCy)
    fun c hc w hw=>(hcly c hc w hw).imp_right Finset.mem_singleton.mpr
  rw [Finset.mem_singleton.mp hb'] at hcb
  obtain ⟨p,hp⟩:=qe6 hly hc hcb.symm b (Finset.mem_insert_self _ _) y
    (Finset.mem_insert_of_mem hyC)
  refine qr4 hA p.bypass p.bypass_isPath fun a ha has=>?_
  rcases Finset.mem_insert.mp (hp a (p.support_bypass_subset_support ha)) with h|h
  · exact h
  · rcases Finset.mem_insert.mp has with h'|h'
    · exact h'
    · exact absurd h (Finset.disjoint_left.mp hdisj h')
theorem qaf4 (ih : Ca0 q (Fintype.card V+G.edgeFinset.card))
    (hH : Ch0 G x y z q) (hf : ¬ Adm0 G x y q) (h5 : 5≤ Fintype.card V) :
    Kc0 G 2:=by
  by_contra h2
  obtain ⟨b,hb⟩:=qh7 (by omega) h2
  obtain ⟨hbx,hby,Cx,Cy,hxC,hyC,hbCx,hbCy,hdisj,hcov,hclx,hcly,hlx,hly,hrx,hry⟩ :=
    qm4 hH.2.1 hb
  obtain ⟨v,hvx,hvy,hvb,hvz⟩:=qaj1 z x y b (by omega)
  have hconn:=qu9 hH.2.1
  have hyx : y∉insert b Cx:=by
    rw [Finset.mem_insert,not_or]
    exact ⟨Ne.symm hby,fun h=>Finset.disjoint_left.mp hdisj h hyC⟩
  have hxy : x∉insert b Cy:=by
    rw [Finset.mem_insert,not_or]
    exact ⟨Ne.symm hbx,fun h=>Finset.disjoint_right.mp hdisj h hxC⟩
  have h1:=card_lt_of_notMem hyx
  have h2:=card_lt_of_notMem hxy
  rcases hcov v hvb with hv|hv
  · exact hf (qal7 ih hH.1 hH.2.2.2 hxC hyC hbCy hdisj hclx hcly hly hconn
      (hrx.resolve_left fun h=>hvx (Finset.mem_singleton.mp (h ▸ hv))) (by omega) hv hvx hvb
      hvz)
  · exact hf (qg1 (qal7 ih hH.1 (fun u h1 h2 h3=>hH.2.2.2 u h2 h1 h3) hyC hxC
      hbCx hdisj.symm hcly hclx hlx hconn
      (fun h₁ h₂=>qo4
        ((hry.resolve_left fun h=>hvy (Finset.mem_singleton.mp (h ▸ hv))) h₂ h₁))
      (by omega) hv hvy hvb hvz))
end Normalise
theorem qan0 {q N : ℕ} (ih : Ca0 q N) (hq : 1≤ q) (n : ℕ) :
    ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (x e y : W),Fintype.card W≤ n→ Fintype.card W+H.edgeFinset.card < N →
      Rt0 H x e→ y≠x→ y≠e→ ¬ H.Adj x y →
      (∀ v,v≠x→ v≠y→ v≠e→ q+1≤ H.degree v) →
      (∃ v,v≠x∧v≠y∧v≠e)→ Adm0 H x y q:=by
  induction n with
  | zero =>
    intro W _ _ H _ x e y hc
    exact absurd (Fintype.card_pos_iff.mpr ⟨x⟩) (by omega)
  | succ n ihn =>
    intro W _ _ H _ x e y hc hN hR hyx hye hxy hdeg hwit
    classical
    by_cases hRy : Rt0 H x y
    · exact ih W H x y (some e) hN ⟨hq,hRy,
        hwit.imp fun v ⟨h1,h2,h3⟩=>⟨h1,h2,fun h=>h3 (Option.some.inj h).symm⟩,
        fun v h1 h2 h3=>hdeg v h1 h2 fun h=>h3 (h ▸ rfl)⟩
    obtain ⟨c,hc'⟩:=qh7 hR.2.1 fun h=>hRy ⟨hyx.symm,h⟩
    have hcH : qar6 H c:=by
      obtain ⟨u,v,hu,hv,hp⟩:=hc'
      exact ⟨u,v,hu,hv,fun p=>by simpa using hp (p.mapLe le_sup_left)⟩
    obtain ⟨hcx,hce,Cx,Ce,hxC,heC,hcCx,hcCe,hdisj,hcov,hclx,-,hlx,hle,hrx,-⟩ :=
      qm4 hR hcH
    have hsub : ∀ C : Finset W,c∉C→ C⊆Finset.univ.erase c:=fun C hC b hb =>
      Finset.mem_erase.mpr ⟨fun h=>hC (h ▸ hb),Finset.mem_univ b⟩
    have hyCe : y∉Ce:=by
      intro hy
      obtain ⟨u,v,hu,hv,hp⟩:=hc'
      have hto : ∀ a,a≠c→ Rc0 (H ⊔ edge x y) (Finset.univ.erase c) a x:=fun a ha=>by
        rcases hcov a ha with h|h
        · exact ((hlx a h x hxC).mono (hsub _ hcCx)).mono_graph le_sup_left
        · refine (((hle a h y hy).mono (hsub _ hcCe)).mono_graph le_sup_left).trans ?_
          exact Rc0.adj (hsub _ hcCe hy) (hsub _ hcCx hxC) (Or.inr (by simp [edge_adj,hyx]))
      obtain ⟨p,hp'⟩:=(hto u hu).trans (hto v hv).symm
      exact Finset.notMem_erase c _ (hp' c (hp p))
    have heCx : e∉Cx:=fun h=>Finset.disjoint_left.mp hdisj h heC
    have hes : e∉insert c Cx:=by simp [Ne.symm hce,heCx]
    have hscard:=card_lt_of_notMem hes
    have hcs : c∈insert c Cx:=Finset.mem_insert_self c Cx
    have hxs : x∈insert c Cx:=Finset.mem_insert_of_mem hxC
    have hcl : ∀ u∈insert c Cx,u≠c→ ∀ w,H.Adj u w→ w∈insert c Cx :=
      fun u hu huc w hw=>by
        rcases hclx u ((Finset.mem_insert.mp hu).resolve_left huc) w hw with h|h
        · exact Finset.mem_insert_of_mem h
        · exact h ▸ hcs
    have hdC : ∀ u∈insert c Cx,u≠c→ u≠e:=fun u hu huc h =>
      heCx (h ▸ (Finset.mem_insert.mp hu).resolve_left huc)
    have hmeas : (insert c Cx).card+H.edgeFinset.card < N:=by omega
    by_cases hyc : y=c
    · subst hyc
      obtain ⟨w,hw,hwe⟩:=exists_adj_ne hR.2 x e
      have hxw : H.Adj x w:=qr5 hw (by rintro (⟨-,h⟩|⟨h,-⟩);exacts [hwe h,hR.1 h])
      have hwy : w≠y:=fun h=>hxy (h ▸ hxw)
      have hwC : w∈Cx:=(hclx x hxC w hxw).resolve_right hwy
      have hrx':=hrx.resolve_left fun h=>H.ne_of_adj hxw
        (Finset.mem_singleton.mp (h ▸ hwC)).symm
      exact qm2 (induce_call ih (insert y Cx) hxs hcs none hq (hrx' hxs hcs) hmeas
        (fun u hu hux huy _=>⟨hdeg u hux huy (hdC u hu huy),hcl u hu huy⟩)
        ⟨w,Finset.mem_insert_of_mem hwC,(H.ne_of_adj hxw).symm,hwy,by simp⟩)
    · have hyC : y∈Cx:=(hcov y hyc).resolve_right hyCe
      have hys : y∈insert c Cx:=Finset.mem_insert_of_mem hyC
      obtain ⟨w,hw,hwc⟩:=exists_adj_ne hR.2 y c
      have hyw : H.Adj y w:=qr5 hw (by rintro (⟨h,-⟩|⟨h,-⟩);exacts [hyx h,hye h])
      have hwC : w∈Cx:=(hclx y hyC w hyw).resolve_right hwc
      have hrx':=hrx.resolve_left fun h=>hyx (Finset.mem_singleton.mp (h ▸ hyC))
      have h1 : Fintype.card ((insert c Cx : Finset W) : Set W)=(insert c Cx).card:=by
        simp
      have h2:=qh0 (G:=H)
        (H:=H.induce ((insert c Cx : Finset W) : Set W)) Subtype.val
        Subtype.val_injective fun _ _ h=>h
      have hA:=ihn _ (H.induce ((insert c Cx : Finset W) : Set W)) ⟨x,hxs⟩ ⟨c,hcs⟩ ⟨y,hys⟩
        (by omega) (by omega)
        (hrx' hxs hcs) (fun h=>hyx (congrArg Subtype.val h))
        (fun h=>hyc (congrArg Subtype.val h)) hxy
        (fun v hvx hvy hvc=>(hdeg v.1 (fun h=>hvx (Subtype.ext h))
          (fun h=>hvy (Subtype.ext h)) (hdC v.1 v.2 fun h=>hvc (Subtype.ext h))).trans
          (qo9 _ v.2 (hcl v.1 v.2 fun h=>hvc (Subtype.ext h))))
        ⟨⟨w,Finset.mem_insert_of_mem hwC⟩,
          fun h=>hxy (by
            have h' : w=x:=congrArg Subtype.val h
            rw [h'] at hyw
            exact hyw.symm),
          fun h=>H.ne_of_adj hyw (congrArg Subtype.val h).symm,
          fun h=>hwc (congrArg Subtype.val h)⟩
      exact qj2 (Embedding.induce (G:=H) _).toHom
        (Embedding.induce (G:=H) _).injective hA
section Normalise2
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
  {z : Option V} {q : ℕ}
theorem qh4 (ih : Ca0 q (Fintype.card V+G.edgeFinset.card))
    (hH : Ch0 G x y z q) (hf : ¬ Adm0 G x y q) (hK : Kc0 G 2) (hxy : ¬ G.Adj x y)
    {zv : V} (hz : z=some zv) (hzx : zv≠x) (hzy : zv≠y) : ¬ G.Adj x zv:=by
  intro hxz
  classical
  have hR : Rt0 (de0 G x zv) x zv :=
    rooted_delEdge_iff.mpr ⟨hzx.symm,qaa6 le_sup_left hK⟩
  have hlt:=qj8 (G:=G) hxz
  have hdeg : ∀ v,v≠x→ v≠y→ v≠zv→ q+1≤ (de0 G x zv).degree v :=
    fun v h1 h2 h3=>(hH.2.2.2 v h1 h2 (by rw [hz];exact fun h=>h3 (Option.some.inj h).symm)).trans
      (qs9 h1 h3)
  have hwit : ∃ v,v≠x∧v≠y∧v≠zv:=by
    obtain ⟨v,h1,h2,h3⟩:=hH.2.2.1
    exact ⟨v,h1,h2,fun h=>h3 (by rw [hz,h])⟩
  exact hf (qp2 (show de0 G x zv≤ G from sdiff_le)
    (qan0 ih hH.1 _ V (de0 G x zv) x zv y le_rfl (by omega) hR hH.2.1.1.symm
      hzy.symm (fun h=>hxy ((show de0 G x zv≤ G from sdiff_le) h)) hdeg hwit))
end Normalise2
section Routes
variable {G : SimpleGraph V} {x y : V}
theorem qar2 [Fintype V] [DecidableEq V] (hK : Kc0 G 2) (hne : x≠y)
    (hxy : ¬ G.Adj x y) {a b : V} (ha : G.Adj x a) (hb : G.Adj x b) (hab : G.Adj a b) : Adm0 G x y 2:=by
  obtain ⟨p,hp⟩:=(kConn_two_iff.mp hK).2 x y (by simp [hne.symm]) a
    (by simp [(G.ne_of_adj ha).symm])
  obtain ⟨r,hr,Q,hQs,hQS,hQp⟩ :=
    qe9 (fun t=>t=a∨t=b) p.bypass (Or.inl rfl)
  have hQ:=hQp p.bypass_isPath
  have hxQ : x∉Q.support:=fun h =>
    Finset.notMem_erase x _ (hp x (p.support_bypass_subset_support (hQs x h)))
  have hxr : G.Adj x r:=by rcases hr with h|h <;> rw [h] <;> assumption
  obtain ⟨s,hxs,hsr,hsQ⟩ : ∃ s,G.Adj x s∧G.Adj s r∧s∉Q.support:=by
    rcases hr with h|h
    · exact ⟨b,hb,by rw [h];exact hab.symm,
        fun h'=>G.ne_of_adj hab ((hQS b h' (Or.inr rfl)).trans h).symm⟩
    · exact ⟨a,ha,by rw [h];exact hab,
        fun h'=>G.ne_of_adj hab ((hQS a h' (Or.inl rfl)).trans h)⟩
  have hl:=qd2 Q fun h=>hxy (by rw [h];exact hxr)
  refine qah9 (P₁:=Walk.cons hxr Q.reverse)
    (P₂:=Walk.cons hxs (Walk.cons hsr Q.reverse)) ?_ ?_ (by simp;omega) (Or.inl (by simp))
  · exact (Walk.cons_isPath_iff _ _).mpr ⟨hQ.reverse,by simpa using hxQ⟩
  · refine (Walk.cons_isPath_iff _ _).mpr
      ⟨(Walk.cons_isPath_iff _ _).mpr ⟨hQ.reverse,by simpa using hsQ⟩,?_⟩
    simp [hxQ,G.ne_of_adj hxs]
theorem qal5 {t t' v c : V} {P : G.Walk c y} (hP : P.IsPath) (hxt : G.Adj x t)
    (hxt' : G.Adj x t') (hvt : G.Adj v t) (hvt' : G.Adj v t') (htc : G.Adj t c) (htt' : t≠t')
    (hvx : v≠x) (hout : ∀ a∈P.support,a≠x∧a≠t∧a≠t'∧a≠v) :
    Adm0 G x y 2:=by
  have hx : x∉P.support:=fun h=>(hout x h).1 rfl
  have ht : t∉P.support:=fun h=>(hout t h).2.1 rfl
  have ht' : t'∉P.support:=fun h=>(hout t' h).2.2.1 rfl
  have hv : v∉P.support:=fun h=>(hout v h).2.2.2 rfl
  have h1:=G.ne_of_adj hxt
  have h2:=G.ne_of_adj hxt'
  have h3:=G.ne_of_adj hvt
  have h4:=G.ne_of_adj hvt'
  refine qah9 (P₁:=Walk.cons hxt (Walk.cons htc P))
    (P₂:=Walk.cons hxt' (Walk.cons hvt'.symm (Walk.cons hvt (Walk.cons htc P)))) ?_ ?_
    (by simp) (Or.inr (by simp only [Walk.length_cons]))
  · simp [Walk.cons_isPath_iff,hP,hx,ht,h1]
  · simp [Walk.cons_isPath_iff,hP,hx,ht,ht',hv,h1,h2,h3,h4.symm,htt'.symm,hvx.symm]
end Routes
section Small2
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
  {z : Option V}
theorem qar8 (ih : Ca0 2 (Fintype.card V+G.edgeFinset.card)) (hH : Ch0 G x y z 2)
    (hK : Kc0 G 2) (hxy : ¬ G.Adj x y)
    (hz : ∀ zv,z=some zv→ zv≠x→ zv≠y→ ¬ G.Adj x zv) {v t₁ t₂ : V} (hvx : v≠x)
    (hvy : v≠y) (h₁ : G.Adj x t₁) (h₂ : G.Adj x t₂) (h₁₂ : t₁≠t₂) (hv₁ : G.Adj v t₁)
    (hv₂ : G.Adj v t₂) : Adm0 G x y 2:=by
  have hyt : ∀ t,G.Adj x t→ y≠t:=fun t ht h=>hxy (by rw [h];exact ht)
  have hyB : y∈({x,t₁,t₂,v} : Finset V)ᶜ:=by
    simp only [Finset.mem_compl,Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨hH.2.1.1.symm,hyt t₁ h₁,hyt t₂ h₂,hvy.symm⟩
  obtain ⟨R,hRB,hyR,hRcl,hRl⟩:=qal1 (G:=G) _ hyB
  have hnot : ∀ b,(b=x∨b=t₁∨b=t₂∨b=v)→ b∉R:=fun b hb h=>by
    have:=Finset.mem_compl.mp (hRB h)
    simp only [Finset.mem_insert,Finset.mem_singleton] at this
    exact this hb
  have hout : ∀ c∈R,∀ w,G.Adj c w→ w∈R∨w=x∨w=t₁∨w=t₂∨w=v :=
    fun c hc w hw=>by
      rcases hRcl c hc w hw with h|h
      · exact Or.inl h
      · simp only [Finset.mem_compl,not_not,Finset.mem_insert,Finset.mem_singleton] at h
        exact Or.inr h
  have hpath : ∀ c∈R,∃ P : G.Walk c y,P.IsPath∧∀ a∈P.support,a∈R:=fun c hc=>by
    obtain ⟨p,hp⟩:=hRl c hc y hyR
    exact ⟨p.bypass,p.bypass_isPath,fun a ha=>hp a (p.support_bypass_subset_support ha)⟩
  by_cases hat : ∃ c∈R,G.Adj c t₁∨G.Adj c t₂
  · obtain ⟨c,hc,hct⟩:=hat
    obtain ⟨P,hP,hPR⟩:=hpath c hc
    have hPo : ∀ a∈P.support,a≠x∧a≠t₁∧a≠t₂∧a≠v:=fun a ha =>
      ⟨fun h=>hnot a (Or.inl h) (hPR a ha),fun h=>hnot a (Or.inr (Or.inl h)) (hPR a ha),
        fun h=>hnot a (Or.inr (Or.inr (Or.inl h))) (hPR a ha),
        fun h=>hnot a (Or.inr (Or.inr (Or.inr h))) (hPR a ha)⟩
    rcases hct with h|h
    · exact qal5 hP h₁ h₂ hv₁ hv₂ h.symm h₁₂ hvx hPo
    · exact qal5 hP h₂ h₁ hv₂ hv₁ h.symm h₁₂.symm hvx fun a ha =>
        ⟨(hPo a ha).1,(hPo a ha).2.2.1,(hPo a ha).2.1,(hPo a ha).2.2.2⟩
  replace hat : ∀ c∈R,¬ G.Adj c t₁∧¬ G.Adj c t₂:=fun c hc =>
    not_or.mp fun h=>hat ⟨c,hc,h⟩
  have hcl : ∀ c∈R,∀ w,G.Adj c w→ w∈R∨w=x∨w=v:=fun c hc w hw=>by
    rcases hout c hc w hw with h|h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd (h ▸ hw) (hat c hc).1
    · exact absurd (h ▸ hw) (hat c hc).2
    · exact Or.inr (Or.inr h)
  have hxR:=hnot x (Or.inl rfl)
  have hvR:=hnot v (Or.inr (Or.inr (Or.inr rfl)))
  have ht₁R:=hnot t₁ (Or.inr (Or.inl rfl))
  have hc3 : 2 < Rᶜ.card:=Finset.two_lt_card_iff.mpr ⟨x,v,t₁,Finset.mem_compl.mpr hxR,
    Finset.mem_compl.mpr hvR,Finset.mem_compl.mpr ht₁R,hvx.symm,G.ne_of_adj h₁,
    G.ne_of_adj hv₁⟩
  have hRc : Rᶜ.card < Fintype.card V:=card_lt_of_notMem (Finset.notMem_compl.mpr hyR)
  have hA:=induce_call ih Rᶜ (Finset.mem_compl.mpr hxR) (Finset.mem_compl.mpr hvR) z
    (by norm_num) (qq1 hK hvx.symm hxR hvR hcl hc3) (by omega)
    (fun u hu hux huv huz=>⟨hH.2.2.2 u hux (fun h=>Finset.mem_compl.mp hu (h ▸ hyR)) huz,
      fun w hw=>Finset.mem_compl.mpr fun hwR=>by
        rcases hcl w hwR u hw.symm with h|h|h
        · exact Finset.mem_compl.mp hu h
        · exact hux h
        · exact huv h⟩)
    ⟨t₁,Finset.mem_compl.mpr ht₁R,(G.ne_of_adj h₁).symm,(G.ne_of_adj hv₁).symm,
      fun h=>hz t₁ h (G.ne_of_adj h₁).symm (hyt t₁ h₁).symm h₁⟩
  obtain ⟨c,hc,d,hdR,hdx,hcd⟩ :=
    qr3 hK hyR ht₁R hH.2.1.1.symm (G.ne_of_adj h₁).symm
  have hdv : d=v:=((hcl c hc d hcd).resolve_left hdR).resolve_left hdx
  rw [hdv] at hcd
  obtain ⟨P,hP,hPR⟩:=hpath c hc
  refine qr4 hA (Walk.cons hcd.symm P)
    ((Walk.cons_isPath_iff _ _).mpr ⟨hP,fun h=>hvR (hPR v h)⟩) fun a ha has=>?_
  rw [Walk.support_cons,List.mem_cons] at ha
  rcases ha with h|h
  · exact h
  · exact absurd (hPR a h) (Finset.mem_compl.mp has)
theorem qaq0 (hH : Ch0 G x y z 2) (h4 : Fintype.card V=4) : Adm0 G x y 2:=by
  obtain ⟨-,⟨hne,hK⟩,⟨u,hux,huy,huz⟩,hdeg⟩:=hH
  have hall : ∀ w,w≠u→ G.Adj u w:=by
    have he : G.neighborFinset u=Finset.univ.erase u:=Finset.eq_of_subset_of_card_le
      (fun w hw=>Finset.mem_erase.mpr
        ⟨(G.ne_of_adj ((mem_neighborFinset _ _ _).mp hw)).symm,Finset.mem_univ w⟩)
      (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u),Finset.card_univ,h4,
          card_neighborFinset_eq_degree]
        have:=hdeg u hux huy huz
        omega)
    intro w hw
    rw [← mem_neighborFinset,he]
    exact Finset.mem_erase.mpr ⟨hw,Finset.mem_univ w⟩
  obtain ⟨v,-,hv⟩:=Finset.exists_mem_notMem_of_card_lt_card (s:={x,y,u})
    (t:=Finset.univ) (by rw [Finset.card_univ,h4];exact Finset.card_le_three.trans_lt (by norm_num))
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hv
  obtain ⟨hvx,hvy,hvu⟩:=hv
  have huniv : ∀ w,w=x∨w=y∨w=u∨w=v:=by
    have h : ({x,y,u,v} : Finset V)=Finset.univ:=Finset.eq_univ_of_card _ (by
      rw [h4,Finset.card_insert_of_notMem (by simp [hne,Ne.symm hux,Ne.symm hvx]),
        Finset.card_insert_of_notMem (by simp [Ne.symm huy,Ne.symm hvy]),
        Finset.card_pair (Ne.symm hvu)])
    intro w
    have hw:=Finset.mem_univ w
    rw [← h] at hw
    simpa using hw
  obtain ⟨w,hw,hwu⟩:=exists_adj_ne hK v u
  have hvw : G.Adj v w:=qr5 hw (by rintro (⟨h,-⟩|⟨h,-⟩);exacts [hvx h,hvy h])
  have hxu : G.Adj x u:=(hall x (Ne.symm hux)).symm
  have huy' : G.Adj u y:=hall y (Ne.symm huy)
  have huv : G.Adj u v:=hall v hvu
  have hP₁ : (Walk.cons hxu (Walk.cons huy' Walk.nil)).IsPath:=by
    simp [Walk.cons_isPath_iff,hne,Ne.symm hux,huy]
  rcases huniv w with h|h|h|h
  · rw [h] at hvw
    refine qah9 hP₁ (P₂:=Walk.cons hvw.symm (Walk.cons huv.symm (Walk.cons huy' Walk.nil)))
      ?_ (by simp) (Or.inl (by simp))
    simp [Walk.cons_isPath_iff,hne,Ne.symm hux,huy,hvy,hvu,Ne.symm hvx]
  · rw [h] at hvw
    refine qah9 hP₁ (P₂:=Walk.cons hxu (Walk.cons huv (Walk.cons hvw Walk.nil)))
      ?_ (by simp) (Or.inl (by simp))
    simp [Walk.cons_isPath_iff,hne,Ne.symm hux,huy,hvy,Ne.symm hvu,Ne.symm hvx]
  · exact absurd h hwu
  · exact absurd (h ▸ hvw) (G.irrefl)
theorem qao7 (ih : Ca0 2 (Fintype.card V+G.edgeFinset.card)) (hH : Ch0 G x y z 2)
    (hf : ¬ Adm0 G x y 2) (hK : Kc0 G 2) (hxy : ¬ G.Adj x y)
    (hz : ∀ zv,z=some zv→ zv≠x→ zv≠y→ ¬ G.Adj x zv∧¬ G.Adj y zv)
    (hdxy : G.degree x≤ G.degree y) : False:=by
  have hne : x≠y:=hH.2.1.1
  have hdeg3:=hH.2.2.2
  have htri : ∀ a b,G.Adj x a→ G.Adj x b→ ¬ G.Adj a b:=fun a b ha hb hab =>
    hf (qar2 hK hne hxy ha hb hab)
  have hsq : ∀ v t₁ t₂,v≠x→ v≠y→ G.Adj x t₁→ G.Adj x t₂→ G.Adj v t₁→ G.Adj v t₂ →
      t₁=t₂:=fun v t₁ t₂ hvx hvy h₁ h₂ hv₁ hv₂=>by
    by_contra h₁₂
    exact hf (qar8 ih hH hK hxy (fun zv h h' h''=>(hz zv h h' h'').1) hvx hvy h₁ h₂ h₁₂
      hv₁ hv₂)
  obtain ⟨T,hT⟩ : ∃ T : Finset V,T=G.neighborFinset x:=⟨_,rfl⟩
  have hmT : ∀ t,t∈T↔G.Adj x t:=fun t=>by rw [hT,mem_neighborFinset]
  have hTc : T.card=G.degree x:=by rw [hT,card_neighborFinset_eq_degree]
  have hT2 : 2≤ T.card:=by rw [hTc];exact qe8 hK x
  have hxT : x∉T:=fun h=>G.irrefl ((hmT x).mp h)
  have hyT : y∉T:=fun h=>hxy ((hmT y).mp h)
  have hTne : ∀ t∈T,t≠x∧t≠y:=fun t ht =>
    ⟨fun h=>hxT (h ▸ ht),fun h=>hyT (h ▸ ht)⟩
  have hzT : ∀ t∈T,z≠some t:=fun t ht h =>
    (hz t h (hTne t ht).1 (hTne t ht).2).1 ((hmT t).mp ht)
  have hcardT : (insert x T).card=T.card+1:=Finset.card_insert_of_notMem hxT
  have hle:=Finset.card_le_univ (insert x T)
  have hyB : y∈(insert x T)ᶜ:=by
    rw [Finset.mem_compl,Finset.mem_insert,not_or]
    exact ⟨hne.symm,hyT⟩
  obtain ⟨C,hCB,hyC,hCcl,hCl⟩:=qal1 (G:=G) _ hyB
  have hCx : ∀ c∈C,c≠x∧c∉T:=fun c hc=>by
    have:=Finset.mem_compl.mp (hCB hc)
    rw [Finset.mem_insert,not_or] at this
    exact this
  have hCout : ∀ c∈C,∀ w,G.Adj c w→ w∈C∨w∈T:=fun c hc w hw=>by
    rcases hCcl c hc w hw with h|h
    · exact Or.inl h
    · rw [Finset.mem_compl,not_not,Finset.mem_insert] at h
      rcases h with h|h
      · exact absurd ((hmT c).mpr (h ▸ hw).symm) (hCx c hc).2
      · exact Or.inr h
  by_cases hCy : C={y}
  ·
    have hNy : ∀ w,G.Adj y w→ w∈T:=fun w hw=>(hCout y hyC w hw).resolve_left fun h=>by
      rw [hCy,Finset.mem_singleton] at h
      exact G.ne_of_adj hw h.symm
    have hNeq : G.neighborFinset y=T:=Finset.eq_of_subset_of_card_le
      (fun w hw=>hNy w ((mem_neighborFinset _ _ _).mp hw))
      (by rw [hTc,card_neighborFinset_eq_degree];exact hdxy)
    have hTy : ∀ t∈T,G.Adj y t:=fun t ht=>(mem_neighborFinset _ _ _).mp (hNeq ▸ ht)
    obtain ⟨t₀,ht₀⟩ : T.Nonempty:=Finset.card_pos.mp (by omega)
    obtain ⟨u₀,hu₀,hu₀n⟩:=Finset.exists_mem_notMem_of_card_lt_card (s:={x,y})
      (t:=G.neighborFinset t₀) (by
        rw [card_neighborFinset_eq_degree]
        have:=hdeg3 t₀ (hTne t₀ ht₀).1 (hTne t₀ ht₀).2 (hzT t₀ ht₀)
        exact Finset.card_le_two.trans_lt (by omega))
    rw [mem_neighborFinset] at hu₀
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hu₀n
    have hu₀T : u₀∉T:=fun h=>htri t₀ u₀ ((hmT _).mp ht₀) ((hmT _).mp h) hu₀
    obtain ⟨U,hU⟩ : ∃ U : Finset V,U=(insert y (insert x T))ᶜ:=⟨_,rfl⟩
    have hmU : ∀ w,w∈U↔w≠y∧w≠x∧w∉T:=fun w=>by
      rw [hU,Finset.mem_compl,Finset.mem_insert,Finset.mem_insert,not_or,not_or]
    have hu₀U : u₀∈U:=(hmU u₀).mpr ⟨hu₀n.2,hu₀n.1,hu₀T⟩
    have hUT : ∀ w∈U,∀ t,G.Adj w t→ t∈U∨t∈T:=fun w hw t hwt=>by
      by_cases htU : t∈U
      · exact Or.inl htU
      · right
        rw [hmU] at htU hw
        by_contra htT
        by_cases hty : t=y
        · exact hw.2.2 (hNy w (hty ▸ hwt).symm)
        · by_cases htx : t=x
          · exact hw.2.2 ((hmT w).mpr (htx ▸ hwt).symm)
          · exact htU ⟨hty,htx,htT⟩
    obtain ⟨u₁,hu₁U,hu₁z⟩ : ∃ u∈U,z≠some u:=by
      by_contra hno'
      have hno : ∀ u∈U,z=some u:=fun u hu=>by_contra fun h=>hno' ⟨u,hu,h⟩
      have hz₀:=hno u₀ hu₀U
      have hin : ∀ w,G.Adj u₀ w→ w∈T:=fun w hw=>by
        rcases hUT u₀ hu₀U w hw with h|h
        · exact absurd (Option.some.inj ((hno w h).symm.trans hz₀)) (G.ne_of_adj hw).symm
        · exact h
      obtain ⟨w₁,hw₁,w₂,hw₂,h12⟩:=Finset.one_lt_card.mp (by
        rw [card_neighborFinset_eq_degree]
        have:=qe8 hK u₀
        omega : 1 < (G.neighborFinset u₀).card)
      rw [mem_neighborFinset] at hw₁ hw₂
      exact h12 (hsq u₀ w₁ w₂ ((hmU u₀).mp hu₀U).2.1 ((hmU u₀).mp hu₀U).1
        ((hmT _).mp (hin w₁ hw₁)) ((hmT _).mp (hin w₂ hw₂)) hw₁ hw₂)
    obtain ⟨D,hDU,hu₁D,hDcl,hDl⟩:=qal1 (G:=G) U hu₁U
    have hDn : ∀ d∈D,d≠y∧d≠x∧d∉T:=fun d hd=>(hmU d).mp (hDU hd)
    have hDout : ∀ d∈D,∀ w,G.Adj d w→ w∈D∨w∈T:=fun d hd w hw=>by
      rcases hDcl d hd w hw with h|h
      · exact Or.inl h
      · exact Or.inr ((hUT d (hDU hd) w hw).resolve_left h)
    have hxD : x∉D:=fun h=>(hDn x h).2.1 rfl
    have hyD : y∉D:=fun h=>(hDn y h).1 rfl
    obtain ⟨c,hc,t,htD,-,hct⟩:=qr3 hK hu₁D hyD (hDn u₁ hu₁D).2.1 hne.symm
    have htT : t∈T:=(hDout c hc t hct).resolve_left htD
    have hcardU : D.card+2 < Fintype.card V:=by
      have h1 : D.card≤ U.card:=Finset.card_le_card hDU
      have h2 : U.card=Fintype.card V - (insert y (insert x T)).card:=by
        rw [hU,Finset.card_compl]
      have h3 : (insert y (insert x T)).card=T.card+2:=by
        rw [Finset.card_insert_of_notMem (by rw [Finset.mem_insert,not_or];exact ⟨hne.symm,hyT⟩),
          hcardT]
      have h4:=Finset.card_le_univ (insert y (insert x T))
      omega
    obtain ⟨a,d,ha,hd,hP⟩:=qae0 ih (insert t D) (T.erase t)
      (Finset.mem_insert_self t D) z (by norm_num)
      (fun k hk hkA=>by
        rcases Finset.mem_insert.mp hkA with h|h
        · exact Finset.ne_of_mem_erase hk h
        · exact (hDn k h).2.2 (Finset.mem_of_mem_erase hk))
      (qe6 hDl hc hct.symm)
      (by rw [Finset.card_insert_of_notMem htD];have:=Finset.card_pos.mpr ⟨u₁,hu₁D⟩;omega)
      (fun w hw R hRs ⟨r,hr⟩ hRcl=>by
        by_cases htR : t∈R
        · exact ⟨t,htR,Or.inl rfl⟩
        have hRD : ∀ a∈R,a∈D:=fun a ha=>by
          rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase (hRs ha)) with h|h
          · exact absurd (h ▸ ha) htR
          · exact h
        have hxw : x≠w:=fun h=>by
          rcases Finset.mem_insert.mp (h ▸ hw) with h'|h'
          · exact hxT (h' ▸ htT)
          · exact hxD h'
        obtain ⟨c₁,hc₁,d₁,hd₁R,hd₁w,hcd₁⟩:=qr3 hK hr (u:=x)
          (fun h=>hxD (hRD x h)) (Finset.ne_of_mem_erase (hRs hr)) hxw
        refine ⟨c₁,hc₁,Or.inr ⟨d₁,?_,hcd₁⟩⟩
        rcases hDout c₁ (hRD c₁ hc₁) d₁ hcd₁ with h|h
        · exact absurd (hRcl c₁ hc₁ d₁ (Finset.mem_erase.mpr ⟨hd₁w,Finset.mem_insert_of_mem h⟩)
            hcd₁) hd₁R
        · refine Finset.mem_erase.mpr ⟨fun h'=>hd₁R (hRcl c₁ hc₁ d₁
            (Finset.mem_erase.mpr ⟨hd₁w,h' ▸ Finset.mem_insert_self t D⟩) hcd₁),h⟩)
      (by rw [Finset.card_insert_of_notMem htD];omega)
      (fun u hu hut huz=>by
        have huD:=(Finset.mem_insert.mp hu).resolve_left hut
        refine ⟨hdeg3 u (hDn u huD).2.1 (hDn u huD).1 huz,fun w hw=>?_,
          fun k₁ hk₁ k₂ hk₂ h₁ h₂=>hsq u k₁ k₂ (hDn u huD).2.1 (hDn u huD).1
            ((hmT _).mp (Finset.mem_of_mem_erase hk₁)) ((hmT _).mp (Finset.mem_of_mem_erase hk₂))
            h₁ h₂⟩
        rcases hDout u huD w hw with h|h
        · exact Or.inl (Finset.mem_insert_of_mem h)
        · by_cases hwt : w=t
          · exact Or.inl (hwt ▸ Finset.mem_insert_self t D)
          · exact Or.inr (Finset.mem_erase.mpr ⟨hwt,h⟩))
      ⟨u₁,Finset.mem_insert_of_mem hu₁D,fun h=>htD (h ▸ hu₁D),hu₁z⟩
    refine hf ⟨a+2,d,by omega,hd,fun i=>?_⟩
    obtain ⟨k,hk,p,hp,hl,hs⟩:=hP i
    have hkT:=Finset.mem_of_mem_erase hk
    have hnot : ∀ b,b=x∨b=y→ b∉p.support:=fun b hb h=>by
      rw [← Walk.cons_tail_support,List.mem_cons] at h
      have hbT : b∉T:=by rcases hb with rfl|rfl <;> assumption
      rcases h with h|h
      · exact hbT (h ▸ hkT)
      · rcases Finset.mem_insert.mp (hs b h) with h'|h'
        · exact hbT (h' ▸ htT)
        · rcases hb with rfl|rfl
          exacts [hxD h',hyD h']
    have hxp : x∉(p.concat (hTy t htT).symm).support:=by
      rw [Walk.support_concat,List.mem_append,List.mem_singleton,not_or]
      exact ⟨hnot x (Or.inl rfl),hne⟩
    exact ⟨Walk.cons ((hmT k).mp hkT) (p.concat (hTy t htT).symm),
      (Walk.cons_isPath_iff _ _).mpr ⟨hp.concat (hnot y (Or.inr rfl)) _,hxp⟩,
      by rw [Walk.length_cons,Walk.length_concat,hl];ring⟩
  obtain ⟨c₀,hc₀,hc₀y⟩ : ∃ c∈C,c≠y:=by
    by_contra hno'
    have hno : ∀ c∈C,c=y:=fun c hc=>by_contra fun h=>hno' ⟨c,hc,h⟩
    exact hCy (Finset.eq_singleton_iff_unique_mem.mpr ⟨hyC,hno⟩)
  obtain ⟨c,hc,hyc⟩:=adj_of_linked hCl hyC hc₀ hc₀y
  have hCc : C.card≤ (insert x T)ᶜ.card:=Finset.card_le_card hCB
  rw [Finset.card_compl] at hCc
  obtain ⟨a,d,ha,hd,hP⟩:=qae0 ih C T hyC z (by norm_num)
    (fun k hk hkC=>(hCx k hkC).2 hk) hCl
    (Finset.one_lt_card.mpr ⟨y,hyC,c,hc,G.ne_of_adj hyc⟩)
    (fun w hw R hRs ⟨r,hr⟩ hRcl=>by
      obtain ⟨c',hc',d',hdR,hdw,hcd⟩:=qr3 hK hr (u:=x)
        (fun h=>(hCx x (Finset.mem_of_mem_erase (hRs h))).1 rfl)
        (Finset.ne_of_mem_erase (hRs hr)) (hCx w hw).1.symm
      refine ⟨c',hc',Or.inr ⟨d',?_,hcd⟩⟩
      rcases hCout c' (Finset.mem_of_mem_erase (hRs hc')) d' hcd with h|h
      · exact absurd (hRcl c' hc' d' (Finset.mem_erase.mpr ⟨hdw,h⟩) hcd) hdR
      · exact h)
    (by omega)
    (fun u hu huy huz=>⟨hdeg3 u (hCx u hu).1 huy huz,hCout u hu,
      fun k₁ hk₁ k₂ hk₂ h₁ h₂=>hsq u k₁ k₂ (hCx u hu).1 huy ((hmT _).mp hk₁)
        ((hmT _).mp hk₂) h₁ h₂⟩)
    ⟨c,hc,(G.ne_of_adj hyc).symm,fun h=>(hz c h (hCx c hc).1 (G.ne_of_adj hyc).symm).2 hyc⟩
  refine hf ⟨a+1,d,by omega,hd,fun i=>?_⟩
  obtain ⟨k,hk,p,hp,hl,hs⟩:=hP i
  have hxp : x∉p.support:=by
    rw [← Walk.cons_tail_support,List.mem_cons,not_or]
    exact ⟨fun h=>hxT (h ▸ hk),fun h=>(hCx x (hs x h)).1 rfl⟩
  exact ⟨Walk.cons ((hmT k).mp hk) p,(Walk.cons_isPath_iff _ _).mpr ⟨hp,hxp⟩,
    by rw [Walk.length_cons,hl];ring⟩
end Small2
theorem qap7 : ∀ N,Ca0 2 N:=by
  intro N
  induction N with
  | zero =>
    intro V _ _ G _ x y z h
    exact absurd h (Nat.not_lt_zero _)
  | succ n ihn =>
    intro V _ _ G _ x y z hlt hH
    have ih : Ca0 2 (Fintype.card V+G.edgeFinset.card):=ihn.mono (by omega)
    by_contra hf
    obtain ⟨u,hux,huy,huz⟩:=hH.2.2.1
    have h4 : 4≤ Fintype.card V:=by
      have:=hH.2.2.2 u hux huy huz
      have:=G.degree_lt_card_verts u
      omega
    rcases Nat.lt_or_ge (Fintype.card V) 5 with h5|h5
    · exact hf (qaq0 hH (by omega))
    have hxy:=qq3 ih hH hf
    have hK:=qaf4 ih hH hf h5
    have hH':=qu8 hH
    have hf' : ¬ Adm0 G y x 2:=fun h=>hf (qg1 h)
    have hxz : ∀ zv,z=some zv→ zv≠x→ zv≠y→ ¬ G.Adj x zv :=
      fun zv h1 h2 h3=>qh4 ih hH hf hK hxy h1 h2 h3
    have hyz : ∀ zv,z=some zv→ zv≠x→ zv≠y→ ¬ G.Adj y zv :=
      fun zv h1 h2 h3=>qh4 ih hH' hf' hK (fun h=>hxy h.symm) h1 h3 h2
    rcases le_total (G.degree x) (G.degree y) with hd|hd
    · exact qao7 ih hH hf hK hxy (fun zv h1 h2 h3=>⟨hxz zv h1 h2 h3,hyz zv h1 h2 h3⟩) hd
    · exact qao7 ih hH' hf' hK (fun h=>hxy h.symm)
        (fun zv h1 h2 h3=>⟨hyz zv h1 h3 h2,hxz zv h1 h3 h2⟩) hd
end Cb
section Exported
open Cb
variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
  {z : Option V} {q : ℕ}
theorem qas0 (h : Ch0 G x y z 2) : Adm0 G x y 2 :=
  qap7 _ V G x y z (Nat.lt_succ_self _) h
end Exported
end DeanK5
end M8


namespace Chain64
open SimpleGraph
open scoped Classical

private theorem pairOnSide {V : Type} (J : SimpleGraph V) (w : V) (conn : J.Connected)
    (safe : ∀ ⦃u v⦄, J.Adj u v → ¬ J.IsBridge s(u,v))
    (T : Set {u : V // u ≠ w}) (hn : T.Nonempty)
    (closed : ∀ u ∈ T, ∀ v ∉ T, ¬ J.Adj u.val v.val) :
    ∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ J.Adj w u.val ∧ J.Adj w v.val := by
  let S : Set V := Subtype.val '' T
  have sw : w ∉ S := by
    rintro ⟨v,_,e⟩
    exact v.property e
  have exitsOnly (u : {u : V // u ≠ w}) (hu : u ∈ T) (v : V) (hv : v ∉ S)
      (uv : J.Adj u v) : v = w := by
    by_contra h
    exact closed u hu ⟨v,h⟩ (fun ht => hv ⟨_,ht,rfl⟩) uv
  obtain ⟨u,⟨i,hi,rfl⟩,v,hv,iv,_⟩ := crossing J conn safe S (hn.image _) ⟨w,sw⟩ w w
  have head_eq : v = w := exitsOnly i hi v hv iv
  subst v
  obtain ⟨u,⟨j,hj,rfl⟩,v,hv,jv,distinct⟩ :=
    crossing J conn safe S (hn.image _) ⟨w,sw⟩ i.val w
  have head_eq : v = w := exitsOnly j hj v hv jv
  subst v
  exact ⟨i,hi,j,hj,fun eq => distinct (by rw [eq]),iv.symm,jv.symm⟩

theorem deleteConnectedOfSubcubic {V : Type} [Fintype V] (J : SimpleGraph V)
    [DecidableRel J.Adj] (w other : V) (different : other ≠ w)
    (subcubic : J.degree w ≤ 3) (conn : J.Connected)
    (safe : ∀ ⦃u v⦄, J.Adj u v → ¬ J.IsBridge s(u,v)) :
    (J.induce {u : V | u ≠ w}).Connected := by
  classical
  apply connectedOfCross ⟨other,different⟩
  intro T hT hU
  by_contra! closed
  obtain ⟨i,hi,j,hj,ij,wi,wj⟩ := pairOnSide J w conn safe T hT closed
  obtain ⟨k,hk,l,hl,kl,wk,wl⟩ := pairOnSide J w conn safe Tᶜ hU (by
    intro u hu v hv adj
    exact closed v (by simpa using hv) u hu adj.symm)
  have cross (x y : {u : V // u ≠ w}) (hx : x ∈ T) (hy : y ∈ Tᶜ) : x.val ≠ y.val :=
    fun eq => hy ((Subtype.ext eq : x = y) ▸ hx)
  have subset : ({i.val,j.val,k.val,l.val} : Finset V) ⊆ J.neighborFinset w := by
    simp [wi,wj,wk,wl,Finset.insert_subset_iff]
  have card := Finset.card_le_card subset
  have ij' : i.val ≠ j.val := fun h => ij (Subtype.ext h)
  have kl' : k.val ≠ l.val := fun h => kl (Subtype.ext h)
  simpa [Finset.card_insert_of_notMem,ij',kl',cross _ _ hi hk,cross _ _ hi hl,
    cross _ _ hj hk,cross _ _ hj hl,J.card_neighborFinset_eq_degree] using
      card.trans subcubic

theorem pairLengths {V : Type} [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj]
    (a b : V) (ne : a ≠ b) (da : J.degree a = 2) (db : J.degree b = 2)
    (rest : ∀ v, v ≠ a → v ≠ b → J.degree v = 3) (conn : J.Connected)
    (safe : ∀ ⦃u v⦄, J.Adj u v → ¬ J.IsBridge s(u,v)) :
    ∃ l d, (d = 1 ∨ d = 2) ∧ (∃ p : J.Walk a b, p.IsPath ∧ p.length = l) ∧
      (∃ p : J.Walk a b, p.IsPath ∧ p.length = l+d) := by
  classical
  have card : 2 < Fintype.card V := da ▸ J.degree_lt_card_verts a
  obtain ⟨z,za,zb⟩ := DeanK5.qf8 card a b
  have K : DeanK5.Kc0 (J ⊔ edge a b) 2 := by
    refine DeanK5.kConn_two_iff.mpr ⟨card, fun w => DeanK5.Lk0.mono_graph le_sup_left ?_⟩
    obtain ⟨u,uw,_⟩ := DeanK5.qf8 card w w
    have dw : J.degree w ≤ 3 := by
      by_cases h : w = a
      · exact h ▸ (da ▸ (by decide : 2 ≤ 3))
      by_cases h' : w = b
      · exact h' ▸ (db ▸ (by decide : 2 ≤ 3))
      exact (rest w h h').le
    apply DeanK5.qg3
    have eq : ((Finset.univ.erase w : Finset V) : Set V) = {u : V | u ≠ w} := by ext u; simp
    rw [eq]
    exact deleteConnectedOfSubcubic J w u uw dw conn safe
  have good : DeanK5.Ch0 J a b none 2 :=
    ⟨by decide, ⟨ne,K⟩, ⟨z,za,zb,by simp⟩, fun v hx hy _ => (rest v hx hy).ge⟩
  obtain ⟨l,d,_,hd,p⟩ := DeanK5.qas0 good
  refine ⟨l,d,hd,?_,?_⟩
  · simpa using p 0
  · simpa using p 1

end Chain64


namespace Chain64
open SimpleGraph
open scoped Classical BigOperators

theorem decompose {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (conn : G.Connected) (safe : ∀ ⦃u v⦄, G.Adj u v → ¬ G.IsBridge s(u,v))
    (avoid : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k)
    (W : Set V) (a b d e : V) (P : Ports G W a b d e) (cub : ∀ u ∈ W, G.degree u = 3) :
    Network G W a b := by
  classical
  by_cases bridge : ∃ u v : W, (G.induce W).Adj u v ∧ (G.induce W).IsBridge s(u,v)
  · obtain ⟨x,y,xy,br⟩ := bridge
    obtain ⟨A,B,u,v,hA,hB,dis,uv,l,r⟩ := P.partition conn safe xy br
    have smallA : A.ncard < W.ncard := Set.ncard_lt_ncard ⟨hA,fun H => l.eout (H (hB r.ain))⟩
    have smallB : B.ncard < W.ncard := Set.ncard_lt_ncard ⟨hB,fun H => r.dout (H (hA l.bin))⟩
    exact joinNetwork hA hB dis uv
      (decompose G conn @safe avoid A a u d v l (fun i h => cub i (hA h)))
      (decompose G conn @safe avoid B v b u e r (fun i h => cub i (hB h)))
  · exact singleNetwork P (P.ne cub conn safe) cub (P.networkConnected conn safe)
      (fun {_ _} h br => bridge ⟨_,_,h,br⟩) avoid (fun _ _ g _ => pairLengths g)
termination_by W.ncard

theorem finNetwork {V : Type} {G : SimpleGraph V} {W : Set V} {a b : V}
    (net : Network G W a b) :
    ∃ t > 0, ∃ F : Fin t → Block, (∀ i, (F i).Good) ∧
    ∀ l : Fin t → ℕ, (∀ i, (F i).PathLen (l i)) →
      ∃ p : G.Walk a b, p.IsPath ∧ (∀ v ∈ p.support, v ∈ W) ∧
        p.length + 1 = t + ∑ i, l i := by
  classical
  obtain ⟨I,fI,i0,F,good,glue⟩ := net
  let f := Fintype.equivFin I
  refine ⟨Fintype.card I,Fintype.card_pos,fun j => F (f.symm j),fun j => good _,?_⟩
  intro l h
  have H (i : I) : (F i).PathLen (l (f i)) := by simpa only [Equiv.symm_apply_apply] using h (f i)
  obtain ⟨p,hp,sup,len⟩ := glue _ H
  exact ⟨p,hp,sup,by simpa only [Equiv.sum_comp] using len⟩
end Chain64

open SimpleGraph Chain64
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R2.H1 := by
  intro V G _ _ conn r dr cub safe
  classical
  by_cases hit : ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k
  · exact Or.inl hit
  right
  obtain ⟨a,b,ab,N⟩ := Finset.card_eq_two.mp ((G.card_neighborFinset_eq_degree r).trans dr)
  have nbr (u : V) : G.Adj r u ↔ u=a ∨ u=b := by rw [← G.mem_neighborFinset,N]; simp
  have ra := (nbr a).2 (Or.inl rfl)
  have rb := (nbr b).2 (Or.inr rfl)
  let W : Set V := {v | v ≠ r}
  have bd : Ports G W a b r r := by
    refine ⟨ra.ne.symm,rb.ne.symm,fun h => h rfl,fun h => h rfl,ra.symm,rb.symm,fun h => (ab h).elim,?_⟩
    intro u hu v hv uv
    have vr : v = r := by by_contra h; exact hv h
    subst v
    exact ((nbr u).1 uv.symm).imp (fun h => ⟨h,rfl⟩) (fun h => ⟨h,rfl⟩)
  obtain ⟨t,ht,F,good,glue⟩ := finNetwork (decompose G conn @safe hit W a b r r bd (fun u h => cub u h))
  refine ⟨t,ht,fun i => (F i).n,fun i => (F i).graph,fun i x y => Classical.propDecidable _,
    fun i => (F i).a, fun i => (F i).b,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨hc,hs,ne,d1,d2,other,_⟩ := good i
    exact ⟨hc,@hs,ne,d1,d2,other⟩
  · rintro ⟨i,k,v,c,hk,hc,hl⟩
    exact (good i).2.2.2.2.2.2.1 ⟨k,v,c,hk,hc,hl⟩
  · intro q j odd bound hj
    obtain ⟨l,paths,eq⟩ := blockResidues F good q j odd (by simpa using bound) hj
    choose p hp plen using paths
    exact ⟨p,hp,by simpa only [plen,Fintype.card_fin] using eq⟩
  · intro p hp
    obtain ⟨s,hs,sup,len⟩ := glue (fun i => (p i).length) (fun i => ⟨p i,hp i,rfl⟩)
    obtain ⟨c,hc,hl⟩ := closePath ra rb s hs (fun h => sup r h rfl) ab
    exact ⟨c,hc,by omega⟩
