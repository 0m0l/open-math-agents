import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H2_R3

/-! Suppress a degree-two root in a bridgeless near-cubic graph and lift paths from the resulting marked edge. -/

namespace W405
open SimpleGraph
open scoped Classical

def Dyadic {U : Type} (F : SimpleGraph U) : Prop :=
  ∃ (k : ℕ) (v : U) (c : F.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def Lift {V U : Type} (G : SimpleGraph V) (r : V) (F : SimpleGraph U) (x y : U) : Prop :=
  (∀ p : F.Walk x y, p.IsPath → ∃ c : G.Walk r r, c.IsCycle ∧ c.length = p.length + 2) ∨
  (∀ p : F.Walk x y, p.IsPath → ∀ j : ℕ, (j = 3 ∨ j = 4) →
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = p.length + j)

def Marked {V : Type} [Fintype V] (G : SimpleGraph V) (r : V) : Prop :=
  ∃ (n : ℕ) (_ : n < Fintype.card V) (H : SimpleGraph (Fin n))
    (_ : DecidableRel H.Adj) (u v : Fin n) (_ : H.Adj u v),
    H.Connected ∧ (∀ w, H.degree w = 3) ∧
    (∀ ⦃x y⦄, H.Adj x y → ¬ H.IsBridge s(x,y)) ∧
    let J := H.deleteEdges {s(u,v)}
    ¬ Dyadic J ∧ Lift G r J u v

end W405

namespace W405
open SimpleGraph
open scoped Classical

private def withMark {U : Type} (F : SimpleGraph U) (x y : U) : SimpleGraph U :=
  F ⊔ SimpleGraph.edge x y

private theorem markedAdjacent {U : Type} (F : SimpleGraph U) {x y u v : U} (xy : x ≠ y) :
    (withMark F x y).Adj u v ↔ F.Adj u v ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  change F.Adj u v ∨ (SimpleGraph.edge x y).Adj u v ↔ _
  rw [edge_adj]
  grind

private theorem deleteMark {U : Type} (F : SimpleGraph U) {x y : U} (missing : ¬ F.Adj x y) :
    (withMark F x y).deleteEdges {s(x,y)} = F := by
  have unchanged : F.deleteEdges {s(x,y)} = F := by
    apply deleteEdges_eq_self.mpr
    simpa using missing
  simp [withMark, unchanged]

private theorem degreeMarked {U : Type} [Fintype U] (F : SimpleGraph U) [DecidableRel F.Adj]
    (x y : U) (xy : x ≠ y) (missing : ¬ F.Adj x y)
    (dx : F.degree x = 2) (dy : F.degree y = 2)
    (interior : ∀ v, v ≠ x → v ≠ y → F.degree v = 3) :
    ∀ v, (withMark F x y).degree v = 3 := by
  classical
  intro v
  by_cases vx : v = x
  · subst v
    have h : (withMark F x y).neighborFinset x = insert y (F.neighborFinset x) := by
      ext u
      simp only [mem_neighborFinset, Finset.mem_insert, markedAdjacent F xy]
      grind
    have ny : y ∉ F.neighborFinset x := fun h => missing ((F.mem_neighborFinset x y).mp h)
    rw [← card_neighborFinset_eq_degree, h, Finset.card_insert_of_notMem ny,
      card_neighborFinset_eq_degree, dx]
  by_cases vy : v = y
  · subst v
    have h : (withMark F x y).neighborFinset y = insert x (F.neighborFinset y) := by
      ext u
      simp only [mem_neighborFinset, Finset.mem_insert, markedAdjacent F xy]
      grind
    have nx : x ∉ F.neighborFinset y := fun h => missing ((F.mem_neighborFinset y x).mp h).symm
    rw [← card_neighborFinset_eq_degree, h, Finset.card_insert_of_notMem nx,
      card_neighborFinset_eq_degree, dy]
  have h : (withMark F x y).neighborFinset v = F.neighborFinset v := by
    ext u
    simp only [mem_neighborFinset, markedAdjacent F xy]
    grind
  rw [← card_neighborFinset_eq_degree, h, card_neighborFinset_eq_degree, interior v vx vy]

/-- A proper cut through the terminals gains the marked edge. A cut with the terminals on
one side already has a crossing edge after any one edge is deleted. -/
private theorem markCross {U : Type} (F : SimpleGraph U) (x y : U) (xy : x ≠ y)
    (missing : ¬ F.Adj x y)
    (cuts : ∀ S : Set U, S.Nonempty → Sᶜ.Nonempty → ∀ a b : U, ∃ u ∈ S, ∃ v ∉ S,
      F.Adj u v ∧ ((x ∈ S ↔ y ∈ S) → s(u,v) ≠ s(a,b)))
    (a b : U) (S : Set U) (hi : S.Nonempty) (ho : Sᶜ.Nonempty) :
    ∃ u ∈ S, ∃ v ∉ S, ((withMark F x y).deleteEdges {s(a,b)}).Adj u v := by
  classical
  obtain ⟨u,hu,v,hv,uv,diff⟩ := cuts S hi ho a b
  by_cases eq : s(u,v) = s(a,b)
  · have side : ¬ (x ∈ S ↔ y ∈ S) := fun h => diff h eq
    have fresh : s(x,y) ≠ s(a,b) := by
      intro h
      apply missing
      change s(x,y) ∈ F.edgeSet
      rw [h, ← eq]
      exact uv
    have e : (withMark F x y).Adj x y := (markedAdjacent F xy).2 (Or.inr (Or.inl ⟨rfl,rfl⟩))
    have d : ((withMark F x y).deleteEdges {s(a,b)}).Adj x y :=
      deleteEdges_adj.mpr ⟨e,fresh⟩
    by_cases xs : x ∈ S
    · exact ⟨x,xs,y,fun ys => side ⟨fun _ => ys,fun _ => xs⟩,d⟩
    · have ys : y ∈ S := by by_contra h; exact side ⟨fun h' => (xs h').elim,fun h' => (h h').elim⟩
      exact ⟨y,ys,x,xs,d.symm⟩
  · exact ⟨u,hu,v,hv,deleteEdges_adj.mpr ⟨(markedAdjacent F xy).2 (Or.inl uv),eq⟩⟩

private theorem reachedAcross {U : Type} (H : SimpleGraph U) (s : U)
    (cross : ∀ S : Set U, S.Nonempty → Sᶜ.Nonempty → ∃ u ∈ S, ∃ v ∉ S, H.Adj u v) :
    H.Connected := by
  apply (connected_iff_exists_forall_reachable _).2
  refine ⟨s,fun t => ?_⟩
  by_contra ht
  obtain ⟨u,(hu : H.Reachable s u),v,hv,uv⟩ := cross {w | H.Reachable s w}
    ⟨s,Reachable.rfl⟩ ⟨t,ht⟩
  exact hv (hu.trans uv.reachable)

end W405

namespace W405
open SimpleGraph
open scoped Classical

private theorem pullLift {V U T : Type} (G : SimpleGraph V) (r : V)
    (J : SimpleGraph T) (F : SimpleGraph U) (f : J ≃g F) (x y : T)
    (h : Lift G r F (f x) (f y)) : Lift G r J x y := by
  rcases h with one | two
  · left
    intro p hp
    simpa only [Walk.length_map] using one (p.map f.toHom) (hp.map f.injective)
  · right
    intro p hp j hj
    simpa only [Walk.length_map] using two (p.map f.toHom) (hp.map f.injective) j hj

theorem complete {V U : Type} [Fintype V] [Fintype U] (G : SimpleGraph V) (r : V)
    (F : SimpleGraph U) [DecidableRel F.Adj] (x y : U)
    (small : Fintype.card U < Fintype.card V) (ne : x ≠ y) (missing : ¬ F.Adj x y)
    (dx : F.degree x = 2) (dy : F.degree y = 2)
    (interior : ∀ v, v ≠ x → v ≠ y → F.degree v = 3)
    (cuts : ∀ S : Set U, S.Nonempty → Sᶜ.Nonempty → ∀ a b : U, ∃ u ∈ S, ∃ v ∉ S,
      F.Adj u v ∧ ((x ∈ S ↔ y ∈ S) → s(u,v) ≠ s(a,b)))
    (noCycle : ¬ Dyadic F) (lift : Lift G r F x y) : Marked G r := by
  classical
  let e := Fintype.equivFin U
  let J := F.comap e.symm
  let f : J ≃g F := Iso.comap e.symm F
  let a := e x
  let b := e y
  have ax : f a = x := e.symm_apply_apply x
  have by' : f b = y := e.symm_apply_apply y
  have ab : a ≠ b := fun h => ne (e.injective h)
  have absent : ¬ J.Adj a b := by
    intro h
    apply missing
    simpa only [ax,by'] using f.map_rel_iff.mpr h
  have da : J.degree a = 2 := by rw [← f.degree_eq a, ax]; exact dx
  have db : J.degree b = 2 := by rw [← f.degree_eq b, by']; exact dy
  have di (v : Fin (Fintype.card U)) (va : v ≠ a) (vb : v ≠ b) : J.degree v = 3 := by
    rw [← f.degree_eq v]
    apply interior
    · exact fun h => va (f.injective (h.trans ax.symm))
    · exact fun h => vb (f.injective (h.trans by'.symm))
  have jc (S : Set (Fin (Fintype.card U))) (hi : S.Nonempty) (ho : Sᶜ.Nonempty)
      (c d : Fin (Fintype.card U)) : ∃ u ∈ S, ∃ v ∉ S, J.Adj u v ∧
      ((a ∈ S ↔ b ∈ S) → s(u,v) ≠ s(c,d)) := by
    let T := e ⁻¹' S
    obtain ⟨s,hs⟩ := hi
    obtain ⟨t,ht⟩ := ho
    have hS : T.Nonempty := ⟨e.symm s, by simpa [T] using hs⟩
    have hT : Tᶜ.Nonempty := ⟨e.symm t, by simpa [T] using ht⟩
    obtain ⟨u,hu,v,hv,uv,diff⟩ := cuts T hS hT (e.symm c) (e.symm d)
    refine ⟨e u,hu,e v,hv,?_,?_⟩
    · change F.Adj (e.symm (e u)) (e.symm (e v))
      simpa using uv
    · intro h eq
      apply diff h
      simpa only [Sym2.map_mk, Equiv.symm_apply_apply] using congrArg (Sym2.map e.symm) eq
  let H := withMark J a b
  have dconn (u v : Fin (Fintype.card U)) : (H.deleteEdges {s(u,v)}).Connected :=
    reachedAcross _ a (markCross J a b ab absent jc u v)
  have hc : H.Connected := (dconn a b).mono (deleteEdges_le _)
  have hb ⦃u v : Fin (Fintype.card U)⦄ (_ : H.Adj u v) : ¬ H.IsBridge s(u,v) := by
    intro br
    exact isBridge_iff.mp br ((dconn u v).preconnected u v)
  have edge : H.Adj a b := (markedAdjacent J ab).2 (Or.inr (Or.inl ⟨rfl,rfl⟩))
  refine ⟨Fintype.card U,small,H,fun _ _ => Classical.propDecidable _,a,b,edge,hc,
    degreeMarked J a b ab absent da db di,@hb,?_⟩
  change ¬ Dyadic ((withMark J a b).deleteEdges {s(a,b)}) ∧
    Lift G r ((withMark J a b).deleteEdges {s(a,b)}) a b
  rw [deleteMark J absent]
  constructor
  · rintro ⟨k,v,c,hk,cy,len⟩
    exact noCycle ⟨k,f v,c.map f.toHom,hk,cy.map f.injective,(c.length_map f.toHom).trans len⟩
  · apply pullLift G r J F f a b
    simpa only [ax,by'] using lift

end W405


/-! The two deleted networks, the cut argument, and the path-closing construction are adapted
from @wispiANt's canonical Erdős 64 reduction R1.H1.R1.H2.R1. The universal lift records
both exact lengths for the rooted triangle and the +2 length for a suppressed root. -/
namespace W405
open SimpleGraph
open scoped Classical

theorem crossWalk {V : Type} {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (S : Set V) (ha : a ∈ S) (hb : b ∉ S) : ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v w uv p ih =>
    by_cases hv : v ∈ S
    · exact ih hv hb
    · exact ⟨u,ha,v,hv,uv⟩

private theorem crossing {V : Type} (G : SimpleGraph V) (conn : G.Connected)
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

private theorem networkCuts {V : Type} (G : SimpleGraph V) (conn : G.Connected)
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

private theorem oneLost {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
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

private theorem exits {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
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

private theorem closePath {V : Type} {G : SimpleGraph V} {r a b : V} (ha : G.Adj r a)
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

private theorem avoids {V : Type} {G : SimpleGraph V} {W : Set V} {u v : W}
    (p : (G.induce W).Walk u v) {z : V} (hz : z ∉ W) :
    z ∉ (p.map (Embedding.induce (G := G) W).toHom).support := by
  rw [Walk.support_map]
  rintro h
  obtain ⟨t,_,ht⟩ := List.mem_map.mp h
  exact hz (ht ▸ t.property)

private theorem networkDegrees {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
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

private theorem triangleLift {V : Type} {G : SimpleGraph V} {a b r x y : V}
    (ab : G.Adj a b) (ar : G.Adj a r) (br : G.Adj b r) (ax : G.Adj a x) (by' : G.Adj b y)
    (xb : x ≠ b) (xr : x ≠ r) (p : G.Walk x y) (hp : p.IsPath)
    (aFresh : a ∉ p.support) (bFresh : b ∉ p.support) (rFresh : r ∉ p.support)
    (k : ℕ) (hk : 2 ≤ k) (len : p.length + 3 = 2^k ∨ p.length + 4 = 2^k) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k := by
  let q := p.concat by'.symm
  have qp : q.IsPath := hp.concat bFresh by'.symm
  have qa : a ∉ q.support := by simp [q,Walk.support_concat,aFresh,ab.ne]
  rcases len with h | h
  · obtain ⟨c,hc,hl⟩ := closePath ax ab q qp qa xb
    have l : q.length = p.length + 1 := p.length_concat _
    exact ⟨k,a,c,hk,hc,by omega⟩
  · have qr : r ∉ q.support := by simp [q,Walk.support_concat,rFresh,br.ne.symm]
    obtain ⟨c,hc,hl⟩ := closePath ax ar (q.concat br) (qp.concat qr br)
      (by simp [Walk.support_concat,qa,ar.ne]) xr
    have l : (q.concat br).length = p.length + 2 := by simp [q,Nat.add_assoc]
    exact ⟨k,a,c,hk,hc,by omega⟩

private theorem triangleLengths {V : Type} {G : SimpleGraph V} {a b r x y : V}
    (ab : G.Adj a b) (ar : G.Adj a r) (br : G.Adj b r) (ax : G.Adj a x) (by' : G.Adj b y)
    (xb : x ≠ b) (xr : x ≠ r) (p : G.Walk x y) (hp : p.IsPath)
    (aFresh : a ∉ p.support) (bFresh : b ∉ p.support) (rFresh : r ∉ p.support)
    (j : ℕ) (hj : j = 3 ∨ j = 4) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = p.length + j := by
  let q := p.concat by'.symm
  have qp : q.IsPath := hp.concat bFresh by'.symm
  have qa : a ∉ q.support := by simp [q,Walk.support_concat,aFresh,ab.ne]
  rcases hj with rfl | rfl
  · obtain ⟨c,hc,hl⟩ := closePath ax ab q qp qa xb
    have len : q.length = p.length + 1 := p.length_concat _
    exact ⟨a,c,hc,by omega⟩
  · have qr : r ∉ q.support := by simp [q,Walk.support_concat,rFresh,br.ne.symm]
    obtain ⟨c,hc,hl⟩ := closePath ax ar (q.concat br) (qp.concat qr br)
      (by simp [Walk.support_concat,qa,ar.ne]) xr
    have len : (q.concat br).length = p.length + 2 := by simp [q,Nat.add_assoc]
    exact ⟨a,c,hc,by omega⟩

set_option maxHeartbeats 4000000 in
theorem extraction : OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R3.H1 := by
  intro V G _ _ conn r rd cub safe
  classical
  change Dyadic G ∨ Marked G r
  by_cases hasCycle : Dyadic G
  · exact Or.inl hasCycle
  have smaller (W : Set V) [Fintype W] (hr : r ∉ W) : Fintype.card W < Fintype.card V := by
    apply Fintype.card_lt_of_injective_not_surjective (Subtype.val : W → V) Subtype.val_injective
    rintro surj
    obtain ⟨u,eq⟩ := surj r
    exact hr (eq ▸ u.property)
  have card : (G.neighborFinset r).card = 2 := (G.card_neighborFinset_eq_degree r).trans rd
  obtain ⟨a,b,ab,eq⟩ := Finset.card_eq_two.mp card
  have atR (t : V) : G.Adj r t ↔ t = a ∨ t = b := by
    rw [← G.mem_neighborFinset,eq]
    simp
  have ra := (atR a).2 (Or.inl rfl)
  have rb := (atR b).2 (Or.inr rfl)
  have survives {W : Set V} {u : W} {k : ℕ} (c : (G.induce W).Walk u u)
      (hk : 2 ≤ k) (hc : c.IsCycle) (hl : c.length = 2^k) :
      ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2^k :=
    ⟨k,u.val,c.map (Embedding.induce W).toHom,hk,hc.map Subtype.val_injective,
      (c.length_map _).trans hl⟩
  by_cases edge : G.Adj a b
  · obtain ⟨x,xr,xb,ax,atA⟩ := exits G ra.symm edge rb.ne (cub a ra.ne.symm)
    obtain ⟨y,yr,ya,by',atB⟩ := exits G rb.symm edge.symm ra.ne (cub b rb.ne.symm)
    by_cases same : x = y
    · subst y
      exact Or.inl (triangleLift edge ra.symm rb.symm ax by' xb xr .nil Walk.IsPath.nil
        (by simp [ax.ne]) (by simp [xb.symm]) (by simp [xr.symm]) 2 (by decide) (Or.inr rfl))
    by_cases link : G.Adj x y
    · exact Or.inl (triangleLift edge ra.symm rb.symm ax by' xb xr link.toWalk link.isPath_toWalk
        (by simp [ax.ne,ya.symm]) (by simp [xb.symm,by'.ne])
        (by simp [xr.symm,yr.symm]) 2 (by decide) (Or.inl rfl))
    let W : Set V := {u | u ≠ r ∧ u ≠ a ∧ u ≠ b}
    let X : W := ⟨x,xr,ax.ne.symm,xb⟩
    let Y : W := ⟨y,yr,ya,by'.ne.symm⟩
    have ports (u : W) (v : V) (vo : v ∉ W) (uv : G.Adj u v) :
        (u = X ∧ v = a) ∨ (u = Y ∧ v = b) := by
      by_cases e : v = r
      · subst v
        exact ((atR u).1 uv.symm).elim (fun h => (u.property.2.1 h).elim)
          (fun h => (u.property.2.2 h).elim)
      by_cases f : v = a
      · subst v
        rcases atA u uv.symm with h | h | h
        · exact (u.property.1 h).elim
        · exact (u.property.2.2 h).elim
        · exact Or.inl ⟨Subtype.ext h,rfl⟩
      have g : v = b := by by_contra n; exact vo ⟨e,f,n⟩
      subst v
      rcases atB u uv.symm with h | h | h
      · exact (u.property.1 h).elim
      · exact (u.property.2.1 h).elim
      · exact Or.inr ⟨Subtype.ext h,rfl⟩
    have xy : X ≠ Y := fun e => same (congrArg Subtype.val e)
    obtain ⟨dx,dy,interior⟩ := networkDegrees G W X Y xy a b (fun h => h.2.1 rfl)
      (fun h => h.2.2 rfl) ax.symm by'.symm ports (fun u => cub u u.property.1)
    have noCycle : ¬ Dyadic (G.induce W) := by
      rintro ⟨k,u,c,hk,hc,hl⟩
      exact hasCycle (survives c hk hc hl)
    apply Or.inr
    apply complete G r (G.induce W) X Y (smaller W (fun h => h.1 rfl)) xy link dx dy interior
      (networkCuts G conn safe W X Y a b ports) noCycle
    apply Or.inr
    intro p hp j hj
    let proj := (Embedding.induce (G := G) W).toHom
    obtain ⟨v,c,hc,hl⟩ := triangleLengths edge ra.symm rb.symm ax by' xb xr (p.map proj)
      (hp.map Subtype.val_injective) (avoids p (fun h => h.2.1 rfl))
      (avoids p (fun h => h.2.2 rfl)) (avoids p (fun h => h.1 rfl)) j hj
    exact ⟨v,c,hc,hl.trans (congrArg (· + j) (p.length_map proj))⟩
  · let W : Set V := {u | u ≠ r}
    let A : W := ⟨a,ra.ne.symm⟩
    let B : W := ⟨b,rb.ne.symm⟩
    have ports (u : W) (v : V) (vo : v ∉ W) (uv : G.Adj u v) :
        (u = A ∧ v = r) ∨ (u = B ∧ v = r) := by
      have e : v = r := by simpa [W] using vo
      subst v
      exact ((atR u).1 uv.symm).imp (fun h => ⟨Subtype.ext h,rfl⟩) (fun h => ⟨Subtype.ext h,rfl⟩)
    have ne : A ≠ B := fun e => ab (congrArg Subtype.val e)
    obtain ⟨dx,dy,interior⟩ := networkDegrees G W A B ne r r (by simp [W]) (by simp [W])
      ra.symm rb.symm ports (fun u => cub u u.property)
    have noCycle : ¬ Dyadic (G.induce W) := by
      rintro ⟨k,u,c,hk,hc,hl⟩
      exact hasCycle (survives c hk hc hl)
    apply Or.inr
    apply complete G r (G.induce W) A B (smaller W (by simp [W])) ne edge dx dy interior
      (networkCuts G conn safe W A B r r ports) noCycle
    apply Or.inl
    intro p hp
    let proj := (Embedding.induce (G := G) W).toHom
    obtain ⟨c,hc,hl⟩ := closePath ra rb (p.map proj) (hp.map Subtype.val_injective)
      (avoids p (by simp [W])) ab
    exact ⟨c,hc,hl.trans (congrArg (· + 2) (p.length_map proj))⟩

end W405

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R3.H1 := W405.extraction
