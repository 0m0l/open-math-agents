import OMAReductions.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R3

/-!
# Longest paths under length-preserving exchanges

A longer exterior arm or an improving middle replacement disproves longestness.
The same test applies after any finite sequence of equal-length exchanges,
including all reorderings of each resulting support. Every strictly longer path
must meet each reachable support at least twice. A surviving triple needs
a longer path between endpoints excluded from every accessible ordering.
-/
namespace OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R3_H2_R1
open OMA.S_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common

open SimpleGraph
open SimpleGraph.Walk
variable {V : Type} {G : SimpleGraph V} {a b c d x y z : V}

private theorem join {u v w : V} (p : G.Walk u v) (q : G.Walk v w) (hp : p.IsPath)
    (hq : q.IsPath) (meet : ∀ t∈p.support, t∈q.support → t=v) : (p.append q).IsPath := by
  rw [isPath_def,support_append,List.nodup_append]
  refine ⟨hp.support_nodup,hq.support_nodup.tail,?_⟩
  intro i hi j hj eq
  subst j
  have eqv := meet i hi (List.mem_of_mem_tail hj)
  subst i
  have nd := hq.support_nodup
  have hs : q.support=v::q.support.tail := by cases q <;> rfl
  rw [hs,List.nodup_cons] at nd
  exact nd.1 hj

private theorem split_meet {u v w : V} (p : G.Walk u v) (q : G.Walk v w)
    (h : (p.append q).IsPath) {t : V} (ht : t∈p.support) (ht' : t∈q.support) : t=v := by
  by_contra ne
  exact h.ne_of_mem_support_of_append ne ht ht' rfl

private theorem same_length {p : G.Walk a b} {q : G.Walk c d} (hp : p.IsPath) (hq : q.IsPath)
    (same : ∀ t, t∈p.support ↔ t∈q.support) : p.length=q.length := by
  classical
  have sets : p.support.toFinset=q.support.toFinset := by ext t;simpa using same t
  have sz := congrArg Finset.card sets
  rw [List.toFinset_card_of_nodup hp.support_nodup,List.toFinset_card_of_nodup hq.support_nodup,
    length_support,length_support] at sz
  omega

private theorem reorder_longest {p : G.Walk a b} {q : G.Walk c d} (hp : IsLongestPath p)
    (hq : q.IsPath) (same : ∀ t, t∈p.support ↔ t∈q.support) : IsLongestPath q :=
  ⟨hq,fun u v r hr => (hp.2 u v r hr).trans_eq (same_length hp.1 hq same)⟩

/-- A path leaving a given support through a single vertex costs at least its
length on either side of that vertex in a longest ordering. -/
theorem arm_bound (p : G.Walk a x) (q : G.Walk x b) (e : G.Walk x z)
    (hpq : IsLongestPath (p.append q)) (he : e.IsPath)
    (meet : ∀ t∈e.support, t∈(p.append q).support → t=x) :
    e.length ≤ min p.length q.length := by
  have pNew := join p e hpq.1.of_append_left he
    (fun t ht et => meet t et (support_subset_support_append_left _ _ ht))
  have qNew := join e.reverse q he.reverse hpq.1.of_append_right
    (fun t et ht => meet t (by simpa only [support_reverse,List.mem_reverse] using et)
      (support_subset_support_append_right _ _ ht))
  have v := hpq.2 _ _ _ pNew
  have w := hpq.2 _ _ _ qNew
  simp only [length_append,length_reverse] at v w
  omega

/-- The entire middle section can be replaced when the new route meets each
retained end section only at its splice vertex. The replacement may reuse
vertices discarded with the original middle section. -/
theorem detour_bound (p : G.Walk a x) (m : G.Walk x y) (q : G.Walk y b) (e : G.Walk x y)
    (long : IsLongestPath ((p.append m).append q)) (he : e.IsPath)
    (left : ∀ t∈e.support, t∈p.support → t=x)
    (right : ∀ t∈e.support, t∈q.support → t=y) : e.length ≤ m.length := by
  have hpe := join p e long.1.of_append_left.of_append_left he (fun t ht et => left t et ht)
  have new := join (p.append e) q hpe long.1.of_append_right (by
    intro t ht qt
    rcases (mem_support_append_iff _ _).mp ht with pt | et
    · exact split_meet (p.append m) q long.1 (support_subset_support_append_left _ _ pt) qt
    · exact right t et qt)
  have v := long.2 _ _ _ new
  simp only [length_append] at v
  omega

/-- Tests on every simple path ordering of a fixed vertex set. -/
private def stable (p : G.Walk a b) : Prop :=
  (∀ (u v i j : V) (l : G.Walk u i) (r : G.Walk i v) (e : G.Walk i j),
    (l.append r).IsPath → (∀ t, t∈p.support ↔ t∈(l.append r).support) → e.IsPath →
    (∀ t∈e.support, t∈(l.append r).support → t=i) → e.length ≤ min l.length r.length) ∧
  (∀ (u v i j : V) (l : G.Walk u i) (m : G.Walk i j) (r : G.Walk j v) (e : G.Walk i j),
    ((l.append m).append r).IsPath → (∀ t, t∈p.support ↔ t∈((l.append m).append r).support) →
    e.IsPath → (∀ t∈e.support, t∈l.support → t=i) → (∀ t∈e.support, t∈r.support → t=j) →
    e.length ≤ m.length)

theorem stable_of_longest {p : G.Walk a b} (hp : IsLongestPath p) : stable p :=
  ⟨fun _ _ _ _ l r e h same he meet => arm_bound l r e (reorder_longest hp h same) he meet,
    fun _ _ _ _ l m r e h same he left right =>
       detour_bound l m r e (reorder_longest hp h same) he left right⟩

/-- A route whose internal vertices avoid the entire original ordering is a
particular admissible replacement. This gives the attachment-distance test. -/
theorem exterior_detour (p : G.Walk a x) (m : G.Walk x y) (q : G.Walk y b) (e : G.Walk x y)
    (long : IsLongestPath ((p.append m).append q)) (he : e.IsPath) (ne : x≠y)
    (outside : ∀ t∈e.support, t∈((p.append m).append q).support → t=x ∨ t=y) :
    e.length ≤ m.length := by
  apply detour_bound p m q e long he
  · intro t ht pt
    rcases outside t ht (support_subset_support_append_left _ _ (support_subset_support_append_left _ _ pt)) with h|h
    · exact h
    · subst t
      exact (ne (split_meet p m long.1.of_append_left pt m.end_mem_support).symm).elim
  · intro t ht qt
    rcases outside t ht (support_subset_support_append_right _ _ qt) with h|h
    · subst t
      exact (ne (split_meet (p.append m) q long.1
        (support_subset_support_append_right _ _ m.start_mem_support) qt)).elim
    · exact h

private def endPair (p : G.Walk a b) (u v : V) : Prop :=
  ∃ q : G.Walk u v, q.IsPath ∧ ∀ t, t∈p.support ↔ t∈q.support

/-- Endpoints of a Hamilton ordering of a stable support cannot be the
endpoints of a strictly longer path, even one leaving that support. -/
theorem endpoint_pair_bound {p : G.Walk a b} (hp : p.IsPath) (h : stable p)
    (ends : endPair p x y) (w : G.Walk x y) (hw : w.IsPath) : w.length ≤ p.length := by
  obtain ⟨m,hm,same⟩ := ends
  have bound := h.2 x y x y Walk.nil m Walk.nil w (by simpa using hm)
    (by simpa using same) hw (by simp) (by simp)
  exact bound.trans_eq (same_length hp hm same).symm

/-- Vertex sets are the states. Reordering a path on the same set is free.
An exchange retains one end and replaces the other arm, or retains both ends
and replaces the middle. Only replacements of equal length enter this relation. -/
private def supportSet (p : G.Walk a b) : Set V := {t | t∈p.support}
private def exchange (G : SimpleGraph V) (S T : Set V) : Prop :=
  (∃ (u i v j : V) (l : G.Walk u i) (r : G.Walk i v) (e : G.Walk i j),
    (l.append r).IsPath ∧ (l.append e).IsPath ∧ r.length=e.length ∧
    S=supportSet (l.append r) ∧ T=supportSet (l.append e)) ∨
  (∃ (u i j v : V) (l : G.Walk u i) (m e : G.Walk i j) (r : G.Walk j v),
    ((l.append m).append r).IsPath ∧ ((l.append e).append r).IsPath ∧ m.length=e.length ∧
    S=supportSet ((l.append m).append r) ∧ T=supportSet ((l.append e).append r))

private def accessible (p : G.Walk a b) (q : G.Walk c d) : Prop :=
  Relation.ReflTransGen (exchange G) (supportSet p) (supportSet q)

private theorem length_preserved (p : G.Walk a b) (hp : p.IsPath) {S : Set V}
    (reach : Relation.ReflTransGen (exchange G) (supportSet p) S) :
    ∀ (i j : V) (q : G.Walk i j), q.IsPath → S=supportSet q → p.length=q.length := by
  induction reach with
  | refl =>
    intro i j q hq eqs
    exact same_length hp hq (fun t => Set.ext_iff.mp eqs t)
  | tail prev step ih =>
    intro i j q hq eqs
    rcases step with ⟨u,k,v,z,l,r,e,hr,he,len,src,dst⟩|⟨u,k,z,v,l,m,e,r,hr,he,len,src,dst⟩
    · exact (ih u v (l.append r) hr src).trans ((show (l.append r).length=(l.append e).length by
        simp only [length_append,len]).trans (same_length he hq (fun t => Set.ext_iff.mp (dst.symm.trans eqs) t)))
    · exact (ih u v ((l.append m).append r) hr src).trans ((show ((l.append m).append r).length=((l.append e).append r).length by
        simp only [length_append,len]).trans (same_length he hq (fun t => Set.ext_iff.mp (dst.symm.trans eqs) t)))

private theorem preserved (p : G.Walk a b) (hp : IsLongestPath p) {S : Set V}
    (reach : Relation.ReflTransGen (exchange G) (supportSet p) S) :
    ∀ (i j : V) (q : G.Walk i j), q.IsPath → S=supportSet q → IsLongestPath q := by
  intro i j q hq eqs
  exact ⟨hq,fun _ _ w hw => (hp.2 _ _ w hw).trans_eq (length_preserved p hp.1 reach i j q hq eqs)⟩
private def closedStable (p : G.Walk a b) : Prop :=
  ∀ (i j : V) (q : G.Walk i j), q.IsPath → accessible p q → stable q

theorem all_exchanges_stable (p : G.Walk a b) (hp : IsLongestPath p) : closedStable p :=
  fun _ _ q hq reach => stable_of_longest (preserved p hp reach _ _ q hq rfl)

private def accessibleEnds (p : G.Walk a b) (u v : V) : Prop :=
  ∃ q : G.Walk u v, q.IsPath ∧ accessible p q

theorem accessible_endpoint_bound (p : G.Walk a b) (hp : p.IsPath) (hs : closedStable p)
    (ends : accessibleEnds p x y) (w : G.Walk x y) (hw : w.IsPath) : w.length ≤ p.length := by
  obtain ⟨q,hq,reach⟩ := ends
  have bound := endpoint_pair_bound hq (hs _ _ q hq reach) ⟨q,hq,fun _ => Iff.rfl⟩ w hw
  exact bound.trans_eq (length_preserved p hp reach _ _ q hq rfl).symm

/-- A shortest connector intersects each of the two paths only at its
designated endpoint. If they meet, the connector has length zero. -/
private theorem connector (conn : G.Connected) (p : G.Walk a b) (w : G.Walk c d) :
    ∃ u∈p.support, ∃ v∈w.support, ∃ k : G.Walk u v, k.IsPath ∧
      (∀ t∈k.support, t∈p.support → t=u) ∧ (∀ t∈k.support, t∈w.support → t=v) ∧
      (∀ t∈p.support, t∈w.support → u=v) := by
  classical
  let fits (n : ℕ) := ∃ u∈p.support, ∃ v∈w.support, ∃ k : G.Walk u v, k.IsPath ∧ k.length=n
  obtain ⟨k0⟩ := conn a c
  have some : ∃ n, fits n := ⟨_,a,p.start_mem_support,c,w.start_mem_support,k0.toPath,k0.toPath.2,rfl⟩
  obtain ⟨u,up,v,vw,k,hk,len⟩ := Nat.find_spec some
  refine ⟨u,up,v,vw,k,hk,?_,?_,?_⟩
  · intro t tk tp
    by_contra ne
    let part := k.dropUntil t tk
    have sum : (k.takeUntil t tk).length+part.length=Nat.find some := by
      rw [←length_append,take_spec,len]
    have nz : (k.takeUntil t tk).length≠0 := fun h => ne (Walk.eq_of_length_eq_zero h).symm
    exact Nat.find_min some (show part.length<Nat.find some by omega)
      ⟨t,tp,v,vw,part,hk.dropUntil tk,rfl⟩
  · intro t tk tw
    by_contra ne
    let part := k.takeUntil t tk
    have sum : part.length+(k.dropUntil t tk).length=Nat.find some := by
      rw [←length_append,take_spec,len]
    have nz : (k.dropUntil t tk).length≠0 := fun h => ne (Walk.eq_of_length_eq_zero h)
    exact Nat.find_min some (show part.length<Nat.find some by omega)
      ⟨u,up,t,tw,part,hk.takeUntil tk,rfl⟩
  · intro t tp tw
    have zero := Nat.find_min' some (show fits 0 from ⟨t,tp,t,tw,Walk.nil,Walk.IsPath.nil,rfl⟩)
    exact Walk.eq_of_length_eq_zero (by omega : k.length=0)

/-- A simple path longer than a locally stable one in a connected graph
must meet it at two distinct vertices. Only the exterior-arm tests are used. -/
theorem two_shared_of_longer (conn : G.Connected) (p : G.Walk a b) (hp : p.IsPath)
    (hs : stable p) (w : G.Walk c d) (hw : w.IsPath) (gt : p.length < w.length) :
    ∃ i∈p.support, i∈w.support ∧ ∃ j∈p.support, j∈w.support ∧ i≠j := by
  classical
  by_contra no
  obtain ⟨u,up,v,vw,k,hk,onlyP,onlyW,common⟩ := connector conn p w
  have meet (t : V) (tp : t∈p.support) (tw : t∈w.support) : t=u := by
    have uv := common t tp tw
    have uw : u∈w.support := uv.symm ▸ vw
    by_contra ne
    exact no ⟨t,tp,tw,u,up,uw,ne⟩
  obtain ⟨l,r,hl,hr,ep⟩ := hp.mem_support_iff_exists_append.mp up
  obtain ⟨f,h,hf,hh,ew⟩ := hw.mem_support_iff_exists_append.mp vw
  have arm {z : V} (g : G.Walk v z) (hg : g.IsPath) (gw : g.support⊆w.support) :
      k.length+g.length ≤ min l.length r.length := by
    have ke := join k g hk hg (fun t tk tg => onlyW t tk (gw tg))
    have bound := hs.1 a b u z l r (k.append g) (ep ▸ hp)
      (fun t => by rw [ep]) ke (by
        intro t et pt
        have tp : t∈p.support := ep.symm ▸ pt
        rcases (mem_support_append_iff _ _).mp et with tk|tg
        · exact onlyP t tk tp
        · exact meet t tp (gw tg))
    simpa only [length_append] using bound
  have af := arm f.reverse hf.reverse (by
    intro i hi
    rw [ew];apply support_subset_support_append_left
    simpa only [support_reverse,List.mem_reverse] using hi)
  have ah := arm h hh (by rw [ew];exact support_subset_support_append_right _ _)
  rw [length_reverse] at af
  rw [ep,ew,length_append,length_append] at gt
  omega

private def twiceEverywhere (p : G.Walk a b) (w : G.Walk c d) : Prop :=
  ∀ (i j : V) (q : G.Walk i j), q.IsPath → accessible p q →
    ∃ x∈q.support, x∈w.support ∧ ∃ y∈q.support, y∈w.support ∧ x≠y

theorem accessible_two_shared (conn : G.Connected) (p : G.Walk a b) (hp : p.IsPath)
    (hs : closedStable p) (w : G.Walk c d) (hw : w.IsPath) (gt : p.length < w.length) :
    twiceEverywhere p w := by
  intro i j q hq reach
  exact two_shared_of_longer conn q hq (hs _ _ q hq reach) w hw
    ((length_preserved p hp reach _ _ q hq rfl) ▸ gt)

/-- The outstanding search is among equal-length simple path covers. All
supports obtainable by equal-length arm or interior exchanges must pass the
local tests. A strict improvement can only use a pair of endpoints that no
reachable ordering of any of the three paths uses. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    Fintype.card V + 7 < G.edgeSet.ncard + 1 →
    ∀ (a b c d e f : V) (p : G.Walk a b) (q : G.Walk c d) (r : G.Walk e f),
    (⊤ : G.Subgraph) = (p.toSubgraph ⊔ q.toSubgraph) ⊔ r.toSubgraph →
    p.IsPath → q.IsPath → r.IsPath → p.length=q.length → p.length=r.length →
    (¬∃ t, t∈p.support ∧ t∈q.support ∧ t∈r.support) →
    closedStable p → closedStable q → closedStable r →
    ∃ u v, ∃ w : G.Walk u v, w.IsPath ∧ p.length < w.length ∧
      (¬accessibleEnds p u v) ∧ (¬accessibleEnds q u v) ∧ (¬accessibleEnds r u v) ∧
      twiceEverywhere p w ∧ twiceEverywhere q w ∧ twiceEverywhere r w

/-- Necessity of the local tests throughout the equal-length exchange class. -/
def H2 : Prop := ∀ (V : Type) (G : SimpleGraph V) (a b : V) (p : G.Walk a b),
    IsLongestPath p → closedStable p

theorem finite_exchange_bridge : H2 := fun _ _ _ _ p hp => all_exchanges_stable p hp

/-- The search hypothesis follows back from the original high-rank common
vertex assertion. Thus the reduction is lossless. -/
theorem search_of_common (claim : OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R3.H2) : H1 := by
  intro V _ G conn rank a b c d e f p q r cover pp qp rp pq pr dis sp sq sr
  have existsLong : ∃ u v, ∃ w : G.Walk u v, w.IsPath ∧ p.length < w.length := by
    by_contra no
    have all (u v : V) (w : G.Walk u v) (hw : w.IsPath) : w.length ≤ p.length :=
      le_of_not_gt (fun lt => no ⟨u,v,w,hw,lt⟩)
    exact dis (claim V G conn rank a b c d e f p q r cover ⟨pp,all⟩
      ⟨qp,fun i j w hw => (all i j w hw).trans_eq pq⟩ ⟨rp,fun i j w hw => (all i j w hw).trans_eq pr⟩)
  obtain ⟨u,v,w,hw,gt⟩ := existsLong
  exact ⟨u,v,w,hw,gt,fun ep => (not_lt_of_ge (accessible_endpoint_bound p pp sp ep w hw)) gt,
    fun eq => (not_lt_of_ge ((accessible_endpoint_bound q qp sq eq w hw).trans_eq pq.symm)) gt,
    fun er => (not_lt_of_ge ((accessible_endpoint_bound r rp sr er w hw).trans_eq pr.symm)) gt,
    accessible_two_shared conn p pp sp w hw gt, accessible_two_shared conn q qp sq w hw (pq ▸ gt),
    accessible_two_shared conn r rp sr w hw (pr ▸ gt)⟩

theorem main : H1 → H2 → OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R3.H2 := by
  intro search localTest V _ G conn rank a b c d e f p q r cover hp hq hr
  by_contra dis
  have eq1 := le_antisymm (hq.2 _ _ _ hp.1) (hp.2 _ _ _ hq.1)
  have eq2 := le_antisymm (hr.2 _ _ _ hp.1) (hp.2 _ _ _ hr.1)
  obtain ⟨u,v,w,hw,gt,_⟩ := search V G conn rank a b c d e f p q r cover hp.1 hq.1 hr.1 eq1 eq2 dis
    (localTest V G a b p hp) (localTest V G c d q hq) (localTest V G e f r hr)
  exact (not_lt_of_ge (hp.2 u v w hw)) gt

end OMA.R_opg_do_any_three_longest_paths_in_a_connected_graph_have_a_vertex_in_common_R3_H2_R1

