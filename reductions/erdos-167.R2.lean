import OMAStatements.S_erdos_167

-- Reduction erdos-167.R2. Credit: @mariebks.
-- The 5-core is formed in the graph of edges belonging to at least three
-- triangles. H1 is a matching/vertex-cover question in a single link.
-- H2 is the remaining triangle problem in graphs whose nonisolated vertices
-- have at least five such neighbors. Strict edge descent pays for every
-- deleted triangle. The link reduction follows the WKE method of Puleo
-- (https://doi.org/10.1016/j.ejc.2015.03.006).

namespace OMA.R_erdos_167_R2

open OMA.S_erdos_167 (IsEdgeDisjointTrianglePacking)

section
variable {V : Type} [DecidableEq V]
theorem lift_reduction {G H : SimpleGraph V} (D : (let R : SimpleGraph V := H
    R ≤ G ∧ ∃ (P : Finset (Finset V)) (C : Finset (Sym2 V)),
      IsEdgeDisjointTrianglePacking G P ∧ C.card ≤ 2*P.card ∧
      (∀ e ∈ C, e ∈ G.edgeSet) ∧
      (∀ t ∈ P, ∀ u, R.IsNClique 3 u → (t ∩ u).card ≤ 1) ∧
      ∀ u, (G.deleteEdges (C : Set (Sym2 V))).IsNClique 3 u → R.IsNClique 3 u))
    (hH : (∀ k : ℕ, (∀ T : Finset (Finset V), IsEdgeDisjointTrianglePacking H T → T.card ≤ k) →
    ∃ F : Finset (Sym2 V), F.card ≤ 2*k ∧ (∀ e ∈ F, e ∈ H.edgeSet) ∧
      (H.deleteEdges (F : Set (Sym2 V))).CliqueFree 3)) : (∀ k : ℕ, (∀ T : Finset (Finset V), IsEdgeDisjointTrianglePacking G T → T.card ≤ k) →
    ∃ F : Finset (Sym2 V), F.card ≤ 2*k ∧ (∀ e ∈ F, e ∈ G.edgeSet) ∧
      (G.deleteEdges (F : Set (Sym2 V))).CliqueFree 3) := by
  classical
  obtain ⟨subgraph,P,C,valid,bound,edges,cross,surviving⟩ := D
  intro k hk
  have hp := hk P valid
  have extend (T : Finset (Finset V)) (hT : IsEdgeDisjointTrianglePacking H T) :
      T.card ≤ k - P.card := by
    have hd : Disjoint P T := Finset.disjoint_left.mpr (by
      intro t ht hTt
      have h := cross t ht t (hT.1 t hTt)
      rw [Finset.inter_self] at h
      have h₃ := (valid.1 t ht).card_eq
      omega)
    have hU : IsEdgeDisjointTrianglePacking G (P ∪ T) := by
      constructor
      · intro t ht
        rcases Finset.mem_union.mp ht with ht | ht
        · exact valid.1 t ht
        · exact ⟨(hT.1 t ht).isClique.mono subgraph, (hT.1 t ht).card_eq⟩
      · intro t ht u hu hne
        rcases Finset.mem_union.mp ht with ht | ht <;>
          rcases Finset.mem_union.mp hu with hu | hu
        · exact valid.2 t ht u hu hne
        · exact cross t ht u (hT.1 u hu)
        · rw [Finset.inter_comm]
          exact cross u hu t (hT.1 t ht)
        · exact hT.2 t ht u hu hne
    have hu := hk _ hU
    rw [Finset.card_union_of_disjoint hd] at hu
    omega
  obtain ⟨F, hF, heF, hfree⟩ := hH _ extend
  refine ⟨C ∪ F, ?_, ?_, ?_⟩
  · have hcard := Finset.card_union_le C F
    have hlocal := bound
    omega
  · intro e he
    rcases Finset.mem_union.mp he with h | h
    · exact edges e h
    · exact SimpleGraph.edgeSet_mono subgraph (heF e h)
  · intro u hu
    have hadj a (ha : a ∈ u) b (hb : b ∈ u) (hne : a ≠ b) :=
      SimpleGraph.deleteEdges_adj.mp (hu.isClique (Finset.mem_coe.mpr ha)
        (Finset.mem_coe.mpr hb) hne)
    have hremain : (G.deleteEdges (C : Set (Sym2 V))).IsNClique 3 u := by
      refine ⟨?_, hu.card_eq⟩
      intro a ha b hb hne
      have h := hadj a ha b hb hne
      exact SimpleGraph.deleteEdges_adj.mpr ⟨h.1, fun he =>
        h.2 (Finset.mem_union.mpr (Or.inl he))⟩
    have hsurv := surviving u hremain
    apply hfree u
    refine ⟨?_, hu.card_eq⟩
    intro a ha b hb hne
    have h := hadj a ha b hb hne
    exact SimpleGraph.deleteEdges_adj.mpr ⟨hsurv.isClique ha hb hne, fun he =>
      h.2 (Finset.mem_union.mpr (Or.inr he))⟩


variable {G : SimpleGraph V}

/-- Deleting every edge inside t prevents any residual clique from using
two vertices of t. -/
lemma small_overlap {H : SimpleGraph V} {t u : Finset V}
    (hempty : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → ¬ H.Adj a b)
    (hu : H.IsNClique 3 u) : (t ∩ u).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  by_contra h
  obtain ⟨hat,hau⟩ := Finset.mem_inter.mp ha
  obtain ⟨hbt,hbu⟩ := Finset.mem_inter.mp hb
  exact hempty a hat b hbt h (hu.isClique hau hbu h)

omit [DecidableEq V] in
private lemma no_edge_of_deleted_clique {F : Finset (Sym2 V)} {u : Finset V}
    (hu : (G.deleteEdges (F : Set (Sym2 V))).IsNClique 3 u)
    {a b : V} (hab : a ≠ b) (ha : a ∈ u) (hb : b ∈ u) :
    s(a,b) ∉ F := (SimpleGraph.deleteEdges_adj.mp (hu.isClique ha hb hab)).2

/-- An edge in exactly one triangle supplies one packing triangle and a
cover extension of size at most two when all three triangle edges are removed. -/
theorem uniqueTriangle (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ht : G.IsNClique 3 {a,b,c})
    (hunique : ∀ u, G.IsNClique 3 u → a ∈ u → b ∈ u → c ∈ u) :
    (let R : SimpleGraph V := (G.deleteEdges ({s(a,b),s(a,c),s(b,c)} : Set (Sym2 V)))
    R ≤ G ∧ ∃ (P : Finset (Finset V)) (C : Finset (Sym2 V)),
      IsEdgeDisjointTrianglePacking G P ∧ C.card ≤ 2*P.card ∧
      (∀ e ∈ C, e ∈ G.edgeSet) ∧
      (∀ t ∈ P, ∀ u, R.IsNClique 3 u → (t ∩ u).card ≤ 1) ∧
      ∀ u, (G.deleteEdges (C : Set (Sym2 V))).IsNClique 3 u → R.IsNClique 3 u) := by
  classical
  let H := G.deleteEdges ({s(a,b),s(a,c),s(b,c)} : Set (Sym2 V))
  let P : Finset (Finset V) := {{a,b,c}}
  let C : Finset (Sym2 V) := {s(a,c),s(b,c)}
  have tmem (x : V) : x ∈ ({a,b,c}:Finset V) ↔ x=a ∨ x=b ∨ x=c := by simp
  refine ⟨SimpleGraph.deleteEdges_le _, P, C, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro t h
      have he := Finset.mem_singleton.mp h
      exact he ▸ ht
    · intro t h u hu hne
      exact (hne ((Finset.mem_singleton.mp h).trans (Finset.mem_singleton.mp hu).symm)).elim
  · simpa only [P,Finset.card_singleton,Nat.mul_one] using
      (Finset.card_le_two : C.card ≤ 2)
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · change G.Adj a c
      exact ht.isClique (by simp) (by simp) hac
    · obtain rfl := Finset.mem_singleton.mp he
      change G.Adj b c
      exact ht.isClique (by simp) (by simp) hbc
  · intro t htP u hu
    obtain rfl := Finset.mem_singleton.mp htP
    apply small_overlap (H := H) _ hu
    intro x hx y hy hne hxy
    apply (SimpleGraph.deleteEdges_adj.mp hxy).2
    rcases (tmem x).mp hx with rfl | rfl | rfl <;>
      rcases (tmem y).mp hy with rfl | rfl | rfl <;>
      simp_all [Sym2.eq_swap]
  · intro u hu
    have hG : G.IsNClique 3 u :=
      ⟨hu.isClique.mono (SimpleGraph.deleteEdges_le _),hu.card_eq⟩
    have hnab : ¬ (a ∈ u ∧ b ∈ u) := by
      rintro ⟨ha,hb⟩
      have hc := hunique u hG ha hb
      exact no_edge_of_deleted_clique hu hac ha hc (by simp [C])
    refine ⟨?_, hu.card_eq⟩
    intro x hx y hy hne
    have hxy := SimpleGraph.deleteEdges_adj.mp (hu.isClique hx hy hne)
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨hxy.1, ?_⟩
    intro he
    rcases Set.mem_insert_iff.mp he with he | he
    · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hnab ⟨hx,hy⟩
      · exact hnab ⟨hy,hx⟩
    · exact hxy.2 (by simpa [C] using he)

lemma otherTwo {t : Finset V} {v : V} (ht : t.card = 3) (hv : v ∈ t) :
    ∃ a b : V, t = {v,a,b} := by
  have hc : (t.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv, ht]
  obtain ⟨a,b,_,he⟩ := Finset.card_eq_two.mp hc
  exact ⟨a,b,by rw [← he,Finset.insert_erase hv]⟩

/-- A weak König–Egerváry witness for the full link at v directly supplies
a reduction for the triangle-packing formulation of Erdős problem 167.
Pairs in M give an orientation to matching edges, used only as indices. -/
theorem ofLink (v : V) (M : Finset (V × V)) (Q : Finset V)
    (hM : ∀ p ∈ M, G.Adj v p.1 ∧ G.Adj v p.2 ∧ G.Adj p.1 p.2)
    (hpair : ∀ p ∈ M, ∀ q ∈ M, p ≠ q →
      Disjoint ({p.1,p.2} : Finset V) {q.1,q.2})
    (hQ : ∀ x ∈ Q, G.Adj v x) (hnum : Q.card ≤ M.card)
    (hcover : ∀ x y, G.Adj v x → G.Adj v y → G.Adj x y →
      x ∈ Q ∨ y ∈ Q ∨ (x,y) ∈ M ∨ (y,x) ∈ M) :
    (let R : SimpleGraph V := (G.deleteEdges ({e | v ∈ e} ∪
      ((M.image fun p => s(p.1,p.2)) : Set (Sym2 V))))
    R ≤ G ∧ ∃ (P : Finset (Finset V)) (C : Finset (Sym2 V)),
      IsEdgeDisjointTrianglePacking G P ∧ C.card ≤ 2*P.card ∧
      (∀ e ∈ C, e ∈ G.edgeSet) ∧
      (∀ t ∈ P, ∀ u, R.IsNClique 3 u → (t ∩ u).card ≤ 1) ∧
      ∀ u, (G.deleteEdges (C : Set (Sym2 V))).IsNClique 3 u → R.IsNClique 3 u) := by
  classical
  let tri (p : V × V) : Finset V := {v,p.1,p.2}
  let E := M.image fun p => s(p.1,p.2)
  let spokes := Q.image fun x => s(v,x)
  let C := E ∪ spokes
  let H := G.deleteEdges ({e | v ∈ e} ∪ (E : Set (Sym2 V)))
  have hmtri (p) (hp : p ∈ M) : G.IsNClique 3 (tri p) :=
    SimpleGraph.is3Clique_triple_iff.mpr (hM p hp)
  have subsingle (p) (hp : p ∈ M) (q) (hq : q ∈ M) (hne : p ≠ q)
      (x) (hx : x ∈ tri p) (hy : x ∈ tri q) : x = v := by
    by_contra h
    have hx' : x ∈ ({p.1,p.2} : Finset V) := (Finset.mem_insert.mp hx).resolve_left h
    have hy' : x ∈ ({q.1,q.2} : Finset V) := (Finset.mem_insert.mp hy).resolve_left h
    exact Finset.disjoint_left.mp (hpair p hp q hq hne) hx' hy'
  have hcard : (M.image tri).card = M.card := by
    apply Finset.card_image_iff.mpr
    intro p hp q hq heq
    by_contra hne
    have hx : p.1 ∈ tri p := by simp [tri]
    exact (hM p hp).1.ne (subsingle p hp q hq hne p.1 hx (heq ▸ hx)).symm
  refine ⟨SimpleGraph.deleteEdges_le _, M.image tri, C, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro t ht
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
      exact hmtri p hp
    · intro t ht u hu hne
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hu
      apply Finset.card_le_one.mpr
      intro x hx y hy
      have hd : p ≠ q := fun he => hne (congrArg tri he)
      obtain ⟨hx₁,hx₂⟩ := Finset.mem_inter.mp hx
      obtain ⟨hy₁,hy₂⟩ := Finset.mem_inter.mp hy
      exact (subsingle p hp q hq hd _ hx₁ hx₂).trans (subsingle p hp q hq hd _ hy₁ hy₂).symm
  · rw [hcard]
    have he : E.card ≤ M.card := Finset.card_image_le
    have hs : spokes.card ≤ Q.card := Finset.card_image_le
    have hc : C.card ≤ E.card + spokes.card := Finset.card_union_le _ _
    omega
  · intro e he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
      exact (hM p hp).2.2
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
      exact hQ x hx
  · intro t ht u hu
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ht
    apply small_overlap (H := H) _ hu
    intro x hx y hy hne hxy
    apply (SimpleGraph.deleteEdges_adj.mp hxy).2
    have he : s(p.1,p.2) ∈ E := Finset.mem_image_of_mem _ hp
    simp only [tri,Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      simp_all [Set.mem_union, Sym2.mem_iff, Sym2.eq_swap]
  · intro u hu
    have hadj x (hx : x ∈ u) y (hy : y ∈ u) (hne : x ≠ y) :=
      SimpleGraph.deleteEdges_adj.mp (hu.isClique hx hy hne)
    have hv : v ∉ u := by
      intro hv
      obtain ⟨x,y,rfl⟩ := otherTwo hu.card_eq hv
      obtain ⟨hvx,hvy,hxy⟩ := SimpleGraph.is3Clique_triple_iff.mp hu
      obtain ⟨hvx,hvx'⟩ := SimpleGraph.deleteEdges_adj.mp hvx
      obtain ⟨hvy,hvy'⟩ := SimpleGraph.deleteEdges_adj.mp hvy
      obtain ⟨hxy,hxy'⟩ := SimpleGraph.deleteEdges_adj.mp hxy
      rcases hcover x y hvx hvy hxy with hx | hy | h | h
      · exact hvx' (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
      · exact hvy' (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))
      · exact hxy' (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))
      · have he : s(y,x) ∈ E := Finset.mem_image_of_mem _ h
        exact hxy' (Finset.mem_union_left _ ((show s(y,x) = s(x,y) from Sym2.eq_swap) ▸ he))
    refine ⟨?_, hu.card_eq⟩
    intro x hx y hy hne
    obtain ⟨hxy,hno⟩ := hadj x hx y hy hne
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨hxy,?_⟩
    rintro (hvxy | he)
    · rcases Sym2.mem_iff.mp hvxy with rfl | rfl
      · exact hv hx
      · exact hv hy
    · exact hno (Finset.mem_union_left _ he)


variable {a b : V}

lemma third_of_edge {u : Finset V} (hu : G.IsNClique 3 u) (hab : a ≠ b)
    (ha : a ∈ u) (hb : b ∈ u) : ∃ c ∈ u, c ∈ G.commonNeighbors a b := by
  have hc : ({a,b} : Finset V).card < u.card := by
    have h := hu.card_eq
    have := (Finset.card_le_two : ({a,b} : Finset V).card ≤ 2)
    omega
  obtain ⟨c,hc,hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  have hac : a ≠ c := by rintro rfl; simp at hout
  have hbc : b ≠ c := by rintro rfl; simp at hout
  exact ⟨c,hc,hu.isClique ha hc hac,hu.isClique hb hc hbc⟩

omit [DecidableEq V] in
lemma delete_lt (D : Set (Sym2 V)) (hab : G.Adj a b) (hD : s(a,b) ∈ D) :
    G.deleteEdges D < G := by
  apply lt_of_le_of_ne (SimpleGraph.deleteEdges_le _)
  intro he
  have h : (G.deleteEdges D).Adj a b := he.symm ▸ hab
  exact (SimpleGraph.deleteEdges_adj.mp h).2 hD

theorem noTriangle (hab : G.Adj a b) (hn : ¬ (G.commonNeighbors a b).Nonempty) :
    (let R : SimpleGraph V := (G.deleteEdges ({s(a,b)} : Set (Sym2 V)))
    R ≤ G ∧ ∃ (P : Finset (Finset V)) (C : Finset (Sym2 V)),
      IsEdgeDisjointTrianglePacking G P ∧ C.card ≤ 2*P.card ∧
      (∀ e ∈ C, e ∈ G.edgeSet) ∧
      (∀ t ∈ P, ∀ u, R.IsNClique 3 u → (t ∩ u).card ≤ 1) ∧
      ∀ u, (G.deleteEdges (C : Set (Sym2 V))).IsNClique 3 u → R.IsNClique 3 u) := by
  classical
  refine ⟨SimpleGraph.deleteEdges_le _,∅,∅, by simp [OMA.S_erdos_167.IsEdgeDisjointTrianglePacking],
    by simp, by simp, by simp, ?_⟩
  intro u hu
  have hG : G.IsNClique 3 u := ⟨hu.isClique.mono (SimpleGraph.deleteEdges_le _),hu.card_eq⟩
  have hnab : ¬ (a ∈ u ∧ b ∈ u) := by
    rintro ⟨ha,hb⟩
    obtain ⟨c,_,hc⟩ := third_of_edge hG hab.ne ha hb
    exact hn ⟨c,hc⟩
  refine ⟨?_,hu.card_eq⟩
  intro x hx y hy hne
  refine SimpleGraph.deleteEdges_adj.mpr ⟨hG.isClique hx hy hne,?_⟩
  intro he
  rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp he) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hnab ⟨hx,hy⟩
  · exact hnab ⟨hy,hx⟩

lemma thin_step [Fintype V] (hab : G.Adj a b) (hs : (G.commonNeighbors a b).ncard ≤ 1) :
    ∃ H < G, (let R : SimpleGraph V := H
    R ≤ G ∧ ∃ (P : Finset (Finset V)) (C : Finset (Sym2 V)),
      IsEdgeDisjointTrianglePacking G P ∧ C.card ≤ 2*P.card ∧
      (∀ e ∈ C, e ∈ G.edgeSet) ∧
      (∀ t ∈ P, ∀ u, R.IsNClique 3 u → (t ∩ u).card ≤ 1) ∧
      ∀ u, (G.deleteEdges (C : Set (Sym2 V))).IsNClique 3 u → R.IsNClique 3 u) := by
  classical
  by_cases hn : (G.commonNeighbors a b).Nonempty
  · obtain ⟨c,hc⟩ := hn
    have hac : G.Adj a c := hc.1
    have hbc : G.Adj b c := hc.2
    have ht := SimpleGraph.is3Clique_triple_iff.mpr ⟨hab,hac,hbc⟩
    have huq (u) (hu : G.IsNClique 3 u) (ha : a ∈ u) (hb : b ∈ u) : c ∈ u := by
      obtain ⟨d,hd,hdb⟩ := third_of_edge hu hab.ne ha hb
      have he := (Set.ncard_le_one_iff_subsingleton.mp hs) hdb hc
      exact he ▸ hd
    exact ⟨_,delete_lt _ hab (by simp),uniqueTriangle a b c hab.ne hac.ne hbc.ne ht huq⟩
  · exact ⟨_,delete_lt _ hab (by simp),noTriangle hab hn⟩


end

/-- The local assertion proved in the path decomposition, phrased directly
in the vertex set of the original graph. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V),
    (∃ w, G.Adj v w) →
    (∀ x y, G.Adj x y → 2 ≤ (G.commonNeighbors x y).ncard) →
    ({w : V | G.Adj v w ∧ 3 ≤ (G.commonNeighbors v w).ncard} : Set V).ncard ≤ 4 →
    ∃ (M : Finset (V × V)) (Q : Finset V),
      (∀ p ∈ M, G.Adj v p.1 ∧ G.Adj v p.2 ∧ G.Adj p.1 p.2) ∧
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → Disjoint ({p.1,p.2} : Finset V) {q.1,q.2}) ∧
      (∀ x ∈ Q, G.Adj v x) ∧ Q.card ≤ M.card ∧
      ∀ x y, G.Adj v x → G.Adj v y → G.Adj x y →
        x ∈ Q ∨ y ∈ Q ∨ (x,y) ∈ M ∨ (y,x) ∈ M

/-- The remaining packing-cover question, restricted to graphs in which
every nonisolated vertex has at least five edges in three or more triangles. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (∀ x y, G.Adj x y → 2 ≤ (G.commonNeighbors x y).ncard) →
    (∀ v, (∃ w, G.Adj v w) →
      5 ≤ ({w : V | G.Adj v w ∧ 3 ≤ (G.commonNeighbors v w).ncard} : Set V).ncard) →
    ∃ (T : Finset (Finset V)) (F : Finset (Sym2 V)),
      IsEdgeDisjointTrianglePacking G T ∧ F.card ≤ 2 * T.card ∧
      (∀ e ∈ F, e ∈ G.edgeSet) ∧ (G.deleteEdges (F : Set (Sym2 V))).CliqueFree 3

theorem main : H1 → H2 → type_of% @OMA.S_erdos_167.main := by
  intro hsparse hdense
  intro V _ _ G
  classical
  change (∀ k : ℕ, (∀ T : Finset (Finset V), IsEdgeDisjointTrianglePacking G T → T.card ≤ k) →
    ∃ F : Finset (Sym2 V), F.card ≤ 2*k ∧ (∀ e ∈ F, e ∈ G.edgeSet) ∧
      (G.deleteEdges (F : Set (Sym2 V))).CliqueFree 3)
  induction G using WellFoundedLT.induction with
  | ind G ih =>
    by_cases allTwo : ∀ x y, G.Adj x y → 2 ≤ (G.commonNeighbors x y).ncard
    · by_cases allFive : ∀ v, (∃ w, G.Adj v w) →
          5 ≤ ({w : V | G.Adj v w ∧ 3 ≤ (G.commonNeighbors v w).ncard} : Set V).ncard
      · obtain ⟨T,F,hT,hF,he,hfree⟩ := hdense G allTwo allFive
        intro k hk
        have ht := hk T hT
        exact ⟨F,by omega,he,hfree⟩
      · push Not at allFive
        obtain ⟨v,hv,hsmall⟩ := allFive
        obtain ⟨M,Q,hm,hpair,hq,hnum,hcov⟩ := hsparse G v hv allTwo (by omega)
        obtain ⟨w,hw⟩ := hv
        apply lift_reduction (ofLink v M Q hm hpair hq hnum hcov)
        apply ih
        exact delete_lt _ hw (Or.inl (by simp [Sym2.mem_iff]))
    · push Not at allTwo
      obtain ⟨a,b,hab,hsmall⟩ := allTwo
      obtain ⟨H,hlt,D⟩ := thin_step hab (by omega)
      exact lift_reduction D (ih H hlt)

end OMA.R_erdos_167_R2
