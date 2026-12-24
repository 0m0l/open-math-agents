import OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R2_H1_R1_H1_R1
import Mathlib

/-!
# Saving a path at a separating vertex

For H2 of @zxcipo753's https://github.com/lefttosolve2/open-math-agents/pull/287217.
Remove the pendant edge on the right. If its path survives, count incidences
modulo two to find a second right endpoint. Split a left path at the cut
and extend the two pieces separately. Three indexed paths become two.

The leaf, concatenation, and fusion lemmas and part of the embedding argument
are adapted from @csjune's proof of R2.H1.R1.H2, Git blob
623599c38a4c379d987cf88ca1c98119411c1ff2.
https://github.com/lefttosolve2/open-math-agents/blob/14643411a09097b5da3c98744031b85ab11b9fab/proofs/opg-decomposing-a-connected-graph-into-paths.R2.H1.R1.H2.lean
The walk projection follows @Air-crypto's R2 reduction in PR #172698.
-/

open SimpleGraph OMA.S_opg_decomposing_a_connected_graph_into_paths
open scoped Sym2

open private OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star from
  OMAReductions.R_opg_decomposing_a_connected_graph_into_paths_R2

namespace GallaiJoin

private theorem leaf_edge {V : Type} {F : SimpleGraph V} {l r z : V}
    (neighbor : ∀ v, F.Adj l v → v = r) (p : F.Walk l z) (hz : z ≠ l) :
    s(l,r) ∈ p.edges := by
  cases p with
  | nil => exact (hz rfl).elim
  | cons step tail =>
    have eq := neighbor _ step
    simp [Walk.edges_cons,eq]

/-- Orient the unique path containing a pendant edge from the leaf. Cutting an
interior visit in two would force both pieces to use that very edge. -/
private theorem orient_leaf {V : Type} {F : SimpleGraph V} {l r x y : V}
    (neighbor : ∀ v, F.Adj l v → v = r) (p : F.Walk x y) (hp : p.IsPath)
    (edge : s(l,r) ∈ p.edges) :
    ∃ (z : V) (w : F.Walk l z), w.IsPath ∧ ∀ e, e ∈ w.edges ↔ e ∈ p.edges := by
  classical
  have hit := p.fst_mem_support_of_mem_edges edge
  by_cases hx : x = l
  · subst x
    exact ⟨y,p,hp,fun _ => Iff.rfl⟩
  by_cases hy : y = l
  · subst y
    exact ⟨x,p.reverse,hp.reverse,by simp⟩
  have left := leaf_edge neighbor (p.takeUntil l hit).reverse hx
  have right := leaf_edge neighbor (p.dropUntil l hit) hy
  exact ((hp.isTrail.disjoint_edges_takeUntil_dropUntil hit) (by simpa using left) right).elim

private theorem append_paths {V : Type} {F : SimpleGraph V} {x l y : V}
    (p : F.Walk x l) (q : F.Walk l y) (hp : p.IsPath) (hq : q.IsPath)
    (meet : ∀ v, v ∈ p.support → v ∈ q.support → v = l) : (p.append q).IsPath := by
  rw [Walk.isPath_def,Walk.support_append,List.nodup_append']
  have qr := hq.support_nodup
  rw [←q.cons_tail_support,List.nodup_cons] at qr
  refine ⟨hp.support_nodup,qr.2,?_⟩
  intro v hv hqv
  have mem : v ∈ q.support := by rw [←q.cons_tail_support]; exact List.mem_cons_of_mem _ hqv
  exact qr.1 (meet v hv mem ▸ hqv)

/-- Replace two members of a path decomposition by one simple path covering
exactly their combined edges. Other paths, including trivial paths, keep their indices. -/
private theorem fuse {V A : Type} [Fintype A] {F : SimpleGraph V}
    (P : A → Σ u v : V, F.Walk u v) (hp : ∀ a, (P a).2.2.IsPath)
    (cover : ∀ e ∈ F.edgeSet, ∃! a, e ∈ (P a).2.2.edges)
    (i j : A) (distinct : i ≠ j) (w : Σ u v : V, F.Walk u v) (hw : w.2.2.IsPath)
    (joined : ∀ e, e ∈ w.2.2.edges ↔ e ∈ (P i).2.2.edges ∨ e ∈ (P j).2.2.edges) :
    ∃ b, b+1 = Fintype.card A ∧ HasPathDecomposition F b := by
  classical
  let B := {x : A // x ≠ j}
  let Q (b : B) := if b.val = i then w else P b.val
  have kept (b : B) (h : b.val ≠ i) : Q b = P b.val := if_neg h
  have replaced (b : B) (h : b.val = i) : Q b = w := if_pos h
  have permits (b : B) (e : Sym2 V) : e ∈ (Q b).2.2.edges ↔
      e ∈ (P b.val).2.2.edges ∨ b.val = i ∧ e ∈ (P j).2.2.edges := by
    by_cases eq : b.val = i
    · rw [replaced b eq,eq]
      simpa only [true_and] using joined e
    · rw [kept b eq]
      simp only [eq,false_and,or_false]
  have path (b : B) : (Q b).2.2.IsPath := by
    by_cases eq : b.val = i
    · rwa [replaced b eq]
    · rw [kept b eq]; exact hp _
  have own (e : Sym2 V) (he : e ∈ F.edgeSet) : ∃! b, e ∈ (Q b).2.2.edges := by
    obtain ⟨a,ha,un⟩ := cover e he
    by_cases hj : a = j
    · subst a
      refine ⟨⟨i,distinct⟩,(permits _ e).mpr (Or.inr ⟨rfl,ha⟩),?_⟩
      intro c hc
      rcases (permits c e).mp hc with h | ⟨h,_⟩
      · exact (c.property (un _ h)).elim
      · exact Subtype.ext h
    · refine ⟨⟨a,hj⟩,(permits _ e).mpr (Or.inl ha),?_⟩
      intro c hc
      rcases (permits c e).mp hc with h | ⟨_,h⟩
      · exact Subtype.ext (un _ h)
      · exact (hj (un _ h).symm).elim
  have card : Fintype.card B+1 = Fintype.card A := by
    have pos := Fintype.card_pos_iff.mpr (show Nonempty A from ⟨j⟩)
    change Fintype.card {x : A // ¬x=j}+1 = _
    rw [Fintype.card_subtype_compl]
    simp only [Fintype.card_unique]
    omega
  let E := (Fintype.equivFin B).symm
  refine ⟨_,card,fun z => Q (E z),fun z => path _,?_⟩
  intro e he
  obtain ⟨u,hu,unique⟩ := own e he
  refine ⟨E.symm u,?_,?_⟩
  · change e ∈ (Q (E (E.symm u))).2.2.edges
    rwa [E.apply_symm_apply]
  · intro z hz
    apply E.injective
    rw [E.apply_symm_apply]
    exact unique _ hz

private abbrev Hub {V : Type} (G : SimpleGraph V) (r : V) :=
  OMA.R_opg_decomposing_a_connected_graph_into_paths_R2.star (I := Fin 1) G r

private abbrev Piece {V : Type} (G : SimpleGraph V) := Σ u v : V, G.Walk u v

private def Placed {V I : Type} {G : SimpleGraph V} (P : I → Piece G) : Prop :=
  (∀ i, (P i).2.2.IsPath) ∧ ∀ e ∈ G.edgeSet, ∃! i, e ∈ (P i).2.2.edges

-- The projection below specializes @Air-crypto's no_hub_walk to one copy.
-- https://github.com/lefttosolve2/open-math-agents/blob/c5114f7bc874f43077687d7acef37956577dcbc6/reductions/opg-decomposing-a-connected-graph-into-paths.R2.lean
-- Source blob 0a76687771ad48296e721334e626bdee89eeb16f, Apache-2.0.
private def pinOne {V : Type} (u : V) : Option (Fin 1 × V) := some (0,u)

private theorem stripCore {V : Type} {G : SimpleGraph V} {x : V}
    {u v : Option (Fin 1 × V)} (p : (Hub G x).Walk u v) (h : none ∉ p.support) :
    ∃ (a b : V) (q : G.Walk a b), u = pinOne a ∧
      p.edges = q.edges.map (Sym2.map pinOne) ∧ p.support = q.support.map pinOne := by
  induction p with
  | nil =>
    rename_i u
    rcases u with _ | ⟨i,a⟩
    · exact (h (by simp)).elim
    · have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact ⟨a,a,.nil,rfl,rfl,rfl⟩
  | @cons u w v huv p ih =>
    obtain ⟨a,b,q,rfl,he,hs⟩ := ih (fun hn => h (by simp [Walk.support_cons,hn]))
    rcases u with _ | ⟨j,z⟩
    · exact (h (by simp)).elim
    · change j = 0 ∧ G.Adj z a at huv
      obtain ⟨rfl,hza⟩ := huv
      refine ⟨z,b,.cons hza q,rfl,?_,?_⟩
      · change s(pinOne z,pinOne a) :: p.edges =
          s(pinOne z,pinOne a) :: q.edges.map (Sym2.map pinOne)
        exact congrArg (List.cons _) he
      · change pinOne z :: p.support = pinOne z :: q.support.map pinOne
        exact congrArg (List.cons _) hs

private theorem pinOne_inj {V : Type} : Function.Injective (@pinOne V) := by
  intro a b h
  exact congrArg Prod.snd (Option.some.inj h)

/-- When the path uses the pendant edge, orient it out of the leaf and
remove its first step. Every other nontrivial path lies in the copy of G. -/
private theorem stripPiece {V : Type} {G : SimpleGraph V} {x : V}
    {u v : Option (Fin 1 × V)} (p : (Hub G x).Walk u v) (hp : p.IsPath) :
    ∃ q : Piece G, q.2.2.IsPath ∧
      (∀ e, e ∈ q.2.2.edges ↔ Sym2.map pinOne e ∈ p.edges) ∧
      (s(none,pinOne x) ∈ p.edges → q.1 = x) := by
  classical
  have neighbor : ∀ w, (Hub G x).Adj none w → w = pinOne x := by
    rintro (_ | ⟨i,z⟩) hz
    · exact False.elim hz
    · change z = x at hz
      have hi : i = 0 := Subsingleton.elim _ _
      rw [hz,hi]
      rfl
  by_cases edge : s(none,pinOne x) ∈ p.edges
  · obtain ⟨z,w,hw,hw'⟩ := orient_leaf neighbor p hp edge
    cases w with
    | nil => simpa using (hw' _).mpr edge
    | @cons _ y _ step tail =>
      obtain ⟨ht,hn⟩ := (Walk.cons_isPath_iff step tail).mp hw
      obtain ⟨a,b,q,rfl,he,hs⟩ := stripCore tail hn
      have hax : a = x := step
      have hq := q.isPath_def.mpr (List.Nodup.of_map pinOne (hs ▸ ht.support_nodup))
      refine ⟨⟨a,b,q⟩,hq,?_,fun _ => hax⟩
      intro e
      have ne : Sym2.map pinOne e ≠ s(none,pinOne a) := by
        induction e using Sym2.ind with | h c d =>
        intro hh
        rw [Sym2.map_mk, Sym2.eq_iff] at hh
        rcases hh with ⟨hh,_⟩ | ⟨_,hh⟩ <;> cases hh
      rw [← hw', Walk.edges_cons, List.mem_cons, he, or_iff_right ne]
      exact (List.mem_map_of_injective (Sym2.map.injective pinOne_inj)).symm
  by_cases hit : none ∈ p.support
  · have hu : u = none := by
      by_contra hn
      apply edge
      apply p.edges_takeUntil_subset_edges hit
      simpa using leaf_edge neighbor (p.takeUntil none hit).reverse hn
    have hv : v = none := by
      by_contra hn
      exact edge (p.edges_dropUntil_subset_edges hit (leaf_edge neighbor (p.dropUntil none hit) hn))
    cases hp.nil_iff_eq.mpr (hu.trans hv.symm)
    exact ⟨⟨x,x,.nil⟩,.nil,by simp,fun _ => rfl⟩
  obtain ⟨a,b,q,_,he,hs⟩ := stripCore p hit
  have hq := q.isPath_def.mpr (List.Nodup.of_map pinOne (hs ▸ hp.support_nodup))
  refine ⟨⟨a,b,q⟩,hq,?_,fun h => (edge h).elim⟩
  intro e
  rw [he]
  exact (List.mem_map_of_injective (Sym2.map.injective pinOne_inj)).symm

private theorem stripHub {V : Type} {G : SimpleGraph V} {k : ℕ} (x : V)
    (h : HasPathDecomposition (Hub G x) k) :
    ∃ (P : Fin k → Piece G), Placed P ∧ ∃ i, (P i).1 = x := by
  obtain ⟨Q,hQ,cover⟩ := h
  choose P path traces root using fun i => stripPiece (Q i).2.2 (hQ i)
  refine ⟨P,⟨path,?_⟩,?_⟩
  · intro e he
    have mem : Sym2.map pinOne e ∈ (Hub G x).edgeSet := by
      induction e using Sym2.ind with | h a b =>
      exact ⟨rfl,he⟩
    obtain ⟨i,hi,unique⟩ := cover _ mem
    exact ⟨i,(traces i e).mpr hi,fun j hj => unique j ((traces j e).mp hj)⟩
  · obtain ⟨i,hi,_⟩ := cover s(none,pinOne x) rfl
    exact ⟨i,root i hi⟩

/-- In characteristic two, each visit to an internal vertex cancels itself.
Only the endpoints contribute to the incidence sum. -/
private theorem secondEnd {V : Type} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (P : Fin k → Piece G) (h : Placed P) (x : V) (ev : Even (G.neighborSet x).ncard)
    (i : Fin k) (hi : (P i).1 = x) (hn : (P i).2.1 ≠ x) :
    ∃ j, j ≠ i ∧ ((P j).1 = x ∨ (P j).2.1 = x) := by
  classical
  let w (e : Sym2 V) : ZMod 2 := if x ∈ e then 1 else 0
  let a (v : V) : ZMod 2 := if x = v then 1 else 0
  have two : (1 : ZMod 2) + 1 = 0 := by decide
  have walk {u v : V} (p : G.Walk u v) : (p.edges.map w).sum = a u + a v := by
    induction p with
    | nil =>
      simp only [Walk.edges_nil, List.map_nil, List.sum_nil]
      unfold a
      split <;> simp [two]
    | @cons u z v e p ih =>
      rw [Walk.edges_cons, List.map_cons, List.sum_cons, ih]
      by_cases hu : x = u
      · subst u
        simp [w, a, Sym2.mem_iff, e.ne]
      · by_cases hz : x = z
        · subst z
          simp [w, a, Sym2.mem_iff, hu, ← add_assoc, two]
        · simp [w, a, Sym2.mem_iff, hu, hz]
  let E (j : Fin k) := (P j).2.2.edges.toFinset
  have mem (j : Fin k) (e : Sym2 V) : e ∈ E j ↔ e ∈ (P j).2.2.edges :=
    List.mem_toFinset
  have disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin k))) E := by
    intro j _ l _ hjl
    apply Finset.disjoint_left.mpr
    intro e hj hl
    have hj' := (mem j e).mp hj
    exact hjl ((h.2 e ((P j).2.2.edges_subset_edgeSet hj')).unique hj' ((mem l e).mp hl))
  have union : Finset.univ.biUnion E = G.edgeFinset := by
    ext e
    rw [Finset.mem_biUnion, G.mem_edgeFinset]
    constructor
    · rintro ⟨j, _, hj⟩
      exact (P j).2.2.edges_subset_edgeSet ((mem j e).mp hj)
    · intro he
      obtain ⟨j,hj,_⟩ := h.2 e he
      exact ⟨j, Finset.mem_univ _, (mem j e).mpr hj⟩
  have total : G.edgeFinset.sum w = 0 := by
    unfold w
    rw [Finset.sum_boole, ← G.incidenceFinset_eq_filter, G.card_incidenceFinset_eq_degree,
      ← G.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard, ZMod.natCast_eq_zero_iff]
    exact even_iff_two_dvd.mp ev
  have piece (j : Fin k) : (E j).sum w = a (P j).1 + a (P j).2.1 :=
    (List.sum_toFinset w (h.1 j).isTrail.edges_nodup).trans (walk _)
  rw [← union, Finset.sum_biUnion disj] at total
  by_contra no
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at total
  · rw [piece] at total
    simp [a, hi, Ne.symm hn] at total
  · intro j _ hj
    have hx : (P j).1 ≠ x := fun h' => no ⟨j,hj,Or.inl h'⟩
    have hy : (P j).2.1 ≠ x := fun h' => no ⟨j,hj,Or.inr h'⟩
    rw [piece]
    simp [a,Ne.symm hx,Ne.symm hy]

private def carry {U V : Type} {H : SimpleGraph U} {G : SimpleGraph V}
    (f : H ↪g G) (p : Piece H) : Piece G :=
  ⟨f p.1, f p.2.1, p.2.2.map f.toHom⟩

private theorem carry_edges {U V : Type} {H : SimpleGraph U} {G : SimpleGraph V}
    (f : H ↪g G) (p : Piece H) (e : Sym2 V) :
    e ∈ (carry f p).2.2.edges ↔ ∃ a ∈ p.2.2.edges, Sym2.map f a = e := by
  change e ∈ (p.2.2.map f.toHom).edges ↔ _
  rw [Walk.edges_map]
  exact List.mem_map

/-- Transport both path families. Injectivity recovers ownership within a
side, and edge disjointness excludes an owner from the other side. -/
private theorem transfer {U V W I J : Type} {A : SimpleGraph U} {B : SimpleGraph V}
    {G : SimpleGraph W} (f : A ↪g G) (g : B ↪g G)
    (P : I → Piece A) (Q : J → Piece B) (hp : Placed P) (hq : Placed Q)
    (cov : ∀ e ∈ G.edgeSet, (∃ a ∈ A.edgeSet, Sym2.map f a = e) ∨
      (∃ b ∈ B.edgeSet, Sym2.map g b = e))
    (dis : ∀ a ∈ A.edgeSet, ∀ b ∈ B.edgeSet, Sym2.map f a ≠ Sym2.map g b) :
    Placed (Sum.elim (fun i => carry f (P i)) (fun j => carry g (Q j))) := by
  constructor
  · rintro (i | j)
    · change ((P i).2.2.map f.toHom).IsPath
      exact Walk.IsPath.map f.injective (hp.1 i)
    · change ((Q j).2.2.map g.toHom).IsPath
      exact Walk.IsPath.map g.injective (hq.1 j)
  intro e he
  rcases cov e he with ⟨a,ha,ea⟩ | ⟨b,hb,eb⟩
  · obtain ⟨i,hi,un⟩ := hp.2 a ha
    refine ⟨Sum.inl i,(carry_edges f (P i) e).mpr ⟨a,hi,ea⟩,?_⟩
    rintro (k | j) h
    · obtain ⟨t,ht,et⟩ := (carry_edges f (P k) e).mp h
      obtain rfl := Sym2.map.injective f.injective (ea.trans et.symm)
      exact congrArg Sum.inl (un k ht)
    · obtain ⟨t,ht,et⟩ := (carry_edges g (Q j) e).mp h
      exact (dis a ha t ((Q j).2.2.edges_subset_edgeSet ht) (ea.trans et.symm)).elim
  · obtain ⟨j,hj,un⟩ := hq.2 b hb
    refine ⟨Sum.inr j,(carry_edges g (Q j) e).mpr ⟨b,hj,eb⟩,?_⟩
    rintro (i | k) h
    · obtain ⟨t,ht,et⟩ := (carry_edges f (P i) e).mp h
      exact (dis t ((P i).2.2.edges_subset_edgeSet ht) b hb (et.trans eb.symm)).elim
    · obtain ⟨t,ht,et⟩ := (carry_edges g (Q k) e).mp h
      obtain rfl := Sym2.map.injective g.injective (eb.trans et.symm)
      exact congrArg Sum.inr (un k ht)

/-- Give the left block the pendant vertex and embed the right block unchanged.
The endpoint cases for the pendant edge follow the side construction of @csjune
in proofs/opg-decomposing-a-connected-graph-into-paths.R2.H1.R1.H2.lean. -/
private theorem sides {V : Type} (G : SimpleGraph V) (A B : Set V) (x r : V)
    (hr : r ∈ A) (hx : x ∈ B) (meet : A ∩ B = {x})
    (inside : ∀ a b, G.Adj a b → (a ∈ A ∧ b ∈ A) ∨ (a ∈ B ∧ b ∈ B))
    (adj : ∃ a ∈ A, G.Adj x a) :
    ∃ (f : Hub (G.induce A) ⟨r,hr⟩ ↪g Hub G r) (g : G.induce B ↪g Hub G r),
      (∀ e ∈ (Hub G r).edgeSet,
        (∃ a ∈ (Hub (G.induce A) ⟨r,hr⟩).edgeSet, Sym2.map f a = e) ∨
        (∃ b ∈ (G.induce B).edgeSet, Sym2.map g b = e)) ∧
      (∀ a ∈ (Hub (G.induce A) ⟨r,hr⟩).edgeSet, ∀ b ∈ (G.induce B).edgeSet,
        Sym2.map f a ≠ Sym2.map g b) ∧
      (∀ u v, f u = g v → g v = g ⟨x,hx⟩) ∧
      ∃ u v, (Hub (G.induce A) ⟨r,hr⟩).Adj u v ∧ f u = g ⟨x,hx⟩ := by
  let f : Hub (G.induce A) ⟨r,hr⟩ ↪g Hub G r := {
    toFun := Option.map fun p => (p.1,p.2.val)
    inj' := by
      rintro (_ | ⟨i,u⟩) (_ | ⟨j,v⟩) <;> simp [Subtype.ext_iff]
    map_rel_iff' := by
      rintro (_ | ⟨i,u⟩) (_ | ⟨j,v⟩)
      · exact Iff.rfl
      · change v.val = r ↔ v = ⟨r,hr⟩
        rw [Subtype.ext_iff]
      · change u.val = r ↔ u = ⟨r,hr⟩
        rw [Subtype.ext_iff]
      · exact Iff.rfl }
  let g : G.induce B ↪g Hub G r := {
    toFun := fun v => some (0,v.val)
    inj' := by
      intro u v h
      exact Subtype.ext (congrArg Prod.snd (Option.some.inj h))
    map_rel_iff' := by
      intro u v
      exact ⟨fun h => h.2, fun h => ⟨rfl,h⟩⟩ }
  have overlap : ∀ u v, f u = g v → g v = g ⟨x,hx⟩ := by
    rintro (_ | ⟨i,u⟩) v h
    · cases h
    have eq : u.val = v.val := congrArg Prod.snd (Option.some.inj h)
    apply congrArg g
    apply Subtype.ext
    change v.val ∈ ({x} : Set V)
    rw [←meet]
    exact ⟨eq ▸ u.property, v.property⟩
  refine ⟨f,g,?_,?_,overlap,?_⟩
  · intro e
    refine Sym2.inductionOn e (fun u v h => ?_)
    rcases u with _ | ⟨i,u⟩ <;> rcases v with _ | ⟨j,v⟩
    · exact False.elim h
    · change v = r at h
      subst v
      exact Or.inl ⟨s(none,some (j,⟨r,hr⟩)),rfl,rfl⟩
    · change u = r at h
      subst u
      exact Or.inl ⟨s(some (i,⟨r,hr⟩),none),rfl,rfl⟩
    · change i = j ∧ G.Adj u v at h
      obtain ⟨rfl,h⟩ := h
      rcases inside _ _ h with ⟨hu,hv⟩ | ⟨hu,hv⟩
      · exact Or.inl ⟨s(some (i,⟨u,hu⟩),some (i,⟨v,hv⟩)),⟨rfl,h⟩,rfl⟩
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        exact Or.inr ⟨s(⟨u,hu⟩,⟨v,hv⟩),h,rfl⟩
  · intro a _ b
    refine Sym2.inductionOn b (fun u v h eq => ?_)
    have hit (z : B) (hz : z ∈ s(u,v)) : g z = g ⟨x,hx⟩ := by
      have mem : g z ∈ Sym2.map f a := eq.symm ▸ Sym2.mem_map.mpr ⟨z,hz,rfl⟩
      obtain ⟨t,_,ht⟩ := Sym2.mem_map.mp mem
      exact overlap t z ht
    change (G.induce B).Adj u v at h
    exact h.ne (g.injective ((hit u (Sym2.mem_mk_left ..)).trans
      (hit v (Sym2.mem_mk_right ..)).symm))
  · obtain ⟨a,ha,hxa⟩ := adj
    have hAx : x ∈ A := (show x ∈ A ∩ B by rw [meet]; simp).1
    exact ⟨some (0,⟨x,hAx⟩),some (0,⟨a,ha⟩),⟨rfl,hxa⟩,rfl⟩

/-- Replace three pieces by two edge-disjoint paths with the same union.
Keep the first two indices for the new paths and discard the third. -/
private theorem exchange {V I : Type} [Fintype I] {G : SimpleGraph V}
    (P : I → Piece G) (hp : Placed P) (i j k : I)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b : Piece G)
    (ha : a.2.2.IsPath) (hb : b.2.2.IsPath)
    (hd : List.Disjoint a.2.2.edges b.2.2.edges)
    (he : ∀ e, (e ∈ a.2.2.edges ∨ e ∈ b.2.2.edges) ↔
      (e ∈ (P i).2.2.edges ∨ e ∈ (P j).2.2.edges ∨ e ∈ (P k).2.2.edges)) :
    ∃ n, n+1 = Fintype.card I ∧ HasPathDecomposition G n := by
  classical
  let B := {x : I // x ≠ k}
  let Q (c : B) := if c.val = i then a else if c.val = j then b else P c.val
  have repA (c : B) (h : c.val = i) : Q c = a := if_pos h
  have notA (c : B) (h : c.val ≠ i) : Q c = (if c.val = j then b else P c.val) := if_neg h
  have repB (c : B) (h : c.val = j) : Q c = b :=
    (notA c (fun eq => hij (eq.symm.trans h))).trans (if_pos h)
  have kept (c : B) (hi : c.val ≠ i) (hj : c.val ≠ j) : Q c = P c.val :=
    (notA c hi).trans (if_neg hj)
  have path (c : B) : (Q c).2.2.IsPath := by
    by_cases hi : c.val = i
    · rwa [repA c hi]
    by_cases hj : c.val = j
    · rwa [repB c hj]
    rw [kept c hi hj]
    exact hp.1 _
  have own (e : Sym2 V) (hmem : e ∈ G.edgeSet) : ∃! c, e ∈ (Q c).2.2.edges := by
    obtain ⟨x,hx,un⟩ := hp.2 e hmem
    have outside (c : B) (hi : c.val ≠ i) (hj : c.val ≠ j) (hc : e ∈ (P c.val).2.2.edges) :
        ¬ (e ∈ a.2.2.edges ∨ e ∈ b.2.2.edges) := by
      have eq := un _ hc
      intro h
      rcases (he e).mp h with h | h | h
      · exact hi (eq.trans (un i h).symm)
      · exact hj (eq.trans (un j h).symm)
      · exact c.property (eq.trans (un k h).symm)
    by_cases h₁ : e ∈ a.2.2.edges
    · refine ⟨⟨i,hik⟩,?_,?_⟩
      · change e ∈ (Q ⟨i,hik⟩).2.2.edges
        rwa [repA ⟨i,hik⟩ rfl]
      intro c hc
      by_cases hi : c.val = i
      · exact Subtype.ext hi
      by_cases hj : c.val = j
      · rw [repB c hj] at hc
        exact (hd h₁ hc).elim
      rw [kept c hi hj] at hc
      exact (outside c hi hj hc (.inl h₁)).elim
    by_cases h₂ : e ∈ b.2.2.edges
    · refine ⟨⟨j,hjk⟩,?_,?_⟩
      · change e ∈ (Q ⟨j,hjk⟩).2.2.edges
        rwa [repB ⟨j,hjk⟩ rfl]
      intro c hc
      by_cases hi : c.val = i
      · rw [repA c hi] at hc
        exact (h₁ hc).elim
      by_cases hj : c.val = j
      · exact Subtype.ext hj
      rw [kept c hi hj] at hc
      exact (outside c hi hj hc (.inr h₂)).elim
    have hn : ¬(e ∈ (P i).2.2.edges ∨ e ∈ (P j).2.2.edges ∨ e ∈ (P k).2.2.edges) :=
      fun h => ((he e).mpr h).elim h₁ h₂
    have xi : x ≠ i := by rintro rfl; exact hn (.inl hx)
    have xj : x ≠ j := by rintro rfl; exact hn (.inr (.inl hx))
    have xk : x ≠ k := by rintro rfl; exact hn (.inr (.inr hx))
    refine ⟨⟨x,xk⟩,?_,?_⟩
    · change e ∈ (Q ⟨x,xk⟩).2.2.edges
      rw [kept ⟨x,xk⟩ xi xj]
      exact hx
    intro c hc
    by_cases hi : c.val = i
    · rw [repA c hi] at hc
      exact (h₁ hc).elim
    by_cases hj : c.val = j
    · rw [repB c hj] at hc
      exact (h₂ hc).elim
    rw [kept c hi hj] at hc
    exact Subtype.ext (un _ hc)
  have card : Fintype.card B+1 = Fintype.card I := by
    have pos := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨k⟩)
    change Fintype.card {x : I // ¬x=k}+1 = _
    rw [Fintype.card_subtype_compl]
    simp only [Fintype.card_unique]
    omega
  let E := (Fintype.equivFin B).symm
  refine ⟨_,card,fun z => Q (E z),fun z => path _,?_⟩
  intro e hmem
  obtain ⟨u,hu,unique⟩ := own e hmem
  refine ⟨E.symm u,?_,?_⟩
  · change e ∈ (Q (E (E.symm u))).2.2.edges
    rwa [E.apply_symm_apply]
  · intro z hz
    apply E.injective
    rw [E.apply_symm_apply]
    exact unique _ hz

/-- Split the path visiting the common vertex and send each of its halves out
along a different path. Reversal makes either endpoint of the third path usable. -/
private theorem splice {V : Type} {G : SimpleGraph V} (p q r : Piece G)
    (hp : p.2.2.IsPath) (hq : q.2.2.IsPath) (hr : r.2.2.IsPath)
    (x : V) (hx : x ∈ p.2.2.support) (hqx : q.1 = x)
    (hrx : r.1 = x ∨ r.2.1 = x)
    (mq : ∀ y, y ∈ p.2.2.support → y ∈ q.2.2.support → y = x)
    (mr : ∀ y, y ∈ p.2.2.support → y ∈ r.2.2.support → y = x)
    (dpq : List.Disjoint p.2.2.edges q.2.2.edges)
    (dpr : List.Disjoint p.2.2.edges r.2.2.edges)
    (dqr : List.Disjoint q.2.2.edges r.2.2.edges) :
    ∃ a b : Piece G, a.2.2.IsPath ∧ b.2.2.IsPath ∧
      List.Disjoint a.2.2.edges b.2.2.edges ∧
      ∀ e, (e ∈ a.2.2.edges ∨ e ∈ b.2.2.edges) ↔
        (e ∈ p.2.2.edges ∨ e ∈ q.2.2.edges ∨ e ∈ r.2.2.edges) := by
  classical
  obtain ⟨s, t, p⟩ := p
  obtain ⟨u, v, q⟩ := q
  obtain ⟨c, d, r⟩ := r
  dsimp only at *
  subst u
  obtain ⟨z, w, hw, he, hsu⟩ :
      ∃ (z : V) (w : G.Walk x z), w.IsPath ∧
        (∀ e, e ∈ w.edges ↔ e ∈ r.edges) ∧
        (∀ y, y ∈ w.support ↔ y ∈ r.support) := by
    rcases hrx with h | h
    · subst c
      exact ⟨d, r, hr, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩
    · subst d
      exact ⟨c, r.reverse, hr.reverse, by simp, by simp⟩
  let L := p.takeUntil x hx
  let R := p.dropUntil x hx
  have split (e : Sym2 V) : e ∈ p.edges ↔ e ∈ L.edges ∨ e ∈ R.edges := by
    have h := congrArg Walk.edges (p.take_spec hx)
    rw [← h, Walk.edges_append, List.mem_append]
  refine ⟨⟨s, v, L.append q⟩, ⟨t, z, R.reverse.append w⟩, ?_, ?_, ?_, ?_⟩
  · apply append_paths L q (hp.takeUntil hx) hq
    exact fun y hy ↦ mq y (p.support_takeUntil_subset_support hx hy)
  · apply append_paths R.reverse w (hp.dropUntil hx).reverse hw
    intro y hy hyw
    apply mr y (p.support_dropUntil_subset_support hx _) ((hsu y).mp hyw)
    simpa only [Walk.support_reverse, List.mem_reverse] using hy
  · change List.Disjoint (L.append q).edges (R.reverse.append w).edges
    intro e ha hb
    simp only [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at ha hb
    rcases ha with hl | hq'
    · rcases hb with hr' | hw'
      · exact hp.isTrail.disjoint_edges_takeUntil_dropUntil hx hl hr'
      · exact dpr ((split e).mpr (.inl hl)) ((he e).mp hw')
    · rcases hb with hr' | hw'
      · exact dpq ((split e).mpr (.inr hr')) hq'
      · exact dqr hq' ((he e).mp hw')
  · intro e
    change (e ∈ (L.append q).edges ∨ e ∈ (R.reverse.append w).edges) ↔ _
    simp only [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse, he, split]
    tauto

private theorem apart {V I : Type} {G : SimpleGraph V} {P : I → Piece G} (hp : Placed P)
    {i j : I} (h : i ≠ j) : List.Disjoint (P i).2.2.edges (P j).2.2.edges := by
  intro e he hf
  have edge : e ∈ G.edgeSet := by
    induction e using Sym2.ind with
    | h a b => exact (P i).2.2.adj_of_mem_edges he
  exact h ((hp.2 e edge).unique he hf)

/-- When the pendant path disappears entirely, keep the left path as it was.
Otherwise split that left path at the cut and spend each half on one right endpoint. -/
private theorem assemble {U V W : Type} [Fintype V] {A : SimpleGraph U} {B : SimpleGraph V}
    {G : SimpleGraph W} (f : A ↪g G) (g : B ↪g G) {m k : ℕ}
    (P : Fin m → Piece A) (Q : Fin k → Piece B) (hp : Placed P) (hq : Placed Q)
    (cov : ∀ e ∈ G.edgeSet, (∃ a ∈ A.edgeSet, Sym2.map f a = e) ∨
      (∃ b ∈ B.edgeSet, Sym2.map g b = e))
    (dis : ∀ a ∈ A.edgeSet, ∀ b ∈ B.edgeSet, Sym2.map f a ≠ Sym2.map g b)
    (x : V) (ev : Even (B.neighborSet x).ncard)
    (meet : ∀ u v, f u = g v → g v = g x)
    (adj : ∃ u v, A.Adj u v ∧ f u = g x)
    (j : Fin k) (hj : (Q j).1 = x) :
    ∃ n, n + 1 = m + k ∧ HasPathDecomposition G n := by
  classical
  let T : Fin m ⊕ Fin k → Piece G :=
    Sum.elim (fun i => carry f (P i)) (fun t => carry g (Q t))
  have ht : Placed T := transfer f g P Q hp hq cov dis
  obtain ⟨u,v,huv,hux⟩ := adj
  obtain ⟨i,hi,_⟩ := hp.2 s(u,v) huv
  let a : Fin m ⊕ Fin k := .inl i
  let b : Fin m ⊕ Fin k := .inr j
  have hab : a ≠ b := by simp [a,b]
  have start : (T b).1 = g x := congrArg g hj
  have result : ∃ n, n + 1 = Fintype.card (Fin m ⊕ Fin k) ∧ HasPathDecomposition G n := by
    by_cases short : (Q j).2.1 = x
    · have tailEnd : (T b).2.1 = g x := congrArg g short
      have empty : (T b).2.2.edges = [] :=
        Walk.edges_eq_nil.mpr ((ht.1 b).nil_iff_eq.mpr (start.trans tailEnd.symm))
      exact fuse T ht.1 ht.2 a b hab (T a) (ht.1 a) (by simp [empty])
    obtain ⟨t,htj,he⟩ := secondEnd Q hq x ev j hj short
    let c : Fin m ⊕ Fin k := .inr t
    have hac : a ≠ c := by simp [a,c]
    have hbc : b ≠ c := by simp [b,c,htj.symm]
    have ends : (T c).1 = g x ∨ (T c).2.1 = g x :=
      he.imp (congrArg g) (congrArg g)
    have hit : g x ∈ (T a).2.2.support := by
      change g x ∈ ((P i).2.2.map f.toHom).support
      rw [Walk.support_map]
      exact List.mem_map.mpr ⟨u,(P i).2.2.fst_mem_support_of_mem_edges hi,hux⟩
    have common (z : Fin k) (w : W) (hw : w ∈ (T a).2.2.support)
        (hz : w ∈ (T (.inr z)).2.2.support) : w = g x := by
      change w ∈ ((P i).2.2.map f.toHom).support at hw
      change w ∈ ((Q z).2.2.map g.toHom).support at hz
      rw [Walk.support_map] at hw hz
      obtain ⟨l,_,hl⟩ := List.mem_map.mp hw
      obtain ⟨r,_,hr⟩ := List.mem_map.mp hz
      exact hr.symm.trans (meet l r (hl.trans hr.symm))
    obtain ⟨p,q,hp',hq',hd,he'⟩ :=
      splice (T a) (T b) (T c) (ht.1 a) (ht.1 b) (ht.1 c) (g x) hit start ends
        (common j) (common t) (apart ht hab) (apart ht hac) (apart ht hbc)
    exact exchange T ht a b c hab hac hbc p q hp' hq' hd he'
  simpa only [Fintype.card_sum,Fintype.card_fin] using result

end GallaiJoin

open GallaiJoin

theorem OMA.solution : OMA.R_opg_decomposing_a_connected_graph_into_paths_R2_H1_R1_H1_R1.H2 := by
  classical
  intro V _ G A B x r hr hx _ meet inside adj ev m k left right
  obtain ⟨P,paths,cover⟩ := left
  obtain ⟨Q,hq,j,hj⟩ := stripHub (G := G.induce B) ⟨x,hx⟩ right
  obtain ⟨f,g,cov,dis,glued,edge⟩ := sides G A B x r hr hx meet inside adj
  exact assemble f g P Q ⟨paths,cover⟩ hq cov dis ⟨x,hx⟩ ev glued edge j hj
