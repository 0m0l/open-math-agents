import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# The cubic classification below order eighteen

Cubic degree forces even order, and triangle-freeness forces at least six vertices.
Relabel the graph on a finite ordinal and transport each census witness back to it.
-/


-- Reduction Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.H1.R1 of step Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H4.R1.H1
-- Credit: @pRizz

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1

open Finset SimpleGraph

section Color

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem incidence_image (hdeg : ∀ v, G.degree v = 3)
    {c : Sym2 V → Fin 3} (hc : (∀ v, Set.InjOn c ↑(G.incidenceFinset v))) (v : V) :
    (G.incidenceFinset v).image c = univ := by
  apply eq_univ_of_card
  rw [card_image_of_injOn (hc v), card_incidenceFinset_eq_degree, hdeg]
  decide

private theorem color_filter_card (hdeg : ∀ v, G.degree v = 3)
    {c : Sym2 V → Fin 3} (hc : (∀ v, Set.InjOn c ↑(G.incidenceFinset v))) (v : V) (i : Fin 3) :
    ((G.incidenceFinset v).filter (c · ≠ i)).card = 2 := by
  have himage : ((G.incidenceFinset v).filter (c · ≠ i)).image c = univ.erase i := by
    ext j
    simp only [mem_image, mem_filter, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨a, ⟨_, ha⟩, rfl⟩
      exact ha
    · intro hj
      have h : j ∈ (G.incidenceFinset v).image c := by rw [incidence_image G hdeg hc v]; simp
      obtain ⟨e, he, rfl⟩ := mem_image.mp h
      exact ⟨e, ⟨he, hj⟩, rfl⟩
  have hinj : Set.InjOn c ↑((G.incidenceFinset v).filter (c · ≠ i)) :=
    (hc v).mono (by simpa only [coe_subset] using filter_subset _ _)
  have hn : (univ.erase i : Finset (Fin 3)).card = 2 := by
    rw [card_erase_of_mem (mem_univ i)]
    decide
  have h := congrArg Finset.card himage
  rw [card_image_of_injOn hinj, hn] at h
  exact h

/-- A Tait coloring gives the two even sets excluded by the assignment. -/
private theorem two_even_sets_of_tait (hdeg : ∀ v, G.degree v = 3)
    {c : Sym2 V → Fin 3} (hc : (∀ v, Set.InjOn c ↑(G.incidenceFinset v))) :
    ∃ S T : Finset (Sym2 V), S ⊆ G.edgeFinset ∧ T ⊆ G.edgeFinset ∧
      S ∪ T = G.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧
      (∀ v, Even (T.filter (v ∈ ·)).card) := by
  let row (i : Fin 3) := G.edgeFinset.filter (c · ≠ i)
  have hrow (i : Fin 3) (v : V) : ((row i).filter (v ∈ ·)).card = 2 := by
    rw [show (row i).filter (v ∈ ·) = (G.incidenceFinset v).filter (c · ≠ i) by
      simp only [row, incidenceFinset_eq_filter, filter_filter, and_comm]]
    exact color_filter_card G hdeg hc v i
  refine ⟨row 0, row 1, filter_subset _ _, filter_subset _ _, ?_, ?_, ?_⟩
  · ext e
    simp only [row, mem_union, mem_filter]
    constructor
    · tauto
    · intro he
      by_cases h : c e = 0
      · exact Or.inr ⟨he, by simp [h]⟩
      · exact Or.inl ⟨he, h⟩
  · intro v
    rw [hrow]
    decide
  · intro v
    rw [hrow]
    decide

omit [DecidableEq V] in
/-- The degree-sum formula restricts the residual orders to the even ones. -/
private theorem even_vertex_count (hdeg : ∀ v, G.degree v = 3) : Even (Fintype.card V) := by
  have h := G.sum_degrees_eq_twice_card_edges
  simp only [hdeg, sum_const, card_univ, smul_eq_mul] at h
  exact ⟨G.edgeFinset.card - Fintype.card V, by omega⟩


end Color

private theorem neighbor_map {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {G : SimpleGraph X} {J : SimpleGraph Y}
    [DecidableRel G.Adj] [DecidableRel J.Adj] (e : G ≃g J) (v : X) :
    (G.neighborFinset v).map e.toEquiv.toEmbedding = J.neighborFinset (e v) := by
  ext w
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp h
    exact (J.mem_neighborFinset _ _).mpr (e.map_adj_iff.mpr ((G.mem_neighborFinset _ _).mp ha))
  · intro h
    refine Finset.mem_map.mpr ⟨e.symm w, (G.mem_neighborFinset _ _).mpr ?_, e.apply_symm_apply w⟩
    exact e.map_adj_iff.mp (by simpa using (J.mem_neighborFinset _ _).mp h)

private theorem order_ge_six {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : ∀ v, G.degree v = 3)
    (hf : G.CliqueFree 3) (hn : Nonempty V) : 6 ≤ Fintype.card V := by
  obtain ⟨v⟩ := hn
  obtain ⟨w, hw⟩ : (G.neighborFinset v).Nonempty := by
    apply Finset.card_pos.mp
    rw [card_neighborFinset_eq_degree, hc]
    omega
  have hadj := (G.mem_neighborFinset _ _).mp hw
  have hdisj : Disjoint (G.neighborFinset v) (G.neighborFinset w) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hv hz
    exact hf {v, w, z} (is3Clique_triple_iff.mpr
      ⟨hadj, (G.mem_neighborFinset _ _).mp hv, (G.mem_neighborFinset _ _).mp hz⟩)
  have h := Finset.card_le_univ (G.neighborFinset v ∪ G.neighborFinset w)
  rwa [Finset.card_union_of_disjoint hdisj, card_neighborFinset_eq_degree,
    card_neighborFinset_eq_degree, hc, hc] at h

private theorem iso_two_even {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {G : SimpleGraph X} {J : SimpleGraph Y}
    [DecidableRel G.Adj] [DecidableRel J.Adj] (e : G ≃g J)
    (hc : ∀ v, J.degree v = 3) {c : Sym2 X → Fin 3}
    (hcol : ∀ v, Set.InjOn c ↑(G.incidenceFinset v)) :
    ∃ S T : Finset (Sym2 Y), S ⊆ J.edgeFinset ∧ T ⊆ J.edgeFinset ∧
      S ∪ T = J.edgeFinset ∧ (∀ v, Even (S.filter (v ∈ ·)).card) ∧
      (∀ v, Even (T.filter (v ∈ ·)).card) := by
  let f := e.symm.toEquiv.toEmbedding.sym2Map
  apply two_even_sets_of_tait J hc (c := c ∘ f)
  intro v
  have hmem (a : Sym2 Y) (ha : a ∈ J.incidenceFinset v) :
      f a ∈ G.incidenceFinset (e.symm v) := by
    rw [J.incidenceFinset_eq_filter, mem_filter] at ha
    rw [G.incidenceFinset_eq_filter, mem_filter]
    exact ⟨mem_edgeFinset.mpr (e.symm.map_mem_edgeSet_iff.mpr (mem_edgeFinset.mp ha.1)),
      Sym2.mem_map.mpr ⟨v, ha.2, rfl⟩⟩
  intro a ha b hb he
  exact f.injective (hcol (e.symm v) (hmem a ha) (hmem b hb) he)

private theorem iso_walk_inside {X Y : Type} {G : SimpleGraph X} {J : SimpleGraph Y}
    (e : G ≃g J) {L : Set X} {M : Set Y} (hL : ∀ x, x ∈ L → e x ∈ M)
    {a : X} (p : G.Walk a a) (hp : p.IsCycle) (hs : p.toSubgraph.verts ⊆ L) :
    ∃ b, ∃ q : J.Walk b b, q.IsCycle ∧ q.toSubgraph.verts ⊆ M := by
  refine ⟨e a, p.map e.toHom, hp.map e.injective, ?_⟩
  intro z hz
  rw [Walk.mem_verts_toSubgraph, Walk.support_map, List.mem_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  exact hL x (hs (p.mem_verts_toSubgraph.mpr hx))

private theorem iso_cut_ncard {X Y : Type} {G : SimpleGraph X} {J : SimpleGraph Y}
    (e : G ≃g J) (L : Set X) :
    ({f : Sym2 Y | ∃ a b, f = s(a, b) ∧ e.symm a ∈ L ∧ e.symm b ∉ L ∧ J.Adj a b}).ncard =
    ({f : Sym2 X | ∃ a b, f = s(a, b) ∧ a ∈ L ∧ b ∉ L ∧ G.Adj a b}).ncard := by
  rw [← Set.ncard_image_of_injective _ e.toEquiv.toEmbedding.sym2Map.injective]
  congr 1
  ext f
  constructor
  · rintro ⟨a, b, rfl, ha, hb, hab⟩
    refine ⟨s(e.symm a, e.symm b), ⟨_, _, rfl, ha, hb, e.symm.map_adj_iff.mpr hab⟩, ?_⟩
    change s(e (e.symm a), e (e.symm b)) = s(a, b)
    simp
  · rintro ⟨_, ⟨a, b, rfl, ha, hb, hab⟩, rfl⟩
    exact ⟨e a, e b, rfl, by simpa, by simpa, e.map_adj_iff.mpr hab⟩

private theorem iso_reject_small_cut {X Y : Type} {G : SimpleGraph X} {J : SimpleGraph Y}
    (e : G ≃g J)
    (hJ : ∀ M : Set Y,
      (∃ a, ∃ p : J.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ M) →
      (∃ a, ∃ p : J.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ Mᶜ) →
      4 ≤ ({f : Sym2 Y | ∃ a b, f = s(a, b) ∧ a ∈ M ∧ b ∉ M ∧ J.Adj a b}).ncard) :
    ¬ ∃ L : Set X,
      (∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ L) ∧
      (∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ Lᶜ) ∧
      ({f : Sym2 X | ∃ a b, f = s(a, b) ∧ a ∈ L ∧ b ∉ L ∧ G.Adj a b}).ncard < 4 := by
  rintro ⟨L, ⟨_, p, hp, hLp⟩, ⟨_, q, hq, hLq⟩, hcut⟩
  let M := e.symm ⁻¹' L
  have hLp' := iso_walk_inside e (M := M) (fun x hx => by simpa [M] using hx) p hp hLp
  have hLq' := iso_walk_inside e (M := Mᶜ)
    (fun x hx => by simpa [M] using hx) q hq hLq
  have h := hJ M hLp' hLq'
  change 4 ≤ ({f : Sym2 Y | ∃ a b, f = s(a, b) ∧ e.symm a ∈ L ∧
    e.symm b ∉ L ∧ J.Adj a b}).ncard at h
  rw [iso_cut_ncard e L] at h
  exact (not_lt.mpr h) hcut

private theorem iso_edgeFinset {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {G : SimpleGraph X} {J : SimpleGraph Y}
    [DecidableRel G.Adj] [DecidableRel J.Adj] (e : G ≃g J) :
    G.edgeFinset.map e.toEquiv.toEmbedding.sym2Map = J.edgeFinset := by
  ext f
  constructor
  · intro hf
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hf
    exact mem_edgeFinset.mpr (e.map_mem_edgeSet_iff.mpr (mem_edgeFinset.mp ha))
  · intro hf
    induction f using Sym2.ind with
    | h a b =>
      refine Finset.mem_map.mpr ⟨s(e.symm a, e.symm b), ?_, ?_⟩
      · exact mem_edgeFinset.mpr (e.symm.map_mem_edgeSet_iff.mpr (mem_edgeFinset.mp hf))
      · change s(e (e.symm a), e (e.symm b)) = s(a, b)
        simp

private theorem embedding_sym2_trans {X Y Z : Type} (f : X ↪ Y) (g : Y ↪ Z) :
    f.sym2Map.trans g.sym2Map = (f.trans g).sym2Map := by
  ext ab
  induction ab using Sym2.ind with
  | h a b => rfl

/-- Orders six, eight and ten are Tait colorable or Petersen. -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n → n ≤ 10 → Even n →
 ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → (∀ v, G.degree v = 3) → G.CliqueFree 3 →
    (∃ c : Sym2 (Fin n) → Fin 3, ∀ v, Set.InjOn c ↑(G.incidenceFinset v)) ∨
    (∃ f : Fin 10 ↪ Fin n,
      G.edgeFinset =
        ((([(0, 1), (0, 4), (0, 5), (1, 2), (1, 6), (2, 3), (2, 7), (3, 4),
          (3, 8), (4, 9), (5, 7), (5, 8), (6, 8), (6, 9), (7, 9)] :
          List (Fin 10 × Fin 10)).map fun p => s(p.1, p.2)).toFinset.map f.sym2Map))

/-- At order twelve all connected triangle-free cubic graphs are Tait colorable. -/
def H2 : Prop := ∀ n : ℕ, n = 12 →
 ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → (∀ v, G.degree v = 3) → G.CliqueFree 3 →
    (∃ c : Sym2 (Fin n) → Fin 3, ∀ v, Set.InjOn c ↑(G.incidenceFinset v))

/-- At order fourteen the other graphs have a small cycle-separating cut. -/
def H3 : Prop := ∀ n : ℕ, n = 14 →
 ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → (∀ v, G.degree v = 3) → G.CliqueFree 3 →
    (∃ c : Sym2 (Fin n) → Fin 3, ∀ v, Set.InjOn c ↑(G.incidenceFinset v)) ∨
    (∃ L : Set (Fin n),
      (∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ L) ∧
      (∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ Lᶜ) ∧
      ({f : Sym2 (Fin n) | ∃ a b, f = s(a, b) ∧ a ∈ L ∧ b ∉ L ∧ G.Adj a b}).ncard < 4)

/-- At order sixteen the other graphs have a small cycle-separating cut. -/
def H4 : Prop := ∀ n : ℕ, n = 16 →
 ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → (∀ v, G.degree v = 3) → G.CliqueFree 3 →
    (∃ c : Sym2 (Fin n) → Fin 3, ∀ v, Set.InjOn c ↑(G.incidenceFinset v)) ∨
    (∃ L : Set (Fin n),
      (∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ L) ∧
      (∃ a, ∃ p : G.Walk a a, p.IsCycle ∧ p.toSubgraph.verts ⊆ Lᶜ) ∧
      ({f : Sym2 (Fin n) | ∃ a b, f = s(a, b) ∧ a ∈ L ∧ b ∉ L ∧ G.Adj a b}).ncard < 4)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro first twelve fourteen sixteen V _ _ G _ _ hc _ hn hconn htri hcut htwo hsmall hknown
  let f := (Fintype.equivFin V).symm
  let J := G.comap f
  let e : J ≃g G := SimpleGraph.Iso.comap f G
  have hJdeg (v : Fin (Fintype.card V)) : J.degree v = 3 := by
    have h := congrArg Finset.card (neighbor_map e v)
    rw [Finset.card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hc] at h
    exact h
  have hJconn : J.Connected := e.connected_iff.mpr hconn
  have hJtri : J.CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hs
    exact htri {e a, e b, e c} (is3Clique_triple_iff.mpr
      ⟨e.map_adj_iff.mpr hab, e.map_adj_iff.mpr hac, e.map_adj_iff.mpr hbc⟩)
  have hEven := even_vertex_count G hc
  have hSix := order_ge_six G hc htri hn
  have hNoColour : ¬ ∃ c : Sym2 (Fin (Fintype.card V)) → Fin 3,
      ∀ v, Set.InjOn c ↑(J.incidenceFinset v) := by
    rintro ⟨c, hc'⟩
    exact htwo (iso_two_even e hc hc')
  have hNoCut := iso_reject_small_cut e hcut
  exfalso
  by_cases hlow : Fintype.card V ≤ 10
  · rcases first _ hSix hlow hEven J hJconn hJdeg hJtri with hcolor | ⟨p, hp⟩
    · exact hNoColour hcolor
    · apply hknown
      left
      refine ⟨p.trans e.toEquiv.toEmbedding, ?_⟩
      rw [← iso_edgeFinset e, hp, Finset.map_map, embedding_sym2_trans]
      rfl
  · have horders : Fintype.card V = 12 ∨ Fintype.card V = 14 ∨ Fintype.card V = 16 := by
      obtain ⟨k, hk⟩ := hEven
      omega
    rcases horders with hn | hn | hn
    · exact hNoColour (twelve _ hn J hJconn hJdeg hJtri)
    · exact (fourteen _ hn J hJconn hJdeg hJtri).elim hNoColour hNoCut
    · exact (sixteen _ hn J hJconn hJdeg hJtri).elim hNoColour hNoCut

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
