import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R3

/-!
In a properly three-edge-colored cubic graph each color class is a perfect
matching. This eliminates the colorable graphs from the remaining Fan–Raspaud
case, which is then split according to the presence of a triangle.
-/

namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R3_H2_R1

open SimpleGraph BergeFulkersonConjecture

private theorem fromEdgeColoring {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcubic : IsCubic G)
    (c : Sym2 V → Fin 3)
    (proper : ∀ v w z, G.Adj v w → G.Adj v z → c s(v, w) = c s(v, z) → w = z) :
    ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet) := by
  let M : Fin 3 → G.Subgraph := fun i =>
    { verts := Set.univ
      Adj := fun v w => G.Adj v w ∧ c s(v, w) = i
      adj_sub := fun h => h.1
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨by
        intro v w h
        exact ⟨h.1.symm, by rw [Sym2.eq_swap (a := w) (b := v), h.2]⟩⟩ }
  refine ⟨M, ?_, ?_⟩
  · intro i
    rw [Subgraph.isPerfectMatching_iff]
    intro v
    let f : G.neighborSet v → Fin 3 := fun w => c s(v, w.val)
    have hinj : Function.Injective f := by
      intro w z he
      exact Subtype.ext (proper v w.val z.val w.property z.property he)
    have hcard : Fintype.card (G.neighborSet v) = Fintype.card (Fin 3) := by
      rw [G.card_neighborSet_eq_degree v, hcubic v, Fintype.card_fin]
    have hsurj : Function.Surjective f :=
      ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩).2
    obtain ⟨w, hw⟩ := hsurj i
    refine ⟨w.val, ⟨w.property, hw⟩, ?_⟩
    intro z hz
    change G.Adj v z ∧ c s(v, z) = i at hz
    exact proper v z w.val hz.1 w.property (hz.2.trans hw.symm)
  · refine Sym2.ind (fun v w => ?_)
    rintro ⟨he0, he1, _⟩
    have h0 : c s(v, w) = (0 : Fin 3) := (Subgraph.mem_edgeSet.mp he0).2
    have h1 : c s(v, w) = (1 : Fin 3) := (Subgraph.mem_edgeSet.mp he1).2
    exact (by decide : (0 : Fin 3) ≠ 1) (h0.symm.trans h1)

/-- The non-three-edge-colorable case with a triangle somewhere and an independent neighborhood elsewhere. -/
def H1 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
  IsCubic G → G.IsBridgeless →
  (∃ v : V, ∀ a b : V, G.Adj v a → G.Adj v b → ¬ G.Adj a b) →
  (¬ ∃ c : Sym2 V → Fin 3, ∀ v w z, G.Adj v w → G.Adj v z →
    c s(v, w) = c s(v, z) → w = z) →
  (∃ a b d : V, G.Adj a b ∧ G.Adj b d ∧ G.Adj d a) →
  ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
    ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet)

/-- The triangle-free, non-three-edge-colorable case. -/
def H2 : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj],
  IsCubic G → G.IsBridgeless →
  (¬ ∃ c : Sym2 V → Fin 3, ∀ v w z, G.Adj v w → G.Adj v z →
    c s(v, w) = c s(v, z) → w = z) →
  (¬ ∃ a b d : V, G.Adj a b ∧ G.Adj b d ∧ G.Adj d a) →
  ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
    ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet)

theorem main : H1 → H2 → OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R3.H2 := by
  classical
  intro withTriangle triangleFree V _ _ G _ hcubic hbridgeless hIndependent
  by_cases hcolor : ∃ c : Sym2 V → Fin 3, ∀ v w z, G.Adj v w → G.Adj v z →
      c s(v, w) = c s(v, z) → w = z
  · obtain ⟨c, proper⟩ := hcolor
    exact fromEdgeColoring G hcubic c proper
  · by_cases htriangle : ∃ a b d : V, G.Adj a b ∧ G.Adj b d ∧ G.Adj d a
    · exact withTriangle G hcubic hbridgeless hIndependent hcolor htriangle
    · exact triangleFree G hcubic hbridgeless hcolor htriangle

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R3_H2_R1
