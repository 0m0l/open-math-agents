import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R1

open SimpleGraph Finset
open scoped Classical
namespace OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R1_H1_R4
/-- A vertex of degree at most two, or three independent roots that dominate a middle-density graph, yield the cut. The degree-three subcase is obtained by taking the three neighbors of a minimum-degree vertex. No upper degree, pentagon or unsuccessful neighborhood-cut hypotheses are needed. -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj], G.CliqueFree 3 →
    (∀x y,x≠y→¬G.Adj x y→∃z,G.Adj x z ∧ G.Adj y z) →
    ((∃v,G.degree v≤2) ∨ (100≤G.edgeFinset.card ∧ G.edgeFinset.card≤112 ∧ ((∃v,G.degree v=3) ∨ (∃a b c,a≠b ∧ a≠c ∧ b≠c ∧ ¬G.Adj a b ∧ ¬G.Adj a c ∧ ¬G.Adj b c ∧ ∀x,x≠a→x≠b→x≠c→G.Adj x a∨G.Adj x b∨G.Adj x c)))) →
    ∃ S : Finset (Fin 25),      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ 25
/-- The remaining saturated core has minimum degree at least three; in the middle band, the minimum is at least four and every independent three-set misses a vertex. -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj], G.CliqueFree 3 →
    (∀ H : SimpleGraph (Fin 25), G ≤ H → H.CliqueFree 3 → H = G) →
    (∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    93 ≤ G.edgeFinset.card → G.edgeFinset.card ≤ 123 → (∀ v, G.degree v ≤ 12) →
    (∀ v, 25 < (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ G.neighborFinset v ↔ y ∈ G.neighborFinset v))).card) →
    (∀ u v, G.Adj u v → (G.edgeFinset.filter
      (fun e => ∀ x ∈ e, x ∈ G.neighborFinset u ∪ G.neighborFinset v)).card + 51
        < G.edgeFinset.card) →
    (∀v,3≤G.degree v) →
    (100≤G.edgeFinset.card → G.edgeFinset.card≤112 → (∀v,4≤G.degree v) ∧ ¬(∃a b c,a≠b ∧ a≠c ∧ b≠c ∧ ¬G.Adj a b ∧ ¬G.Adj a c ∧ ¬G.Adj b c ∧ ∀x,x≠a→x≠b→x≠c→G.Adj x a∨G.Adj x b∨G.Adj x c)) →
    ∃ S : Finset (Fin 25),      (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))).card ≤ 25

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R1.H1 := by
  intro small rest G inst tri maxG sat ml mh maxD neigh pair
  by_cases low:∃v,G.degree v≤2
  · exact small G tri sat (Or.inl low)
  have min3 (v:Fin 25):3≤G.degree v := by by_contra h;exact low ⟨v,by omega⟩
  by_cases both:100≤G.edgeFinset.card ∧ G.edgeFinset.card≤112
  · by_cases d:∃v,G.degree v=3
    · exact small G tri sat (Or.inr ⟨both.1,both.2,Or.inl d⟩)
    by_cases ind:(∃a b c,a≠b ∧ a≠c ∧ b≠c ∧ ¬G.Adj a b ∧ ¬G.Adj a c ∧ ¬G.Adj b c ∧ ∀x,x≠a→x≠b→x≠c→G.Adj x a∨G.Adj x b∨G.Adj x c)
    · exact small G tri sat (Or.inr ⟨both.1,both.2,Or.inr ind⟩)
    apply rest G tri maxG sat ml mh maxD neigh pair min3
    intro _ _;refine ⟨?_,ind⟩; intro v
    have lo:=min3 v;by_contra e;exact d ⟨v,by omega⟩
  · exact rest G tri maxG sat ml mh maxD neigh pair min3 (fun x y=>False.elim (both ⟨x,y⟩))
end OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R1_H1_R4
