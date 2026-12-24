import OMAReductions.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1

/-
Use three balanced orientations of edge subsets whose union covers the
graph. Give the first two weight one and the third weight two. The sum
has magnitude at most four. The local exclusions prevent the two ways
the sum can vanish on a covered edge. Opposite unit arcs require the
third orientation, and two unit arcs in the same direction forbid a
weight-two arc pointing the other way.

For the related two-even-subgraph criterion for 4-flows, see Diestel,
Graph Theory, Chapter 6, https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch6.pdf.
-/

namespace OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R2

private def bit (b : Bool) : ℤ := if b = true then 1 else 0

private def signed (a b : Bool) : ℤ := bit a - bit b

set_option maxHeartbeats 1500000 in
private theorem weights_ok : ∀ (a ar b br c cr : Bool),
    (a = true → ar = false) → (b = true → br = false) → (c = true → cr = false) →
    ((a = true ∨ ar = true) ∨ (b = true ∨ br = true) ∨ (c = true ∨ cr = true)) →
    (a = true → br = true → c = false → cr = false → False) →
    (ar = true → b = true → cr = false → c = false → False) →
    (a = true → b = true → cr = true → False) →
    (ar = true → br = true → c = true → False) →
    let z := signed a ar + signed b br + 2 * signed c cr
    0 < |z| ∧ |z| < 5 := by
  intro a ar b br c cr
  cases a <;> cases ar <;> cases b <;> cases br <;> cases c <;> cases cr <;>
    norm_num [signed, bit]

private def HasBalancedTriple {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ A : Fin 3 → V → V → Bool,
    (∀ i u v, A i u v = true → G.Adj u v ∧ A i v u = false) ∧
    (∀ i u, (∑ v, (if A i u v = true then 1 else 0 : ℤ)) =
      ∑ v, (if A i v u = true then 1 else 0 : ℤ)) ∧
    (∀ u v, G.Adj u v → ∃ i, A i u v = true ∨ A i v u = true) ∧
    (∀ u v, A 0 u v = true → A 1 v u = true →
      A 2 u v = false → A 2 v u = false → False) ∧
    (∀ u v, A 0 u v = true → A 1 u v = true → A 2 v u = true → False)

private theorem triple_flow {V : Type} [Fintype V] (G : SimpleGraph V) (h : HasBalancedTriple G) :
    ∃ f : V → V → ℤ, (∀ u v, f v u = -f u v) ∧
      (∀ u v, ¬ G.Adj u v → f u v = 0) ∧
      (∀ u v, G.Adj u v → 0 < |f u v| ∧ |f u v| < 5) ∧
      ∀ u, ∑ v, f u v = 0 := by
  classical
  obtain ⟨A, hDir, hBal, hCov, hOpp, hTriple⟩ := h
  let g (i : Fin 3) (u v : V) := signed (A i u v) (A i v u)
  let f (u v : V) := g 0 u v + g 1 u v + 2 * g 2 u v
  have hzero (i : Fin 3) (u : V) : (∑ v, g i u v) = 0 := by
    simp only [g, signed, bit, Finset.sum_sub_distrib, hBal i u, sub_self]
  have hOff (i : Fin 3) (u v : V) (hn : ¬ G.Adj u v) : A i u v = false := by
    cases he : A i u v with
    | false => rfl
    | true => exact (hn (hDir i u v he).1).elim
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro u v
    dsimp [f, g, signed]
    ring
  · intro u v hn
    have hf (i : Fin 3) := hOff i u v hn
    have hr (i : Fin 3) := hOff i v u (fun hv => hn hv.symm)
    simp [f, g, signed, bit, hf, hr]
  · intro u v huv
    have hAny : (A 0 u v = true ∨ A 0 v u = true) ∨
        (A 1 u v = true ∨ A 1 v u = true) ∨ (A 2 u v = true ∨ A 2 v u = true) := by
      obtain ⟨i, hi⟩ := hCov u v huv
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi)
    exact weights_ok (A 0 u v) (A 0 v u) (A 1 u v) (A 1 v u) (A 2 u v) (A 2 v u)
      (fun he => (hDir 0 u v he).2) (fun he => (hDir 1 u v he).2)
      (fun he => (hDir 2 u v he).2) hAny (hOpp u v) (hOpp v u) (hTriple u v) (hTriple v u)
  · intro u
    simp only [f, Finset.sum_add_distrib, ← Finset.mul_sum, hzero, add_zero, mul_zero]

/-- Connected graphs with no such three orientations. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    ¬ G.IsEdgeConnected 4 → G.Connected →
    (¬ ∃ A : Fin 3 → V → V → Bool,
      (∀ i u v, A i u v = true → G.Adj u v ∧ A i v u = false) ∧
      (∀ i u, (∑ v, (if A i u v = true then 1 else 0 : ℤ)) =
        ∑ v, (if A i v u = true then 1 else 0 : ℤ)) ∧
      (∀ u v, G.Adj u v → ∃ i, A i u v = true ∨ A i v u = true) ∧
      (∀ u v, A 0 u v = true → A 1 v u = true →
        A 2 u v = false → A 2 v u = false → False) ∧
      (∀ u v, A 0 u v = true → A 1 u v = true → A 2 v u = true → False)) →
    ∃ f : V → V → ℤ, (∀ u v, f v u = -f u v) ∧
      (∀ u v, ¬ G.Adj u v → f u v = 0) ∧
      (∀ u v, G.Adj u v → 0 < |f u v| ∧ |f u v| < 5) ∧
      ∀ u, ∑ v, f u v = 0

/-- Graphs that are not connected and have no such three orientations. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), (∀ e ∈ G.edgeSet, ¬ G.IsBridge e) →
    ¬ G.IsEdgeConnected 4 → ¬ G.Connected →
    (¬ ∃ A : Fin 3 → V → V → Bool,
      (∀ i u v, A i u v = true → G.Adj u v ∧ A i v u = false) ∧
      (∀ i u, (∑ v, (if A i u v = true then 1 else 0 : ℤ)) =
        ∑ v, (if A i v u = true then 1 else 0 : ℤ)) ∧
      (∀ u v, G.Adj u v → ∃ i, A i u v = true ∨ A i v u = true) ∧
      (∀ u v, A 0 u v = true → A 1 v u = true →
        A 2 u v = false → A 2 v u = false → False) ∧
      (∀ u v, A 0 u v = true → A 1 u v = true → A 2 v u = true → False)) →
    ∃ f : V → V → ℤ, (∀ u v, f v u = -f u v) ∧
      (∀ u v, ¬ G.Adj u v → f u v = 0) ∧
      (∀ u v, G.Adj u v → 0 < |f u v| ∧ |f u v| < 5) ∧
      ∀ u, ∑ v, f u v = 0

theorem main : H1 → H2 → OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1.H2 := by
  classical
  intro hConn hDisc V _ G hBridge hfour
  by_cases h : HasBalancedTriple G
  · exact triple_flow G h
  · by_cases hc : G.Connected
    · exact hConn V G hBridge hfour hc h
    · exact hDisc V G hBridge hfour hc h

end OMA.R_wp_every_bridgeless_graph_has_a_nowhere_zero_5_flow_R1_H2_R2
