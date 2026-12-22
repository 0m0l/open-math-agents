import OMAStatements.S_opg_decomposing_a_connected_graph_into_paths
import Mathlib

/-!
Reduction of Gallai's path decomposition conjecture (`opg-decomposing-a-connected-graph-into-paths`)
by unconditionally discharging all connected graphs of order `|V| ≤ 2` and proving via the
handshaking lemma that any graph with an odd-degree vertex has at least two distinct odd-degree
vertices, then splitting `3 ≤ |V|` into Eulerian (`∀ v, Even (G.degree v)`, `H1`) and
non-Eulerian (`∃ u v, u ≠ v ∧ Odd (G.degree u) ∧ Odd (G.degree v)`, `H2`) connected graphs.
-/

namespace OMA.R_opg_decomposing_a_connected_graph_into_paths_R3

open OMA.S_opg_decomposing_a_connected_graph_into_paths SimpleGraph
open scoped Classical

private lemma exists_two_odd_degree_of_one {V : Type} [Fintype V] (G : SimpleGraph V)
    (u : V) (hu : Odd (G.degree u)) :
    ∃ v : V, v ≠ u ∧ Odd (G.degree v) := by
  by_contra hno
  push Not at hno
  have heven_rest : Even (∑ v ∈ Finset.univ.erase u, G.degree v) := by
    apply Finset.even_sum
    intro v hv
    exact Nat.not_odd_iff_even.mp (hno v (Finset.mem_erase.mp hv).1)
  have hsum_all : ∑ v : V, G.degree v = G.degree u + ∑ v ∈ Finset.univ.erase u, G.degree v :=
    (Finset.add_sum_erase Finset.univ (fun v => G.degree v) (Finset.mem_univ u)).symm
  have hsum_even : Even (∑ v : V, G.degree v) := by
    rw [G.sum_degrees_eq_twice_card_edges]
    exact even_two_mul _
  rw [hsum_all] at hsum_even
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := heven_rest
  obtain ⟨c, hc⟩ := hsum_even
  omega

private lemma discharge_card_le_two {V : Type} [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) (hle : Fintype.card V ≤ 2) :
    ∃ m : ℕ, 2 * m ≤ Fintype.card V + 1 ∧ HasPathDecomposition G m := by
  obtain ⟨v₀⟩ := hc.nonempty
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  rcases (show Fintype.card V = 1 ∨ Fintype.card V = 2 by omega) with h1 | h2
  · refine ⟨0, by omega, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    intro e he
    exfalso
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a b := by simpa [SimpleGraph.mem_edgeSet] using he
      have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact G.ne_of_adj hab (Subsingleton.elim a b)
  · let eqv : Fin 2 ≃ V := (Fintype.equivFinOfCardEq h2).symm
    let a : V := eqv 0
    let b : V := eqv 1
    have hab_ne : a ≠ b := fun h => absurd (eqv.injective h) (by decide)
    have hall : ∀ x : V, x = a ∨ x = b := by
      intro x
      have hx : eqv (eqv.symm x) = x := eqv.apply_symm_apply x
      match h01 : eqv.symm x with
      | ⟨0, _⟩ => left; rw [← hx, h01]; rfl
      | ⟨1, _⟩ => right; rw [← hx, h01]; rfl
    have hadj_pair : ∀ u v : V, u ≠ v → (∀ x : V, x = u ∨ x = v) → G.Adj u v := by
      intro u v huv hall'
      obtain ⟨p⟩ := hc.preconnected u v
      cases p with
      | nil => exact absurd rfl huv
      | @cons _ c _ huc _ =>
        rcases hall' c with rfl | rfl
        · exact absurd huc (G.loopless.irrefl _)
        · exact huc
    have hab : G.Adj a b := hadj_pair a b hab_ne hall
    refine ⟨1, by omega, fun _ => ⟨a, b, Walk.cons hab Walk.nil⟩, ?_, ?_⟩
    · intro _
      exact Walk.IsPath.cons Walk.IsPath.nil (by simp [hab_ne])
    · intro e he
      refine ⟨0, ?_, fun j _ => Subsingleton.elim j 0⟩
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : G.Adj x y := by simpa [SimpleGraph.mem_edgeSet] using he
        simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton]
        rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl
        · exact absurd hxy (G.loopless.irrefl a)
        · rfl
        · exact Sym2.eq_swap
        · exact absurd hxy (G.loopless.irrefl b)

/-- Eulerian connected graphs on `3 ≤ |V|` vertices decompose into at most `(n + 1) / 2` paths. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    3 ≤ Fintype.card V → G.Connected → (∀ v : V, Even (G.degree v)) →
      ∃ m : ℕ, 2 * m ≤ Fintype.card V + 1 ∧ HasPathDecomposition G m

/-- Connected graphs on `3 ≤ |V|` vertices with at least two distinct odd-degree vertices
decompose into at most `(n + 1) / 2` paths. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    3 ≤ Fintype.card V → G.Connected →
    (∃ u v : V, u ≠ v ∧ Odd (G.degree u) ∧ Odd (G.degree v)) →
      ∃ m : ℕ, 2 * m ≤ Fintype.card V + 1 ∧ HasPathDecomposition G m

theorem main : H1 → H2 → type_of% @OMA.S_opg_decomposing_a_connected_graph_into_paths.main := by
  intro h1 h2 V _ G hc
  by_cases hle2 : Fintype.card V ≤ 2
  · exact discharge_card_le_two G hc hle2
  · by_cases hev : ∀ v : V, Even (G.degree v)
    · exact h1 V G (by omega) hc hev
    · push Not at hev
      obtain ⟨u, hu⟩ := hev
      have hu_odd : Odd (G.degree u) := Nat.not_even_iff_odd.mp hu
      obtain ⟨v, hvu, hv_odd⟩ := exists_two_odd_degree_of_one G u hu_odd
      exact h2 V G (by omega) hc ⟨u, v, hvu.symm, hu_odd, hv_odd⟩

end OMA.R_opg_decomposing_a_connected_graph_into_paths_R3
