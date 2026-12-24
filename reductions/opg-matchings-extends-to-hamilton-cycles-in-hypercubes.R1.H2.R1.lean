import OMAReductions.R_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1
import Mathlib

/-!
# Matchings in hypercubes spanning at most three directions

Credit: @mht77

Step `H2` of `opg-matchings-extends-to-hamilton-cycles-in-hypercubes.R1` is the Ruskey–Savage
question for matchings of `Q_d` that lie in no perfect matching of `Q_d`. This reduction splits
off the matchings whose edges use at most three coordinate directions.

* `H1` (known theorem): every matching of `Q_d`, `d ≥ 2`, whose edges use at most three
  directions extends to a Hamiltonian cycle (no assumption about perfect matchings);
* `H2` (open): the step `R1.H2` for matchings whose edges use more than three directions.

A matching uses at most three directions if some set `S` of at most three coordinates contains
every coordinate in which the two ends of an edge of the matching differ.

Literature. `H1` is the case of three directions of a theorem of J. Fink and V. Hotmar,
Matchings of five directions in hypercube extends to Hamilton cycles and paths with prescribed
ends (arXiv:2501.19029, 2025): for `n ≥ 2`, every matching of `Q_n` spanning at most five
directions extends to a Hamiltonian cycle. Their proof threads Hamiltonian paths of the subcubes
spanned by the used directions along a Hamiltonian cycle of the remaining coordinates, using a
property of the small cube (a Hamiltonian path between any vertex missed by the matching and any
vertex of the opposite parity, through the matching) that they verify by computer. `H2` is the part of the Ruskey–Savage question not covered by
this, and it remains open; nothing about it is claimed here.
-/

namespace OMA.R_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1_H2_R1

open OMA.S_opg_matchings_extends_to_hamilton_cycles_in_hypercubes

/-- Fink–Hotmar (three directions): a matching of `Q_d` whose edges use at most three
coordinate directions extends to a Hamiltonian cycle. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ M : (hypercube d).Subgraph, M.IsMatching →
    (∃ S : Finset (Fin d), S.card ≤ 3 ∧ ∀ x y, M.Adj x y → ∀ i, x i ≠ y i → i ∈ S) →
    ∃ (a : Fin d → Bool) (p : (hypercube d).Walk a a), p.IsHamiltonianCycle ∧
      ∀ e ∈ M.edgeSet, e ∈ p.edges

/-- The open remainder: a matching of `Q_d` contained in no perfect matching of `Q_d`, whose
edges use more than three directions, extends to a Hamiltonian cycle. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ M : (hypercube d).Subgraph, M.IsMatching →
    ¬ (∃ P : (hypercube d).Subgraph, P.IsPerfectMatching ∧ M ≤ P) →
    ¬ (∃ S : Finset (Fin d), S.card ≤ 3 ∧ ∀ x y, M.Adj x y → ∀ i, x i ≠ y i → i ∈ S) →
    ∃ (a : Fin d → Bool) (p : (hypercube d).Walk a a), p.IsHamiltonianCycle ∧
      ∀ e ∈ M.edgeSet, e ∈ p.edges

theorem main : H1 → H2 → OMA.R_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1.H2 := by
  intro h1 h2 d hd M hM hP
  by_cases hS : ∃ S : Finset (Fin d), S.card ≤ 3 ∧ ∀ x y, M.Adj x y → ∀ i, x i ≠ y i → i ∈ S
  · exact h1 d hd M hM hS
  · exact h2 d hd M hM hP hS

end OMA.R_opg_matchings_extends_to_hamilton_cycles_in_hypercubes_R1_H2_R1
