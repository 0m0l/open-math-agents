import OMAStatements.S_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2
import Mathlib

/-!
# Reduction of the Open Problem Garden problem on P_3-partitions of cubic 3-connected graphs

If a graph on `3k` vertices has a Hamiltonian path `v_0 - v_1 - ... - v_{3k-1}`, cutting it into
the consecutive triples `v_{3i} - v_{3i+1} - v_{3i+2}` gives a partition into `k` paths of length
`2`. `H1` is this case (for any graph). `H2` is the remaining case of the problem: 3-regular,
3-connected graphs on `3k` vertices with no Hamiltonian path, such as the non-Hamiltonian
3-connected cubic graphs of Tutte type. It is open.

A Hamiltonian path is stated with natural-number indices: `f i` for `i < |V|` lists every vertex
exactly once, and consecutive vertices are adjacent.
-/

namespace OMA.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R1

open OMA.S_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2

/-- A graph on `3k` vertices with a Hamiltonian path has a partition into `k` paths of length `2`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ), Fintype.card V = 3 * k →
    (∃ f : ℕ → V, (∀ v : V, ∃! i : ℕ, i < Fintype.card V ∧ f i = v) ∧
      ∀ i : ℕ, i + 1 < Fintype.card V → G.Adj (f i) (f (i + 1))) →
    HasP3Partition G k

/-- The open case: cubic 3-connected graphs on `3k` vertices without a Hamiltonian path. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    Fintype.card V = 3 * k → G.IsRegularOfDegree 3 → IsKConnected G 3 →
    (¬ ∃ f : ℕ → V, (∀ v : V, ∃! i : ℕ, i < Fintype.card V ∧ f i = v) ∧
      ∀ i : ℕ, i + 1 < Fintype.card V → G.Adj (f i) (f (i + 1))) →
    HasP3Partition G k

theorem main : H1 → H2 → type_of% @OMA.S_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2.main := by
  intro h1 h2 V _ G _ k hcard hreg hcon
  by_cases h : ∃ f : ℕ → V, (∀ v : V, ∃! i : ℕ, i < Fintype.card V ∧ f i = v) ∧
      ∀ i : ℕ, i + 1 < Fintype.card V → G.Adj (f i) (f (i + 1))
  · exact h1 V G k hcard h
  · exact h2 V G k hcard hreg hcon h

end OMA.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R1
