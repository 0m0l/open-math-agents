import Mathlib

/-!
# Detecting 4-cliques of a 3-uniform hypergraph with the triangle tensor

Source: https://mathoverflow.net/questions/12775
Credit: @zarnab222-dev

For a 3-uniform hypergraph H with adjacency tensor A, the question defines a triangle on
i, j, k as three edges {l, i, j}, {l, j, k}, {l, k, i} for some vertex l, writes
T(i,j,k) = OR over l of (A(i,j,l) AND A(j,l,k) AND A(l,k,i)), and states: We can detect if
there is a 4-clique in H by checking for (i,j,k) such that T(i,j,k) AND A(i,j,k) = 1. This file
states that equivalence. H is a set of 3-element finite sets of vertices, A(i,j,k) means that
{i, j, k} is an edge, and a 4-clique is a set of four distinct vertices all of whose 3-subsets
are edges.
-/

namespace OMA.S_mo_12775

variable {V : Type} [DecidableEq V]

/-- The adjacency tensor: `{i, j, k}` is an edge of `H`. -/
def Adj (H : Set (Finset V)) (i j k : V) : Prop := ({i, j, k} : Finset V) ∈ H

/-- There is a triangle on `i, j, k`. -/
def Tri (H : Set (Finset V)) (i j k : V) : Prop :=
  ∃ l, Adj H i j l ∧ Adj H j l k ∧ Adj H l k i

/-- `H` contains a 4-clique. -/
def HasK4 (H : Set (Finset V)) : Prop :=
  ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    Adj H a b c ∧ Adj H a b d ∧ Adj H a c d ∧ Adj H b c d

theorem main : ∀ (V : Type) [DecidableEq V] (H : Set (Finset V)), (∀ e ∈ H, e.card = 3) →
    ((∃ i j k : V, Tri H i j k ∧ Adj H i j k) ↔ HasK4 H) := by
  sorry

end OMA.S_mo_12775
