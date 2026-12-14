import Mathlib

/-!
# Find necessary & sufficient conditions for two families of sets to have $m$ pairwise disjoint common partial transversals of given sizes

Source: https://mathoverflow.net/questions/472465
Credit: @marcusbuffett

The criterion uses only the cardinalities of the intersections of the
two families. For each requested transversal, select distinct rows and
columns of this table in pairs. A cell can be used at most as often as
its intersection cardinality.
-/

namespace OMA.S_mo_472465

/-- A map that assigns the elements of a partial transversal to distinct sets. -/
def TransversalIndices {D I S : Type*} (A : I → Finset S) (x : D → S)
    (i : D → I) : Prop :=
  Function.Injective i ∧ ∀ d, x d ∈ A (i d)

/-- An ordered listing of disjoint common partial transversals of the given sizes.
A single injection on the disjoint union enforces both distinctness within
each transversal and disjointness between transversals. -/
def HasTransversals {I S : Type*} (A B : I → Finset S) {m : ℕ}
    (k : Fin m → ℕ) : Prop :=
  ∃ x : ((c : Fin m) × Fin (k c)) ↪ S,
    ∀ c, ∃ i j : Fin (k c) → I,
      TransversalIndices A (fun d => x ⟨c, d⟩) i ∧
      TransversalIndices B (fun d => x ⟨c, d⟩) j

/-- A capacity test on the intersection table, with no dependence on the
elements of the ground set. -/
def TableFeasible {I : Type*} [DecidableEq I] (capacity : I × I → ℕ) {m : ℕ}
    (k : Fin m → ℕ) : Prop :=
  ∃ cell : ((c : Fin m) × Fin (k c)) → I × I,
    (∀ c, Function.Injective (fun d : Fin (k c) => (cell ⟨c, d⟩).1)) ∧
    (∀ c, Function.Injective (fun d : Fin (k c) => (cell ⟨c, d⟩).2)) ∧
    ∀ p, Fintype.card {v // cell v = p} ≤ capacity p

theorem main :
    ∀ {I S : Type*} [Fintype I] [Fintype S] [DecidableEq I] [DecidableEq S]
      (A B : I → Finset S) (m : ℕ) (k : Fin m → ℕ),
    Pairwise (fun i j => Disjoint (A i) (A j)) →
    Pairwise (fun i j => Disjoint (B i) (B j)) →
    (HasTransversals A B k ↔ TableFeasible (fun p => (A p.1 ∩ B p.2).card) k) := by
  sorry

end OMA.S_mo_472465
