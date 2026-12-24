import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# max-minimal-dominating-sets

Source: https://doi.org/10.1145/1435375.1435384 Fomin et al., concluding open questions
Problem: https://lefttosolve.com/cs/p/max-minimal-dominating-sets
Credit: @thatoneguy006

Every nonempty proper deletion that still dominates would allow a single vertex deletion by monotonicity. Thus testing single deletions is equivalent to inclusion minimality. Taking sixth powers avoids rounding. The empty graph on zero vertices has one minimal dominating set. An octahedron has all fifteen pairs and no other minimal sets.
-/

namespace OMA.S_max_minimal_dominating_sets

variable {n : ℕ}

def Dominates (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) : Prop :=
  ∀ v, v ∈ D ∨ ∃ u ∈ D, G.Adj u v

def Minimal (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) : Prop :=
  Dominates G D ∧ ∀ v ∈ D, ¬ Dominates G (D.erase v)

open Classical in
noncomputable def count (G : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.filter (Minimal G)).card

theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), count G ^ 6 ≤ 15 ^ n := by
  sorry

end OMA.S_max_minimal_dominating_sets
