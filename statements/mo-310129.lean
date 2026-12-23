import Mathlib

/-!
# Exact piece-rank probabilities from rank constraints

Source: https://mathoverflow.net/questions/310129
Credit: @harryxo

The question asks for the rank probabilities when each piece has a set of possible
ranks and every rank is used once. Its worked example gives equal weight to each
assignment satisfying the constraints.

Formalization notes:
* Pieces and ranks are labeled by `Fin n`. A feasible assignment is a function whose
  values obey the allowed sets and cover the ranks. Surjectivity implies bijectivity
  because the sets of pieces and ranks have the same finite cardinality.
* Probabilities are rational proportions of the feasible assignments, which are
  assumed nonempty as in the question.
* The subset formula is inclusion-exclusion on the missing ranks. For a given subset,
  the product counts all assignments avoiding those ranks, allowing repetitions.
  Forcing one piece to have the requested rank gives the count for the numerator.
* The formula uses sums over subsets of ranks, answering the request for an exact
  computation without enumerating the feasible permutations. A disproof would give
  constraints and a piece-rank pair for which the formula yields the wrong proportion.
-/

open scoped BigOperators

namespace OMA.S_mo_310129

/-- Assignments satisfying the rank constraints and using every rank once. -/
def assignments {n : ℕ} (allowed : Fin n → Finset (Fin n)) : Finset (Fin n → Fin n) :=
  (Fintype.piFinset allowed).filter fun f => ∀ j, ∃ i, f i = j

/-- Impose the additional constraint that `piece` has rank `rank`. -/
def forceRank {n : ℕ} (allowed : Fin n → Finset (Fin n)) (piece rank : Fin n) :
    Fin n → Finset (Fin n) :=
  fun i => (allowed i).filter fun j => i = piece → j = rank

/-- Count complete assignments by inclusion-exclusion on the missing ranks. -/
def subsetCount {n : ℕ} (allowed : Fin n → Finset (Fin n)) : ℤ :=
  ∑ missing ∈ (Finset.univ : Finset (Fin n)).powerset,
    (-1 : ℤ) ^ missing.card * ∏ i, (((allowed i).filter (· ∉ missing)).card : ℤ)

theorem main : ∀ (n : ℕ) (allowed : Fin n → Finset (Fin n)) (piece rank : Fin n),
    (assignments allowed).Nonempty →
      (((assignments allowed).filter (fun f => f piece = rank)).card : ℚ) /
          (assignments allowed).card =
        (subsetCount (forceRank allowed piece rank) : ℚ) / subsetCount allowed := by
  sorry

end OMA.S_mo_310129
