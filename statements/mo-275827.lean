import Mathlib

/-!
# The minimum size of an almost disjoint reaping family

This formalizes the first question, whether the almost disjoint reaping number
equals the reaping number. The family consists of infinite subsets of ℕ. It
reaps a set D if some member is almost contained in D or has finite intersection
with D, using the modulo finite characterization given in the question.

The common minimum is expressed by an almost disjoint reaping family whose
cardinality is at most that of every reaping family. Mathlib cardinals count
the distinct members of each family.

Source [MathOverflow 275827](https://mathoverflow.net/questions/275827).
-/

namespace OMA.S_mo_275827

def IsReaping (family : Set (Set ℕ)) : Prop :=
  (∀ a ∈ family, a.Infinite) ∧
    ∀ d : Set ℕ, ∃ a ∈ family, (a \ d).Finite ∨ (a ∩ d).Finite

theorem main :
    ∃ family : Set (Set ℕ),
      IsReaping family ∧ family.Pairwise (fun a b => (a ∩ b).Finite) ∧
        ∀ other : Set (Set ℕ), IsReaping other → Cardinal.mk ↥family ≤ Cardinal.mk ↥other := by
  sorry

end OMA.S_mo_275827
