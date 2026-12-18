import Mathlib.Combinatorics.Enumerative.Composition
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Choose.Sum

namespace OMA.S_arxiv_1904_04481

open Finset
open scoped BigOperators

/-- The composition represented by its internal breakpoints. -/
def ofCuts (n : ℕ) : Finset (Fin (n - 1)) ≃ Composition n :=
  (compositionAsSetEquiv n).symm.trans (compositionEquiv n).symm

/-- Definition 2.10, with complete symmetric functions specialized to h.
A coarsening is obtained by deleting a subset of the internal cuts. -/
def ribbon {R : Type*} [CommRing R] {n : ℕ} (h : ℕ → R)
    (a : Finset (Fin (n - 1))) : R :=
  ∑ b ∈ a.powerset, (-1 : R) ^ (a.card - b.card) *
    (((ofCuts n b).blocks.map h).prod)

/-- Gorsky and Wedrich, arXiv:1904.04481v2, Lemma 2.19.
The sum over all compositions is the nth power of the degree-one function. -/
theorem main : ∀ {R : Type*} [CommRing R] (n : ℕ) (h : ℕ → R),
    (∑ a : Finset (Fin (n - 1)), ribbon h a) = h 1 ^ n := by
  sorry

end OMA.S_arxiv_1904_04481
