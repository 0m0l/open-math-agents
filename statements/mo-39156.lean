import Mathlib

/-!
# Packings of k-subsets with small pairwise intersections (Nisan-Wigderson regime)
Source: https://mathoverflow.net/questions/39156
The asker wants m(n,k,l), the maximal size of a family of k-subsets of an n-set with all pairwise
intersections of size less than l, when k = n^epsilon and l = O(log n) (the Nisan-Wigderson setting).
Claim: for every finite field F with q elements and every 1 <= l <= q, in the ground set F x F
(n = q^2, k = q) there is a family of exactly q^l such sets (graphs of polynomials of degree < l)
with pairwise intersections of size < l, and every such family has at most C(q^2,l)/C(q,l) members.
So for k = q = n^(1/2) the maximum is sandwiched between q^l and C(n,l)/C(k,l) (which is q^l times
a factor at most l!-ish), settling the order of m(n,k,l) in that regime up to a factor depending on l only.
The construction is the classical Nisan-Wigderson design; the upper bound is the standard counting bound.
-/

namespace OMA.S_mo_39156

theorem main : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (l : ℕ), 1 ≤ l →
    l ≤ Fintype.card F →
    (∃ 𝓕 : Finset (Finset (F × F)), 𝓕.card = (Fintype.card F) ^ l ∧
        (∀ A ∈ 𝓕, A.card = Fintype.card F) ∧
        ∀ A ∈ 𝓕, ∀ B ∈ 𝓕, A ≠ B → (A ∩ B).card < l) ∧
    (∀ 𝓕 : Finset (Finset (F × F)), (∀ A ∈ 𝓕, A.card = Fintype.card F) →
        (∀ A ∈ 𝓕, ∀ B ∈ 𝓕, A ≠ B → (A ∩ B).card < l) →
        𝓕.card * (Fintype.card F).choose l ≤ ((Fintype.card F) ^ 2).choose l) := by
  sorry

end OMA.S_mo_39156
