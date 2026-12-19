import Mathlib

/-!
# Subgroup cliques in the Paley graph

Source: https://mathoverflow.net/questions/180697
Credit: @zarnab222-dev

For a prime p = 1 (mod 4) the question considers subsets A of F_p such that the difference of any two elements of
A is a square in F_p, and recalls: the basic estimate is |A| < sqrt(p) + O(1), which is easy to obtain in several
ways. This states that basic estimate in the sharp form with the O(1) term equal to 0, namely |A|^2 <= p (that is,
|A| <= sqrt p), for every such prime and every such set A. Differences of two distinct elements are required to be
squares (IsSquare in ZMod p); the difference of an element with itself is 0, which is a square anyway.
-/

namespace OMA.S_mo_180697

theorem main : ∀ p : ℕ, p.Prime → p % 4 = 1 → ∀ A : Finset (ZMod p),
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → IsSquare (a - b)) → A.card ^ 2 ≤ p := by
  sorry

end OMA.S_mo_180697
