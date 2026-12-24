import Mathlib

/-!
# Sum-freedom of the multiplicative inverse function over F_(2^n)

Source: https://arxiv.org/abs/2407.14660
Credit: Sudharsan Rajendiran

A function F on F_(2^n) is kth order sum-free if it sums to a nonzero value over every k-dimensional
affine subspace. For the multiplicative inverse function x ↦ x^(2^n - 2) (that is, x⁻¹ with 0⁻¹ = 0),
the case of affine subspaces not containing 0 is solved (the sums are nonzero), and the cases k ∈ {3, n-3}
and k not coprime with n were solved negatively; the abstract of arXiv:2407.14660 says that the cases of
linear subspaces of dimension k ∈ [4, n-4] coprime with n were left open. The paper shows non-sum-freedom
for small k (roughly 3 ≤ k ≤ n/10) and for all 2 ≤ k ≤ n-2 when n is even.

The source poses this as an open question without a conjectured answer. We state the answer
that all solved cases point to (negative): for all n, k with 4 ≤ k ≤ n - 4 and gcd(k, n) = 1, there is a
k-dimensional F_2-linear subspace E of F_(2^n) with ∑_(x ∈ E) x⁻¹ = 0, i.e. the inverse function is not
kth order sum-free.

Conventions: F_(2^n) is GaloisField 2 n, viewed as a vector space over ZMod 2; the sum over E is a finsum.
-/

namespace OMA.S_arxiv_2407_14660

/-- Conjectured (negative) answer: the inverse function is not kth order sum-free in the open range. -/
theorem main : ∀ n k : ℕ, 4 ≤ k → k + 4 ≤ n → Nat.Coprime k n →
    ∃ E : Submodule (ZMod 2) (GaloisField 2 n),
      Module.finrank (ZMod 2) E = k ∧ ∑ᶠ x ∈ (E : Set (GaloisField 2 n)), x⁻¹ = 0 := by
  sorry

end OMA.S_arxiv_2407_14660
