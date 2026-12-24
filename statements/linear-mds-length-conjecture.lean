import Mathlib

/-!
# The linear MDS length conjecture in characteristic three, intermediate dimensions

Source: https://arxiv.org/abs/1506.06425 (Section 10, the MDS Conjecture, latest revision v8),
in the case stated on the problem page https://lefttosolve.com/p/linear-mds-length-conjecture

The source (Damelin and Sun, Section 10): suppose 2 ≤ k ≤ q. A k × n maximum distance separable
(MDS) code is a k × n matrix with entries in the finite field F_q such that every set of k columns
is linearly independent. MDS Conjecture: the maximum width n of a k × n MDS code with entries in
F_q is q + 1, unless q is even and k ∈ {3, q − 1}, in which case the maximum width is q + 2.

The problem page states the following case (q odd, so the predicted maximum is q + 1). Let h ≥ 3
be an integer, let q = 3 ^ h and let F_q be the field with q elements. Put B = ⌊(q + 8) / 3⌋ and
let r be an integer with B < r < q + 2 − B. Suppose S is a set of at least r nonzero vectors in
F_q ^ r such that every r-element subset of S is linearly independent over F_q. Prove that
|S| ≤ q + 1, or exhibit a set S that violates this bound. (Equivalently: every linear MDS code of
dimension r over F_q has length at most q + 1.)

Conventions:
- h and r are natural numbers; h ≥ 3 is a hypothesis, and B < r forces r ≥ 1.
- F_q is GaloisField 3 h, the field with 3 ^ h elements of Mathlib (GaloisField.card, as h ≠ 0).
  Every field with 3 ^ h elements is isomorphic to it, so no generality is lost.
- B is the natural-number quotient (q + 8) / 3, which rounds down, so it is ⌊(q + 8) / 3⌋ (for
  q = 3 ^ h it equals 3 ^ (h - 1) + 2). The page's r < q + 2 − B is written r + B < q + 2,
  with no natural subtraction (the two agree since B ≤ q + 2).
- F_q ^ r is Fin r → GaloisField 3 h with its pointwise vector space structure.
- S is a Finset (F_q ^ r is finite, so every set of vectors in it is finite) and |S| is S.card.
- An r-element subset T of S is linearly independent over F_q when
  LinearIndepOn (GaloisField 3 h) id T holds: the vectors of T, each indexed by itself, form a
  linearly independent family.
- The page asks for a proof of |S| ≤ q + 1 or a set S violating it. main states the bound, the
  answer the MDS conjecture predicts for odd q; a disproof of main is exactly a violating S.
- The hypotheses that S has at least r elements and consists of nonzero vectors are kept as the
  page states them. Neither changes the claim: with fewer than r elements the bound holds since
  r < q, and nonzero follows from the independence condition once S has at least r elements.

Not stated here: the source's conjecture for other fields and other dimensions (including the
even-q exception), the fact that length q + 1 is attained (extended Reed-Solomon codes), and the
reformulation in terms of linear codes, which the page gives as an equivalent form.

Credit: @cenyejinxi
-/

namespace OMA.S_linear_mds_length_conjecture

/-- The bound `B = ⌊(q + 8) / 3⌋` of the problem; division of natural numbers rounds down. -/
def B (q : ℕ) : ℕ := (q + 8) / 3

theorem main :
    ∀ h : ℕ, 3 ≤ h →
    ∀ r : ℕ, B (3 ^ h) < r → r + B (3 ^ h) < 3 ^ h + 2 →
    ∀ S : Finset (Fin r → GaloisField 3 h),
      r ≤ S.card →
      (∀ v ∈ S, v ≠ 0) →
      (∀ T ⊆ S, T.card = r →
        LinearIndepOn (GaloisField 3 h) id (T : Set (Fin r → GaloisField 3 h))) →
      S.card ≤ 3 ^ h + 1 := by
  sorry

end OMA.S_linear_mds_length_conjecture
