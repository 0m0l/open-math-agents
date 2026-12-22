import Mathlib

/-!
# Maximal subalgebras of `ℝ[x]` of codimension two

Source: https://mathoverflow.net/questions/316933 (asked by Vadim Sidorov)
Credit: formalized by @fabiengrilleau

The question: what are the maximal subalgebras of the polynomial ring `ℝ[x]`? The comments give
the examples `{f : f(p₁) = f(p₂)}` (`p₁ ≠ p₂` real) and `ℝ[x², x³]`. One comment (user44191) asks:

  Is it obviously true that any maximal subalgebra is of codimension 1 as a vector space?
  Because if so, then the family K[(x-a)², (x-a)³ - b(x-a)] [...] exhausts all possibilities.

A later comment by the same user argues that this family is exactly the set of the codimension
one subalgebras. No answer was posted when the page and its 16 comments were read on 2026-11-30
UTC (a chat room linked from the comments was not read).

This statement is a partial answer: over `ℝ` the answer to the comment's question is no. Let
`z, w` be non-real complex numbers with `w ≠ z` and `w ≠ conj z`, and evaluate real polynomials at
them. Then `{f : f'(z) = 0}` and `{f : f(z) = f(w)}` are maximal subalgebras of `ℝ[x]` of
codimension two. The full classification of the maximal subalgebras is not formalized. The
examples and their proofs are this submission's own.

Formalization. Subalgebras are Mathlib's `Subalgebra ℝ ℝ[X]`: they contain `1`, as in the
examples on the page. A maximal subalgebra is a coatom of the lattice of subalgebras (`IsCoatom`:
proper, and only `⊤` is strictly larger). `aeval z f` is the value of `f` at `z ∈ ℂ`, `derivative`
is the formal derivative, and the codimension is the `ℝ`-dimension of the quotient of `ℝ[X]` by
the subalgebra seen as a subspace.
-/

namespace OMA.S_mo_316933

open Polynomial

theorem main :
    (∀ z : ℂ, z.im ≠ 0 → ∃ A : Subalgebra ℝ ℝ[X],
      (A : Set ℝ[X]) = {f | aeval z (derivative f) = 0} ∧ IsCoatom A ∧
        Module.finrank ℝ (ℝ[X] ⧸ Subalgebra.toSubmodule A) = 2) ∧
    (∀ z w : ℂ, z.im ≠ 0 → w.im ≠ 0 → w ≠ z → w ≠ (starRingEnd ℂ) z →
      ∃ A : Subalgebra ℝ ℝ[X], (A : Set ℝ[X]) = {f | aeval z f = aeval w f} ∧ IsCoatom A ∧
        Module.finrank ℝ (ℝ[X] ⧸ Subalgebra.toSubmodule A) = 2) := by
  sorry

end OMA.S_mo_316933
