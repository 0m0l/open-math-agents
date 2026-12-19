import Mathlib

/-!
# How many ways are there to pick $n$ points on the finite affine plane $(\Bbb F_q)^2$ such that no three are collinear?
Source: https://mathoverflow.net/questions/438470

QUESTION. Let `f_n(q)` be the number of `n`-point subsets of the affine plane `F_q × F_q` with no
three points collinear, where `(a₀,b₀), (a₁,b₁), (a₂,b₂)` count as collinear iff the determinant
`|1 1 1; a₀ a₁ a₂; b₀ b₁ b₂|` vanishes (the asker's criterion; in a comment the asker says the points
are unlabeled). The asker conjectures that `f_n` is a polynomial in `q` for each fixed `n` and asks
"Is this conjecture true?". As an example the asker also asks how many ways there are to pick 5
points in `F_32 × F_32`, no three collinear.

ANSWER. The conjecture is false, already for `n = 7`: no polynomial (with complex, hence also with
rational, coefficients) takes the value `f_7(q)` at the order `q` of every finite field. More
precisely, one polynomial gives `f_7(q)` for every field of odd order and differs from `f_7(q)` for
every field of even order (characteristic 2 adds a correction term coming from Fano configurations).
For the example, `f_5(32) = 6795662573568`, for every field with 32 elements.

HOW THE LEAN STATEMENT ENCODES IT. `countArcs K n` is `f_n(|K|)` for a finite field `K`: the number of
`n`-element finsets of `K × K` in which any three distinct points have nonzero determinant
`det !![1, 1, 1; a.1, b.1, c.1; a.2, b.2, c.2]`, exactly the asker's test. `main` has three parts:
(1) there is no `P : ℂ[X]` with `P(|K|) = f_7(K)` for all finite fields `K` (the negation of the
conjecture at `n = 7`, which refutes "for every fixed `n`, `f_n` is a polynomial");
(2) there is `P : ℚ[X]` such that for every finite field `K`, `P(|K|) = f_7(K)` holds exactly when
`|K|` is odd;
(3) every field `K` with 32 elements has `f_5(K) = 6795662573568`.

SCOPE. The post makes the title's "how many ways" precise as the polynomiality conjecture, which
part (1) refutes. No closed formula for general `n` is given; part (1) shows that no single
polynomial in `q` can be one.

KNOWN. The answer is known. The number of 7-arcs in the projective plane `PG(2,q)` depends on the
parity of `q` (D. G. Glynn, Rings of geometries II, J. Combin. Theory Ser. A 49 (1988)); the affine
counts follow (Kaplan, Kimport, Lawrence, Peilen, Weinreich, Counting arcs in projective planes via
Glynn's algorithm, https://arxiv.org/abs/1612.05246). A 2026 answer on the asker's Math.SE
cross-post (https://math.stackexchange.com/questions/4504250) lists the affine formulas with the
characteristic-2 term for `n = 7`, citing that paper; a comment there by David Speyer predicted the
parity effect at `n = 7`. The MathOverflow page itself has no answer to the conjecture.
-/

namespace OMA.S_mo_438470

/-- `countArcs K n = f_n(|K|)`: the number of `n`-point subsets of the affine plane `K × K` with no
three distinct points collinear, collinearity being the vanishing of the asker's determinant. -/
noncomputable def countArcs (K : Type) [Field K] [Fintype K] (n : ℕ) : ℕ := by
  classical
  exact (((Finset.univ : Finset (K × K)).powersetCard n).filter fun S =>
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
      Matrix.det !![(1 : K), 1, 1; a.1, b.1, c.1; a.2, b.2, c.2] ≠ 0).card

theorem main :
    (¬ ∃ P : Polynomial ℂ, ∀ (K : Type) [Field K] [Fintype K],
        P.eval (Fintype.card K : ℂ) = (countArcs K 7 : ℂ)) ∧
    (∃ P : Polynomial ℚ, ∀ (K : Type) [Field K] [Fintype K],
        (P.eval (Fintype.card K : ℚ) = (countArcs K 7 : ℚ) ↔ Odd (Fintype.card K))) ∧
    (∀ (K : Type) [Field K] [Fintype K],
        Fintype.card K = 32 → countArcs K 5 = 6795662573568) := by
  sorry

end OMA.S_mo_438470
