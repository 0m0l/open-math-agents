import Mathlib

/-!
# Overlapping decomposition of complete homogeneous symmetric polynomials (case a ≥ 0)

Source: https://arxiv.org/abs/2106.11568 (Florian Aigner, Ilse Fischer, *The relation between
alternating sign matrices and descending plane partitions: n+3 pairs of equivalent statistics*,
Lemma 16, label lem: sum dec of h, Section 7)

> Let $a,b,n$ be integers with $1 \leq b \leq n$, then
> $$h_a(X_1,\ldots,X_n) = \sum_{l=0}^{b-1}h_{a-l}(X_{b-l},\ldots,X_{n}) h_{l}(X_1,\ldots,X_{b-l}).$$

where (Section 5 of the paper) for non-negative integers $k$
$h_k(X_1,\ldots,X_n) = \sum_{l_1+\dots+l_n=k,\ l_i \ge 0} X_1^{l_1} \cdots X_n^{l_n}$, and for negative $k$
the paper uses an extension with $h_k(X_1,\ldots,X_n)=0$ if $-n < k < 0$.

What is stated: special case a ≥ 0 of the lemma (a is a natural number; b, n are as in the paper,
1 ≤ b ≤ n). The case a < 0, which needs the paper's extension of h_k to negative k by Laurent
polynomials, is not stated here. For a ≥ 0, a term with l > a has index a - l with
-(n - b + l + 1) < a - l < 0, where n - b + l + 1 is the number of variables X_{b-l}, …, X_n, so
it vanishes by the paper's convention; this is why such terms are written as 0 below.

Conventions: the indeterminates X_1, X_2, … are arbitrary elements `X i` of an arbitrary
commutative ring `R` (equivalent to the polynomial identity). For a finite index set `S`,
`h X k S` is the sum over all exponent vectors `e` supported on `S` with `∑ e = k` (Mathlib's
`Finset.finsuppAntidiag S k`) of `∏_{i ∈ S} X_i ^ e_i`, i.e. h_k of the variables X_i, i ∈ S.
The variable lists X_{b-l}, …, X_n and X_1, …, X_{b-l} are `Finset.Icc (b - l) n` and
`Finset.Icc 1 (b - l)` (here l ≤ b - 1, so b - l ≥ 1 is an honest difference);
`∑_{l=0}^{b-1}` is `∑ l ∈ Finset.range b`.
-/

namespace OMA.S_arxiv_2106_11568

/-- The complete homogeneous symmetric polynomial `h_k` in the variables `X i`, `i ∈ S`. -/
def h {R : Type} [CommRing R] (X : ℕ → R) (k : ℕ) (S : Finset ℕ) : R :=
  ∑ e ∈ S.finsuppAntidiag k, ∏ i ∈ S, X i ^ e i

theorem main : ∀ {R : Type} [CommRing R] (X : ℕ → R) (a b n : ℕ), 1 ≤ b → b ≤ n →
    h X a (Finset.Icc 1 n) =
      ∑ l ∈ Finset.range b,
        (if l ≤ a then h X (a - l) (Finset.Icc (b - l) n) else 0) *
          h X l (Finset.Icc 1 (b - l)) := by
  sorry

end OMA.S_arxiv_2106_11568
