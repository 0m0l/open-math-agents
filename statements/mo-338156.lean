import Mathlib

/-!
# Random matrices from QR
Source: https://mathoverflow.net/questions/338156

QUESTION (in your own words): Let `M` be an `n × n` real matrix whose entries are i.i.d.
Gaussian, and let `M = Q R` be its QR decomposition, `Q` orthogonal and `R` upper triangular with
positive diagonal entries (Stewart's algorithm for a Haar orthogonal matrix takes `Q`). The asker
asks: "What is the distribution of `R`?"

ANSWER (the Bartlett decomposition): the entries of `R` on and above the diagonal are mutually
independent; an entry strictly above the diagonal is Gaussian with the same law as the entries of
`M`; the diagonal entry `R i i` (rows counted from `0`) has the law of the Euclidean norm of `n - i`
independent copies of an entry of `M` (for standard entries: a chi variable with `n - i` degrees of
freedom, so `R i i ^ 2` is chi-squared with `n - i` degrees of freedom); the entries below the
diagonal are `0`. Equivalently, the law of `R` is the product measure `ν` below.

This is KNOWN. Tropp, "A comparison principle for functions of a uniformly random subspace",
Probab. Theory Related Fields 153 (2012), doi:10.1007/s00440-011-0360-9, Proposition 4 (The
Bartlett Decomposition), for the QR factors `Q`, `R` of an `n × k` standard Gaussian matrix with
`k ≤ n`: "The diagonal entries are nonnegative and `X_i^2 ∼ χ^2_{n-i+1}`; the super-diagonal entries
`Y_ij ∼ N(0,1)`. Furthermore, all these random variables are mutually independent." (rows counted
from `1` there, so `n - i + 1` there is `n - i` here). Tropp refers to Muirhead, Aspects of
Multivariate Statistical Theory (1982), Section 3.2.4, Theorem 3.2.14 (Bartlett 1933), which states
it for the Cholesky factor `T` of a Wishart matrix `A = T' T`; here `R` is that factor for
`A = M' M = R' R`. No answer was posted on the MathOverflow page (checked
2026-12-09); the comments only point to Mezzadri's survey and to the Schur decomposition.

HOW THE LEAN STATEMENT ENCODES IT:
* The law of the entry array `(i, j) ↦ M i j` is `μ`, the product over all `n²` entries of the
  centered Gaussian `gaussianReal 0 v` with variance `v ≠ 0` (Stewart's algorithm uses `v = 1`; mean
  zero is part of the asker's setting, since only then is `Q` Haar distributed).
* Orthogonal is `Matrix.orthogonalGroup` (`Qᵀ Q = 1`); upper triangular is `R i j = 0` for `j < i`;
  positive diagonal is `0 < R i i`.
* Part 1: almost every such matrix has such a factorization (so the hypothesis of part 2 can be met).
* Part 2: for ANY probability space and ANY random matrices `M, Q, R` with `M` of law `μ` and, almost
  surely, `Q` orthogonal, `R` upper triangular with positive diagonal and `M = Q R`, the law of the
  entry array of `R` is `ν`. No measurability of `Q` or `R` is assumed. The factor `R` is determined
  by `M` (this is why part 2 is the law of "the" `R`): from `M = Q R` we get `Mᵀ M = Rᵀ R`, and an
  upper triangular `R` with positive diagonal is determined by `Rᵀ R` (if `Rᵀ R = Sᵀ S` then
  `S R⁻¹` is orthogonal and upper triangular with positive diagonal, hence `1`).
* `ν` is the product over rows `i` and columns `j` of: `dirac 0` if `j < i`; for `j = i`, the image
  of the product of `n - i` copies of `gaussianReal 0 v` under `z ↦ √(∑ k, z k ^ 2)`; and
  `gaussianReal 0 v` if `i < j`. Being a product measure, it says that all `n²` entries are
  independent with these laws (the full joint law of `R`, not only marginals).

The whole question is answered; nothing is left open.
-/

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_338156

theorem main : ∀ (n : ℕ) (v : NNReal), v ≠ 0 →
    let μ : Measure (Fin n → Fin n → ℝ) :=
      Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 v
    let ν : Measure (Fin n → Fin n → ℝ) :=
      Measure.pi fun i : Fin n => Measure.pi fun j : Fin n =>
        if j < i then Measure.dirac 0
        else if j = i then
          (Measure.pi fun _ : Fin (n - i) => gaussianReal 0 v).map
            fun z => Real.sqrt (∑ k, z k ^ 2)
        else gaussianReal 0 v
    (∀ᵐ A ∂μ, ∃ Q R : Matrix (Fin n) (Fin n) ℝ, Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
        (∀ i j, j < i → R i j = 0) ∧ (∀ i, 0 < R i i) ∧ Matrix.of A = Q * R) ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (M Q R : Ω → Matrix (Fin n) (Fin n) ℝ),
      P.map (fun ω i j => M ω i j) = μ →
      (∀ᵐ ω ∂P, Q ω ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ (∀ i j, j < i → R ω i j = 0) ∧
          (∀ i, 0 < R ω i i) ∧ M ω = Q ω * R ω) →
      P.map (fun ω i j => R ω i j) = ν := by
  sorry

end OMA.S_mo_338156
