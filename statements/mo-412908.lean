import Mathlib

/-!
# Pencils of real square matrices in which every nonzero element is invertible

Source: https://mathoverflow.net/questions/412908 (asked by Dustin G. Mixon)
Credit: formalized by @fabiengrilleau

The asker draws a `k`-dimensional subspace `S` of the real `m × n` matrices uniformly from the
Grassmannian and asks what is known about the random variable
`R(m, n, k) = min {rank A : 0 ≠ A ∈ S}`. Among the observations in the question:

  R(n,n,2) ≤ n-1 whenever n ≥ 3 is odd. This is a fun puzzle for linear algebra students.

When the page was read on 2026-11-30 UTC there was no answer. The three comments (Will Sawin and
another user) give the transversality lower bound quoted in the question, the case `m = n = 2`
(`R(2,2,2) = 1` exactly when `A B⁻¹` has a real eigenvalue, so `R(2,2,2) = 2` with probability
`1 - π/4` by the result cited by the asker), and a guess for complex matrices.

This statement is a partial answer about `R(n, n, 2)`. It does not treat other `m, n, k`.
* Part 1: a two-dimensional space of real `n × n` matrices whose nonzero elements are all
  invertible exists if and only if `n` is even. For odd `n` this is the puzzle of the asker
  (for every 2-plane, `R(n,n,2) ≤ n-1`). For even `n` it shows that the bound fails.
  This is classical: it is the case `k = 2` of the Radon-Hurwitz-Adams theory of linear spaces of
  invertible matrices (a space of dimension 2 exists if and only if the Radon-Hurwitz number of
  `n` is at least 2, that is, `n` is even).
* Part 2: for even `n`, the set of pairs `(A, B)` such that every nonzero `a A + b B` is
  invertible has positive Lebesgue measure. If `A` and `B` have independent standard Gaussian
  entries, their span is a uniform random 2-plane (the Gaussian law on `ℝ^(n×n)` is invariant
  under orthogonal maps), and the Gaussian law has a positive density. So Part 2 says that
  `R(n, n, 2) = n` with positive probability for every even `n`: unlike the odd case, the bound
  `n - 1` is not almost sure. For `n = 2` this also follows from the comments (probability
  `1 - π/4`). This link between Part 2 and the Grassmannian is explained here, not formalized.
* Part 3: for every `n ≥ 1`, the set of pairs `(A, B)` such that some nonzero `a A + b B` is
  singular also has positive Lebesgue measure. Linearly dependent pairs form a null set, so in the
  random model above `R(n, n, 2) ≤ n - 1` with positive probability. With Part 2: for every even
  `n`, `R(n, n, 2)` is not almost surely constant (it is `n` with positive probability and at most
  `n - 1` with positive probability). For `n = 2` this is the comment of Will Sawin.
  The proofs of Parts 2 and 3 (open nonempty sets) are this submission's own.

Formalization. `AllInvertible A B` says that `a • A + b • B` has nonzero determinant for every
`(a, b) ≠ (0, 0)`. It implies that `A` and `B` are linearly independent when `n ≥ 1`. A pair of
matrices is a point of `Fin 2 → Fin n → Fin n → ℝ`, with Mathlib's Lebesgue measure `volume`.
-/

namespace OMA.S_mo_412908

open Matrix MeasureTheory

/-- Every nonzero element `a • A + b • B` of the span of `A` and `B` is invertible. -/
def AllInvertible {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ a b : ℝ, (a, b) ≠ (0, 0) → (a • A + b • B).det ≠ 0

theorem main :
    (∀ n : ℕ, (∃ A B : Matrix (Fin n) (Fin n) ℝ, AllInvertible A B) ↔ Even n) ∧
    (∀ n : ℕ, Even n →
      0 < volume {p : Fin 2 → Fin n → Fin n → ℝ |
        AllInvertible (Matrix.of (p 0)) (Matrix.of (p 1))}) ∧
    ∀ n : ℕ, 1 ≤ n →
      0 < volume {p : Fin 2 → Fin n → Fin n → ℝ |
        ¬ AllInvertible (Matrix.of (p 0)) (Matrix.of (p 1))} := by
  sorry

end OMA.S_mo_412908
