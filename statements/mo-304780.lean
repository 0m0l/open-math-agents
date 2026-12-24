import Mathlib

/-!
# The `ℙ¹`-family of ideals for `2 × 4` and `4 × 2` matrices (`OG₊(5, 10)` degeneration)

Source: https://mathoverflow.net/questions/304780 (question body).
Given a `2 × 4` matrix `X` and a `4 × 2` matrix `Y` (equivalently `2 × 4` matrix `Yᵀ` with rows
`y_{0,j}, y_{1,j}` matching the explicit equations in the post), the question defines a
`ℙ¹`-family of ideals parametrized by `[s : t]` using the 4 bilinear equations `X Yᵀ = 0` and
the 6 complementary `2 × 2` minor equations `s · minors(X) + t · minors∨(Y) = 0`.

Here we formalize the exact algebraic identities connecting those 10 equations over any
commutative integral domain `R`:
Let `m i j = X 0 i * X 1 j - X 0 j * X 1 i` and `n i j = Y 0 i * Y 1 j - Y 0 j * Y 1 i`.
1. Both `m` and `n` satisfy the Plücker relation
   `m 0 1 * m 2 3 - m 0 2 * m 1 3 + m 0 3 * m 1 2 = 0`.
2. Cauchy–Binet relates `X * Yᵀ` to the minors:
   `(X * Yᵀ).det = m 0 1 * n 0 1 + m 0 2 * n 0 2 + m 0 3 * n 0 3 + m 1 2 * n 1 2 + m 1 3 * n 1 3 + m 2 3 * n 2 3`.
3. On the nondegenerate locus (`s ≠ 0`, `t ≠ 0`, and at least one of the 6 `2 × 2` minors of `X`
   is nonzero), the 6 minor equations explicitly written in the question
   (`s * (-m 0 1) + t * n 2 3 = 0`, `s * m 1 3 + t * n 0 2 = 0`, `s * m 0 3 - t * n 1 2 = 0`,
    `s * m 1 2 - t * n 0 3 = 0`, `s * m 0 2 + t * n 1 3 = 0`, `s * (-m 2 3) + t * n 0 1 = 0`)
   automatically force all 4 bilinear equations `X * Yᵀ = 0` (and all 6 minors of `Y` not all zero).
4. At the degeneration fibers `s = 0` (with `t ≠ 0`) or `t = 0` (with `s ≠ 0`), the 6 equations
   reduce to vanishing of all `2 × 2` minors of `Y` or of `X`, respectively.

Not stated here: the projective scheme / Hilbert polynomial / flatness over `ℙ¹`, the
identification with `OG₊(5, 10)`, or Mukai's tetragonal genus-7 curves.

Credit: @yhay81
-/

namespace OMA.S_mo_304780

open Matrix

theorem main :
    ∀ (R : Type*) [CommRing R] [IsDomain R]
      (X Y : Matrix (Fin 2) (Fin 4) R) (s t : R),
      let m : Fin 4 → Fin 4 → R := fun i j => X 0 i * X 1 j - X 0 j * X 1 i
      let n : Fin 4 → Fin 4 → R := fun i j => Y 0 i * Y 1 j - Y 0 j * Y 1 i
      let minorEqs : Prop :=
        s * (-m 0 1) + t * n 2 3 = 0 ∧
        s * m 1 3 + t * n 0 2 = 0 ∧
        s * m 0 3 - t * n 1 2 = 0 ∧
        s * m 1 2 - t * n 0 3 = 0 ∧
        s * m 0 2 + t * n 1 3 = 0 ∧
        s * (-m 2 3) + t * n 0 1 = 0
      (m 0 1 * m 2 3 - m 0 2 * m 1 3 + m 0 3 * m 1 2 = 0) ∧
      (n 0 1 * n 2 3 - n 0 2 * n 1 3 + n 0 3 * n 1 2 = 0) ∧
      ((X * Yᵀ).det =
        m 0 1 * n 0 1 + m 0 2 * n 0 2 + m 0 3 * n 0 3 +
        m 1 2 * n 1 2 + m 1 3 * n 1 3 + m 2 3 * n 2 3) ∧
      (s ≠ 0 → t ≠ 0 → minorEqs →
        (m 0 1 ≠ 0 ∨ m 0 2 ≠ 0 ∨ m 0 3 ≠ 0 ∨ m 1 2 ≠ 0 ∨ m 1 3 ≠ 0 ∨ m 2 3 ≠ 0) →
        X * Yᵀ = 0 ∧
        (n 0 1 ≠ 0 ∨ n 0 2 ≠ 0 ∨ n 0 3 ≠ 0 ∨ n 1 2 ≠ 0 ∨ n 1 3 ≠ 0 ∨ n 2 3 ≠ 0)) ∧
      (s = 0 → t ≠ 0 →
        (minorEqs ↔ n 0 1 = 0 ∧ n 0 2 = 0 ∧ n 0 3 = 0 ∧ n 1 2 = 0 ∧ n 1 3 = 0 ∧ n 2 3 = 0)) ∧
      (t = 0 → s ≠ 0 →
        (minorEqs ↔ m 0 1 = 0 ∧ m 0 2 = 0 ∧ m 0 3 = 0 ∧ m 1 2 = 0 ∧ m 1 3 = 0 ∧ m 2 3 = 0)) := by
  sorry

end OMA.S_mo_304780
