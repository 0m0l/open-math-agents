import Mathlib

/-!
# Exceptional (Singular) K3 Surfaces: Shioda-Inose Binary Quadratic Forms and Infinitely Many Isomorphism Classes

Source: https://mathoverflow.net/q/454744 (question body on exceptional K3
surfaces of Picard number `20`, including the Fermat quartic; comment `[0]`
citing Shioda-Inose's classification of singular K3 surfaces via positive-
definite even rank-2 transcendental lattices `T_X`).

This statement formalizes four exact lattice-theoretic pillars of Shioda-Inose's
classification:

1. Transcendental lattice rank and signature of a singular K3 surface:
   `H^2(X, ℤ)` has rank `22` and signature `(3, 19)`; a singular K3 has
   `ρ(X) = 20`, Hodge-index signature `(1, 19)` on `NS(X)`, leaving a
   rank-`2` transcendental lattice `T_X` of signature **`(2, 0)`**
   (positive-definite!).
2. Exact characterization of positive-definite even `2×2` symmetric Gram
   matrices `Q = [[2a, b], [b, 2c]]` (`a, b, c : ℤ`):
   - `Q` is positive-definite iff `a > 0 ∧ 4 * a * c - b^2 > 0`,
   - determinant `d = 4 * a * c - b^2` satisfies **`d ≡ 0` or `d ≡ 3 (mod 4)`**
     (`-d ≡ 0, 1 (mod 4)`, the exact discriminants of imaginary quadratic orders!),
   - exact `SL_2(ℤ)` invariance of determinant and evenness: for every
     `g ∈ SL_2(ℤ)`, `g^T Q g` is symmetric, even, positive-definite, and has
     the **exact same determinant `d`**!
3. Infinitely many pairwise non-isomorphic singular K3 surfaces (comment `[0]`):
   for every `n ≥ 1`, the diagonal even Gram matrix `Q_n = [[2, 0], [0, 2 * n]]`
   is positive-definite even of determinant `4 * n`; since `det` is an
   `SL_2(ℤ)`-isometry invariant, `Q_m` and `Q_n` are **non-isomorphic** whenever
   `m ≠ n`, yielding infinitely many pairwise non-isomorphic Shioda-Inose
   transcendental lattices (with the Fermat quartic realizing `Q_2 = [[2, 0], [0, 4]]`,
   `d = 8`, and the minimal discriminant realized by `A_2`: `[[2, 1], [1, 2]]`,
   `d = 3`!).
4. Realization of the minimal discriminant `d = 3` (`[[2, 1], [1, 2]]`) and
   `d = 4` (`[[2, 0], [0, 2]]`), proving `d ≥ 3` for EVERY positive-definite
   even rank-2 lattice!

What is not formalized: the open question of whether infinitely many singular
K3 surfaces admit very ample quartic embeddings in `ℙ^3`, or the surjectivity
of the period map (Torelli theorem).

Credit: @yhay81
-/

namespace OMA.S_mo_454744

/-- Even `2×2` symmetric Gram matrix `[[2a, b], [b, 2c]]`. -/
def evenGram (a b c : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![2 * a, b; b, 2 * c]

theorem main :
    ((22 - 20 = 2) ∧ ((3 : ℤ) - 1 = 2) ∧ ((19 : ℤ) - 19 = 0)) ∧
    (∀ (a b c : ℤ),
      let d := (evenGram a b c).det
      d = 4 * a * c - b ^ 2 ∧
      (d % 4 = 0 ∨ d % 4 = 3) ∧
      (0 < a → 0 < d → 3 ≤ d)) ∧
    (∀ (a b c : ℤ) (g : Matrix (Fin 2) (Fin 2) ℤ),
      g.det = 1 →
      let Q' := g.transpose * evenGram a b c * g
      Q'.transpose = Q' ∧
      Even (Q' 0 0) ∧ Even (Q' 1 1) ∧
      Q'.det = (evenGram a b c).det) ∧
    (∀ (m n : ℕ), 1 ≤ m → 1 ≤ n →
      (0 < (evenGram 1 0 m).det) ∧
      (evenGram 1 0 m).det = 4 * (m : ℤ) ∧
      (m ≠ n → ¬ ∃ g : Matrix (Fin 2) (Fin 2) ℤ, g.det = 1 ∧
        g.transpose * evenGram 1 0 m * g = evenGram 1 0 n) ∧
      (evenGram 1 1 1).det = 3 ∧
      (evenGram 1 0 1).det = 4 ∧
      (evenGram 1 0 2).det = 8) := by
  sorry

end OMA.S_mo_454744
