import Mathlib

/-!
# Noncommuting Hermitian matrices: `A + u B` fails to be diagonalizable for two complex `u`

Source: https://mathoverflow.net/questions/164209

The question takes Hermitian matrices `A, B` in `M_n(ℂ)` with `A B ≠ B A` and asks whether there
are complex numbers `u ≠ v` such that neither `A + u B` nor `A + v B` is diagonalizable, noting
that this should follow from the Motzkin-Taussky theorem. We state exactly that: for Hermitian
`A, B` that do not commute there exist `u ≠ v` in `ℂ` with `A + u • B` and `A + v • B` both not
diagonalizable, where a matrix is diagonalizable when it is similar to a diagonal matrix.
-/

namespace OMA.S_mo_164209

/-- A square complex matrix is diagonalizable when it is similar to a diagonal matrix. -/
def IsDiagonalizable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ (P : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ), IsUnit P ∧ P * M * P⁻¹ = Matrix.diagonal d

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ),
    A.IsHermitian → B.IsHermitian → A * B ≠ B * A →
    ∃ u v : ℂ, u ≠ v ∧ ¬ IsDiagonalizable (A + u • B) ∧ ¬ IsDiagonalizable (A + v • B) := by
  sorry

end OMA.S_mo_164209
