import Mathlib

/-!
# Existence of diagonalizing coordinates for the metric tensor

Source: https://mathoverflow.net/questions/164960
Credit: @yhay81

The question asks about local diagonalizing coordinates and additive
decompositions of Einstein metrics, and recalls in its second paragraph the
classical Jordan–Chevalley decomposition theorem for complex matrices: any
matrix `M ∈ GL(n, ℂ)` (in fact, any `M ∈ M_n(ℂ)`) can be written as `M = D + N`
with `D` diagonalizable and `N` nilpotent (and commuting, uniquely).

This statement formalizes the additive Jordan–Chevalley decomposition over `ℂ`
for all `n × n` complex matrices `M : Matrix (Fin n) (Fin n) ℂ`: there exists a
unique pair `(D, N)` such that `M = D + N`, `D * N = N * D`, `D` is
diagonalizable over `ℂ` (i.e. `P⁻¹ * D * P = Matrix.diagonal d` for some
`P : Matrix.GeneralLinearGroup (Fin n) ℂ` and `d : Fin n → ℂ`), and
`IsNilpotent N`.

Not stated here: the multiplicative Jordan–Chevalley decomposition, extensions
to semisimple Lie groups, or the differential-geometric question on Einstein
metrics and diagonalizing coordinates.
-/

namespace OMA.S_mo_164960

theorem main :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ),
      ∃! p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ,
        M = p.1 + p.2 ∧
        p.1 * p.2 = p.2 * p.1 ∧
        (∃ (P : Matrix.GeneralLinearGroup (Fin n) ℂ) (d : Fin n → ℂ),
          ((P⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
            p.1 * (P : Matrix (Fin n) (Fin n) ℂ) = Matrix.diagonal d) ∧
        IsNilpotent p.2 := by
  sorry

end OMA.S_mo_164960
