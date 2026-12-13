import Mathlib

/-!
# When does a change of basis preserve `u ∧ v`

Source: https://mathoverflow.net/questions/461278, comment on the question. The comment says the
quotient of `(ℂ^2)^m = (ℂ^m)^2` by `SL₂` is the space of skew-symmetric `m × m` matrices of rank at
most 2, writing such matrices as `u ∧ v` and noting that for linearly independent `u, v`,
`(au + bv) ∧ (cu + dv) = u ∧ v` if and only if `ad - bc = 1`.

Conventions: for `u v : Fin m → ℂ`, `u ∧ v` is the skew-symmetric matrix with entries
`u i * v j - v i * u j`, written `vecMulVec u v - vecMulVec v u`; linear independence of `u, v` is
`LinearIndependent ℂ ![u, v]`.

Stated here: that `if and only if` step.

Credit: @yhay81

Not stated: the identification of the quotient with the rank `≤ 2` skew matrices, and the
question's hyperkähler quotient.
-/

namespace OMA.S_mo_461278

/-- `u ∧ v` as a skew-symmetric matrix. -/
def wedge {m : ℕ} (u v : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.vecMulVec u v - Matrix.vecMulVec v u

theorem main : ∀ (m : ℕ) (u v : Fin m → ℂ), LinearIndependent ℂ ![u, v] →
    ∀ a b c d : ℂ, wedge (a • u + b • v) (c • u + d • v) = wedge u v ↔ a * d - b * c = 1 := by
  sorry

end OMA.S_mo_461278
