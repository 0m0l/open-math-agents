import Mathlib

/-!
# Alexander polynomial of a twisted Whitehead double: the Seifert matrix computation

Source: https://mathoverflow.net/questions/503292, answer (score 2) giving the Seifert matrix.
Credit: @yhay81

The question asks for a formula for the Alexander polynomial of a twisted Whitehead double.
One answer says that, for a genus-1 Seifert surface and a suitable basis, the Seifert matrix of
the `n`-twisted Whitehead double is `V = !![n, 0; 1, -1]`, "so the Alexander polynomial is
`-n t⁻¹ + (2n+1) - n t`" (the other answer gives the same, `2p + 1 - p(t + t⁻¹)`). This file
states the algebraic step of that answer: for every integer `n`, with `V = !![n, 0; 1, -1]`,
`det(V - t Vᵀ) = -n t² + (2n+1) t - n` in `ℤ[t]`, i.e. `t` times `-n t⁻¹ + (2n+1) - n t`.

Not stated here: the knot theory (that `V` is a Seifert matrix of the twisted Whitehead double,
the satellite formula, and the sign conventions the answer warns about).
-/

namespace OMA.S_mo_503292

open Polynomial

/-- The Seifert matrix `!![n, 0; 1, -1]` with entries in `ℤ[t]`. -/
noncomputable def V (n : ℤ) : Matrix (Fin 2) (Fin 2) ℤ[X] := !![C n, 0; 1, -1]

theorem main :
    ∀ n : ℤ, (V n - (X : ℤ[X]) • (V n).transpose).det = -C n * X ^ 2 + C (2 * n + 1) * X - C n := by
  sorry

end OMA.S_mo_503292
