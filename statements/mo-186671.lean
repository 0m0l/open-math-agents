import Mathlib

/-!
# The algebraic numbers are algebraically closed

Source: https://mathoverflow.net/questions/186671

The question asks for a constructive proof of the classical fact that the field of algebraic numbers
is algebraically closed. Here the algebraic numbers are the complex numbers algebraic over ℚ
(`algebraicClosure ℚ ℂ`), and the statement formalized is the classical fact itself.
-/

namespace OMA.S_mo_186671

theorem main : IsAlgClosed (algebraicClosure ℚ ℂ) := by
  sorry
end OMA.S_mo_186671
