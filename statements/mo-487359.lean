import Mathlib

/-!
# Solvability and perfection of SL(2, F) over finite fields

Source: https://mathoverflow.net/questions/487359 (question body and comments on the question).
Credit: @yhay81

Question 1 asks when `G(F_p)` is solvable for a semisimple algebraic group `G` over a finite
field `F_p`. Comments on the question assert that for `G` simply connected the only solvable
cases are `SL_2(F_2)`, `SL_2(F_3)`, and `SU_3(F_2)`, and that otherwise `G(F_q)` is usually
perfect (suggesting `q > 4` or `p > 3`).

This theorem settles the full `SL_2` family over every finite field `F` (not only prime
fields): `SL(2, F)` is solvable if and only if `|F| ≤ 3` (i.e., `F ≅ F_2` or `F ≅ F_3`),
and `SL(2, F)` is perfect (`commutator = ⊤`) if and only if `|F| ≥ 4`.

Not stated here: the classification of solvability for semisimple algebraic groups other than
`SL_2` (such as `SU_3(F_2)`, `Sp_4(F_2)`, `G_2(F_2)`), nor Questions 2 and 3 on faithful
semisimple and irreducible representations of `G(F_p)`.
-/

namespace OMA.S_mo_487359

/-- For every finite field `F`, `SL(2, F)` is solvable iff `|F| ≤ 3`, and `SL(2, F)` is
perfect (`commutator = ⊤`) iff `|F| ≥ 4`. -/
theorem main :
    ∀ (F : Type) [Field F] [Fintype F],
      (IsSolvable (Matrix.SpecialLinearGroup (Fin 2) F) ↔ Fintype.card F ≤ 3) ∧
      (commutator (Matrix.SpecialLinearGroup (Fin 2) F) = ⊤ ↔ 4 ≤ Fintype.card F) := by sorry

end OMA.S_mo_487359
