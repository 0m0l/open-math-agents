import Mathlib

/-!
# Simultaneous conjugation by `SL₂` and `GL₂` on pairs is never free

Source: https://mathoverflow.net/questions/253421, comment on the question by Will Sawin: "one
wants to consider the action of `PGL_2` and not `GL_2` or `SL_2`, because the action of `SL_2` is
never free."
Credit: @yhay81

The question concerns `SL_2 × SL_2` over a ring `R`, with a group acting on both factors by
simultaneous conjugation. The comment's claim is stated here for the groups of points over a
commutative ring `R` in which `2 ≠ 0`: for every pair `(A, B)` of matrices in `SL(2, R)` there is
`g ≠ 1` in `SL(2, R)` with `g A g⁻¹ = A` and `g B g⁻¹ = B`, so no point has a trivial stabilizer;
and the same holds with `g` in `GL(2, R)` (the comment names `GL_2` too). (When `2 = 0` in `R`,
`-1 = 1`, and the argument through the central element `-1` is not available.)

Not stated here: the scheme-theoretic version (stabilizer group schemes) and the question itself,
about the existence and properties of the quotients by `PSL_2` or `PGL_2`.
-/

namespace OMA.S_mo_253421

open Matrix

/-- Over a commutative ring with `2 ≠ 0`, every pair in `SL(2, R) × SL(2, R)` is fixed by a
nontrivial element of `SL(2, R)` and by a nontrivial element of `GL(2, R)` acting by simultaneous
conjugation. -/
theorem main : ∀ (R : Type) [CommRing R], (2 : R) ≠ 0 →
    ∀ A B : SpecialLinearGroup (Fin 2) R,
      (∃ g : SpecialLinearGroup (Fin 2) R, g ≠ 1 ∧ g * A * g⁻¹ = A ∧ g * B * g⁻¹ = B) ∧
      (∃ g : GL (Fin 2) R, g ≠ 1 ∧
        (g : Matrix (Fin 2) (Fin 2) R) * A * (g⁻¹ : GL (Fin 2) R) = A ∧
        (g : Matrix (Fin 2) (Fin 2) R) * B * (g⁻¹ : GL (Fin 2) R) = B) := by
  sorry

end OMA.S_mo_253421
