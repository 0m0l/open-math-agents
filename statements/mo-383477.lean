import Mathlib

namespace OMA.S_mo_383477

abbrev H : Type := lp (fun _ : ℤ => ℂ) 2

/-- The coordinate formula for the Schrödinger operator minus lambda times
the identity. It is in the operator domain precisely when this sequence
is square-summable. -/
def shifted (v : ℤ → ℂ) (lambda : ℂ) (u : H) (n : ℤ) : ℂ :=
  u (n - 1) + (v n - lambda) * u n + u (n + 1)

/-- MathOverflow 383477. Can a discrete Schrödinger operator on l²(Z)
with its maximal domain have empty spectrum? For every lambda, R is a
bounded inverse defined on all of l². The second identity ranges over
every u for which the coordinate formula agrees with an l² vector. -/
theorem main :
    ∃ v : ℤ → ℂ, ∀ lambda : ℂ, ∃ R : H →L[ℂ] H,
      (∀ (y : H) (n : ℤ), shifted v lambda (R y) n = y n) ∧
      (∀ u y : H, (∀ n : ℤ, shifted v lambda u n = y n) → R y = u) := by
  sorry

end OMA.S_mo_383477
