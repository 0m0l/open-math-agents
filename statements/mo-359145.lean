import Mathlib

/-! # Covering number for the unit ball in a reproducing kernel Hilbert space
https://mathoverflow.net/questions/359145

The question asks for covering numbers of an RKHS unit ball.  In the intrinsic
RKHS norm, the relevant negative result is that an infinite-dimensional RKHS
unit ball cannot have a finite cover by balls of radius strictly below one.
The continuous evaluation maps below express the RKHS realization as a space
of functions; the argument is metric/Hilbertian and hence also applies to the
Sobolev RKHS when it is infinite-dimensional. -/
namespace OMA.S_mo_359145

theorem main :
    ∀ (X H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      [CompleteSpace H] (eval : X → H →L[ℝ] ℝ),
      (∀ f g : H, (∀ x, eval x f = eval x g) → f = g) →
      ¬ FiniteDimensional ℝ H →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ C : Finset H, ∃ f : H, ‖f‖ ≤ 1 ∧ ∀ c ∈ C, ε < dist f c := by sorry

end OMA.S_mo_359145
