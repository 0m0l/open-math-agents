import Mathlib

/-!
# Smoothed additive twists of a weight-one cusp form

Source: https://mathoverflow.net/questions/434791

The question and its comments ask for a bound on the smoothed additive twist
of the Fourier coefficients of a fixed weight-one cusp form of level N and
Dirichlet character χ. With the comment's scaling h(x) = w(x/B) for a fixed
smooth compactly supported w, we formalize the square-root bound stated in
Subhajit Jana's comment: the absolute value is O(√B), uniformly over all
integers a and all positive integer denominators q. The constant can depend
on the form and the test function.

The form is a Mathlib cusp form on Γ₁(N) with the indicated nebentypus law
on Γ₀(N). Its Fourier expansion at infinity starts at index 1. The character
is taken modulo N, so this also covers characters of conductor dividing N.
-/

open scoped ContDiff MatrixGroups
open CongruenceSubgroup UpperHalfPlane

namespace OMA.S_mo_434791

noncomputable def e (z : ℂ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)

theorem main :
    ∀ (N : ℕ), 0 < N → ∀ (χ : DirichletCharacter ℂ N)
    (f : CuspForm (↑(Gamma1 N) : Subgroup (GL (Fin 2) ℝ)) 1),
    (∀ (g : SL(2, ℤ)), g ∈ Gamma0 N → ∀ z : ℍ,
      f (g • z) = χ (g 1 1 : ZMod N) *
        ((g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ)) * f z) →
    ∀ (c : ℕ → ℂ),
    (∀ z : ℍ, HasSum (fun n : ℕ => c (n + 1) * e (((n : ℂ) + 1) * (z : ℂ))) (f z)) →
    ∀ (w : ℝ → ℂ), ContDiff ℝ ∞ w → HasCompactSupport w →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : ℝ), 1 ≤ B → ∀ (a : ℤ) (q : ℕ), 0 < q →
      ‖∑' n : ℕ, c (n + 1) * e (- (a : ℂ) / (q : ℂ) * ((n : ℂ) + 1)) *
        w (((n : ℝ) + 1) / B)‖ ≤ C * Real.sqrt B := by
  sorry

end OMA.S_mo_434791
