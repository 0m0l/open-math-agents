import Mathlib.Analysis.Complex.Trigonometric

/-! # Triangulations of conformal manifolds (Möbius automorphisms of the unit disk)
Source: https://mathoverflow.net/questions/345701
Credit: @yhay81

MO 345701 notes that the open unit disk has a 3-dimensional conformal automorphism
group (parametrized by `a ∈ ℂ` with `‖a‖ < 1` and `θ ∈ ℝ`).

We formalize the fundamental algebraic and bijectivity properties of the Möbius
transformation `φ(z) = exp(i θ) * (z - a) / (1 - star a * z)`:
1. The norm identity `‖1 - star a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2)`
   holds for all `a, z : ℂ`.
2. For `‖a‖ < 1` and `θ : ℝ`, `φ` restricts to a bijection from the open unit disk
   `{z : ℂ | ‖z‖ < 1}` onto itself (`Set.BijOn`).
3. For `‖a‖ < 1` and `θ : ℝ`, `φ` restricts to a bijection from the unit circle
   `{z : ℂ | ‖z‖ = 1}` onto itself (`Set.BijOn`).
-/
namespace OMA.S_mo_345701

noncomputable def mobius (a : ℂ) (θ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * θ) * (z - a) / (1 - star a * z)

theorem main :
    (∀ (a z : ℂ),
      ‖1 - star a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2)) ∧
    (∀ (a : ℂ) (θ : ℝ), ‖a‖ < 1 →
      Set.BijOn (mobius a θ) {z : ℂ | ‖z‖ < 1} {z : ℂ | ‖z‖ < 1} ∧
      Set.BijOn (mobius a θ) {z : ℂ | ‖z‖ = 1} {z : ℂ | ‖z‖ = 1}) := by
  sorry

end OMA.S_mo_345701
