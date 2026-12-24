import Mathlib
/-! # Nonuniqueness in the two-point Berry–Robbins problem
https://mathoverflow.net/questions/441855

Use the Bloch sphere model of U(2)/T²: a unit vector v labels the ordered eigenspaces
of its Pauli matrix, positive first. Column exchange is negation and SU(2) acts
by the covering rotations. Use midpoint and nonzero displacement coordinates.
-/
namespace OMA.S_mo_441855
abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev M := Matrix (Fin 2) (Fin 2) ℂ
noncomputable def pauli (v : V) : M := !![(v 2 : ℂ), (v 0 : ℂ) - Complex.I * v 1; (v 0 : ℂ) + Complex.I * v 1, -(v 2 : ℂ)]
def Sol (f : V × V → V) : Prop :=
  ContDiffOn ℝ ⊤ f {p | p.2 ≠ 0} ∧ ∀ c d : V, d ≠ 0 → ‖f (c,d)‖ = 1 ∧
    f (c,-d) = -f (c,d) ∧ ∀ R : V ≃ₗᵢ[ℝ] V, R.toLinearEquiv.det = 1 → f (R c,R d) = R (f (c,d))
theorem main : ∃ f g : V × V → V, Sol f ∧ Sol g ∧ ¬ ∃ h : V × V → Matrix.unitaryGroup (Fin 2) ℂ,
    ∀ c d : V, d ≠ 0 → (∀ k : Matrix.specialUnitaryGroup (Fin 2) ℂ, Commute (h (c,d) : M) (k : M)) ∧
      (h (c,d) : M) * pauli (f (c,d)) = pauli (g (c,d)) * (h (c,d) : M) := by sorry
end OMA.S_mo_441855
