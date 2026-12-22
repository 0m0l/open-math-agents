import Mathlib
/-! # Computing the Chern class for a flat line bundle using the holonomy group?
https://mathoverflow.net/questions/61040

Use the surface-group presentation and the exponential-sequence cocycle model of the integral first Chern class. The character is the holonomy for a unitary line, or the phase of the determinant of arbitrary complex holonomy (the only Chern class in positive degree on a surface is c₁). For *any* choice of arguments of the character, its integral winding cocycle is a coboundary. Angles are measured in radians.
-/
namespace OMA.S_mo_61040
abbrev Gen (g : ℕ) := Fin g × Bool
def rel (g : ℕ) : FreeGroup (Gen g) := ((List.finRange g).map fun i => let a := FreeGroup.of (i,false); let b := FreeGroup.of (i,true); a*b*a⁻¹*b⁻¹).prod
abbrev Surface (g : ℕ) := PresentedGroup ({rel g} : Set (FreeGroup (Gen g)))
theorem main : ∀ (g : ℕ), 2 ≤ g → ∀ (ρ : Surface g →* Circle) (θ : Surface g → ℝ), (∀ x, Circle.exp (θ x) = ρ x) → ∃ n : Surface g → ℤ, ∀ x y, θ x + θ y - θ (x*y) = ((n x + n y - n (x*y) : ℤ) : ℝ) * (2*Real.pi) := by sorry
end OMA.S_mo_61040
