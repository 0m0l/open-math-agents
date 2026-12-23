import Mathlib

/-!
# Proof that the second Borel cohomology group of (ℝ, +) is trivial

Source: https://mathoverflow.net/questions/195686

The question asks for a direct proof that the second Borel cohomology group of `(ℝ, +)` with
trivial action on the circle group `S¹` (`Circle`) is trivial: every Borel measurable 2-cocycle
`c : ℝ × ℝ → Circle` satisfying `c (x, y) * c (x + y, z) = c (x, y + z) * c (y, z)` for all
`x, y, z : ℝ` is a Borel 2-coboundary, i.e., there exists a Borel measurable `f : ℝ → Circle`
such that `c (x, y) = f x * f y * (f (x + y))⁻¹` for all `x, y : ℝ`.
-/

namespace OMA.S_mo_195686

/-- A Borel measurable 2-cocycle on `(ℝ, +)` with trivial action on `Circle`. -/
def IsBorel2Cocycle (c : ℝ × ℝ → Circle) : Prop :=
  Measurable (fun p => (c p : ℂ)) ∧
    ∀ x y z : ℝ, c (x, y) * c (x + y, z) = c (x, y + z) * c (y, z)

/-- Every Borel 2-cocycle on `(ℝ, +)` with values in `Circle` is a Borel 2-coboundary. -/
theorem main :
    ∀ c : ℝ × ℝ → Circle, IsBorel2Cocycle c →
      ∃ f : ℝ → Circle, Measurable (fun x => (f x : ℂ)) ∧
        ∀ x y : ℝ, c (x, y) = f x * f y * (f (x + y))⁻¹ := by
  sorry

end OMA.S_mo_195686
