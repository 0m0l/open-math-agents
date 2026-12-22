import Mathlib

/-!
# Strictness of almost periodic functions inside bounded Bohr-continuous functions
Source: https://mathoverflow.net/questions/506494

Does the inclusion become strict for a concrete group such as the additive real line?
Yes. The function in the proof is the ratio of the distance to zero in the first circle
coordinate to the sum of two circle distances. Its coordinates are x and √2 x modulo 1,
and the second distance is measured to 1/2 modulo 1. The statement expresses the Bohr
topology as the initial topology of the usual continuous circle-valued characters and
expresses uniform closure by approximation to every positive error. It gives the requested
counterexample on ℝ. The reference request and the question of general conditions for
equality are outside its scope. The source page has no answers.
-/

namespace OMA.S_mo_506494

abbrev Character := {χ : AddChar ℝ Circle // Continuous χ}

noncomputable def bohrTopology : TopologicalSpace ℝ :=
  ⨅ χ : Character, TopologicalSpace.induced (χ.val : ℝ → Circle) inferInstance

def characterFunctions : Set (ℝ → ℂ) :=
  Set.range (fun (χ : Character) (x : ℝ) => (χ.val x : ℂ))

def almostPeriodic : Set (ℝ → ℂ) :=
  {f | ∀ ε : ℝ, 0 < ε →
    ∃ g ∈ Submodule.span ℂ characterFunctions, ∀ x, ‖f x - g x‖ < ε}

theorem main :
    ∃ f : ℝ → ℂ, @Continuous ℝ ℂ bohrTopology inferInstance f ∧
      (∃ C : ℝ, ∀ x : ℝ, ‖f x‖ ≤ C) ∧ f ∉ almostPeriodic := by
  sorry

end OMA.S_mo_506494
