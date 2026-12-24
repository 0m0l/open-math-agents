import Mathlib

/-!
# The maximum of the modulus is attained on the boundary

Source: https://mathoverflow.net/questions/145481
Credit: @vince-gonzalez

The post asks for a survey of criteria under which a holomorphic function is analytic on the
boundary of the pseudoconvex domain where it is defined.

Formalized here is the classical reason boundary behaviour is where the question lives: for a
function holomorphic on a bounded open set and continuous up to its closure, the maximum of the
modulus over the closure is attained at a point of the frontier. Whatever the function does, the
boundary is where its size is decided, which is why criteria for boundary regularity are stated
there.

NOT captured: several complex variables, pseudoconvexity, real analyticity across the boundary,
extension of the function past it, and the survey the post asks for. The statement proved here is
for one complex variable.
-/

namespace OMA.S_mo_145481

theorem main : ∀ (f : ℂ → ℂ) (U : Set ℂ), Bornology.IsBounded U → U.Nonempty →
    DiffContOnCl ℂ f U → ∃ z ∈ frontier U, IsMaxOn (norm ∘ f) (closure U) z := by
  sorry

end OMA.S_mo_145481
