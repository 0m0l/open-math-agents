import Mathlib

/-!
# When is a Function a Flow

Source: https://mathoverflow.net/questions/479212
Credit: @marcusbuffett

A continuous injective self-map of Euclidean space is the time-one map of
an autonomous Lipschitz vector field if and only if it extends to a
one-parameter group whose time derivative exists at zero at every point
and is a Lipschitz function of the starting point. The criterion checks
differentiability in time only at zero.
-/

namespace OMA.S_mo_479212

def IsAutonomousTimeOne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) : Prop :=
  ∃ (v : E → E) (K : NNReal) (F : ℝ → E → E),
    LipschitzWith K v ∧ F 0 = id ∧ F 1 = f ∧
    ∀ t x, HasDerivAt (fun s => F s x) (v (F t x)) t

def HasDifferentiableGroupExtension {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) : Prop :=
  ∃ (F : ℝ → E → E) (K : NNReal),
    F 0 = id ∧ F 1 = f ∧ (∀ s t x, F (s + t) x = F s (F t x)) ∧
    (∀ x, DifferentiableAt ℝ (fun t => F t x) 0) ∧
    LipschitzWith K (fun x => deriv (fun t => F t x) 0)

theorem main :
  ∀ (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
    Continuous f → Function.Injective f →
    (IsAutonomousTimeOne f ↔ HasDifferentiableGroupExtension f) := by
  sorry

end OMA.S_mo_479212
