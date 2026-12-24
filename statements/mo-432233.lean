import Mathlib

/-!
# The sign of the continuity equation for the forward DiPerna–Lions flow

This answers question 1 of MathOverflow 432233. The measure in the question is
the pushforward of Lebesgue measure along the forward flow of `b`. With that
convention the distributional equation uses plus divergence, and minus
divergence fails even for a globally Lipschitz field in one dimension.
-/

open MeasureTheory
open scoped ContDiff

namespace OMA.S_mo_432233

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def IsFlow (b : E → E) (X : ℝ → E → E) : Prop :=
  Continuous (Function.uncurry X) ∧
    (∀ x, X 0 x = x) ∧
    (∀ s t x, X (s + t) x = X s (X t x)) ∧
    (∀ t x, HasDerivAt (fun r => X r x) (b (X t x)) t)

def IsTest (φ : ℝ × E → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ {p | 0 < p.1}

noncomputable def timeTest (φ : ℝ × E → ℝ) (t : ℝ) (x : E) : ℝ :=
  fderiv ℝ φ (t,x) (1,0)

noncomputable def transportTest (b : E → E) (φ : ℝ × E → ℝ) (t : ℝ) (x : E) : ℝ :=
  fderiv ℝ φ (t,x) (0,b x)

def weakSign [MeasureSpace E] (s : ℝ) (b : E → E) (X : ℝ → E → E) : Prop :=
  ∀ φ : ℝ × E → ℝ, IsTest φ →
    (∫ t : ℝ, ∫ x : E,
      timeTest φ t x + s * transportTest b φ t x ∂Measure.map (X t) volume) = 0

theorem main :
    (∀ (n : ℕ) (b : Space n → Space n) (X : ℝ → Space n → Space n),
      (∃ K : NNReal, LipschitzWith K b) → IsFlow b X → weakSign 1 b X) ∧
    (∃ (b : ℝ → ℝ) (X : ℝ → ℝ → ℝ),
      LipschitzWith 1 b ∧ IsFlow b X ∧ ¬ weakSign (-1) b X) := by
  sorry

end OMA.S_mo_432233
