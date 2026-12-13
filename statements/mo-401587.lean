import Mathlib

/-!
For https://mathoverflow.net/questions/401587, does a continuous barycenter on the
first Wasserstein space extend to the Arens-Eells space? It does, and the extension
agrees with the given barycenter on every measure. In the canonical isometric
realization, the Wasserstein space is the closure of the finite convex combinations
of point evaluations. The ambient Banach space is characterized by the dense span of
the evaluations and the norm-preserving linear extension of real Lipschitz functions
vanishing at the base point. For a Lipschitz barycenter the extension also has a
uniform Lipschitz estimate whenever one argument is a probability measure. This
addresses the continuous converse and an anchored estimate in the Lipschitz case;
whether a Lipschitz barycenter always has a globally Lipschitz extension is not settled
here. The continuous extension comes from a Dugundji-type retraction of the Banach space
onto the closed convex set of probability measures. There was no posted answer on
MathOverflow at the time of formalization.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_401587

open Set
open scoped NNReal

def FreeRealization {X E : Type} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (o : X) (δ : X → E) : Prop :=
  δ o = 0 ∧ Isometry δ ∧ Dense (Submodule.span ℝ (range δ) : Set E) ∧
    ∀ f : X → ℝ, f o = 0 → LipschitzWith 1 f →
      ∃ l : E →L[ℝ] ℝ, ‖l‖ ≤ 1 ∧ ∀ x, l (δ x) = f x

def Probabilities {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (δ : X → E) : Set E :=
  closure (convexHull ℝ (range δ))

def dirac {X E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (δ : X → E) (x : X) :
    Probabilities δ := ⟨δ x, subset_closure (subset_convexHull ℝ _ (mem_range_self x))⟩

theorem main : ∀ (X E : Type) [MetricSpace X] [CompleteSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (o : X) (δ : X → E), FreeRealization o δ →
    ∀ b : Probabilities δ → X, Continuous b → (∀ x, b (dirac δ x) = x) →
    ∃ B : E → X, Continuous B ∧ (∀ μ : Probabilities δ, B μ = b μ) ∧
      (∀ x, B (δ x) = x) ∧ ∀ L : ℝ≥0, LipschitzWith L b →
        ∀ (v : E) (μ : Probabilities δ), dist (B v) (b μ) ≤ 3*L*dist v μ := by sorry

end OMA.S_mo_401587
