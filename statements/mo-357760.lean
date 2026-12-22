import Mathlib

/-!
# Seminorm control and preservation of bounded sets

Source: https://mathoverflow.net/questions/357760
Credit: @marcusbuffett

The seminorm control condition in the question implies preservation
of von Neumann bounded sets. For a normed domain it is equivalent to
that boundedness property. For the product of countably many real
lines, ordinary boundedness is strictly weaker.
-/

namespace OMA.S_mo_357760

open Bornology

def HasSeminormControl {E F : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (U : Set E) (f : E → F) : Prop :=
  ∀ p : Seminorm ℝ F, Continuous p →
    ∃ (q : Seminorm ℝ E) (ω : ℝ → ℝ),
      Continuous q ∧ Monotone ω ∧ (∀ r, 0 ≤ ω r) ∧ ∀ x ∈ U, p (f x) ≤ ω (q x)

def MapsBounded {E F : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (U : Set E) (f : E → F) : Prop :=
  ∀ s : Set E, s ⊆ U → IsVonNBounded ℝ s → IsVonNBounded ℝ (f '' s)

theorem main :
    (∀ (E F : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
      [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
      [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F] (U : Set E) (f : E → F),
      HasSeminormControl U f → MapsBounded U f) ∧
    (∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (U : Set E) (f : E → F),
      MapsBounded U f → HasSeminormControl U f) ∧
    ∃ f : (ℕ → ℝ) → ℝ, MapsBounded Set.univ f ∧ ¬ HasSeminormControl Set.univ f := by
  sorry

end OMA.S_mo_357760
