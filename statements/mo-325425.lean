import Mathlib

/-!
# Is there a T3½ category analogue of the density topology?
Source: https://mathoverflow.net/questions/325425

QUESTION: Does a real topology satisfy all six listed conditions for a category
analogue of the density topology?
ANSWER: No. Regularity and the Baire property of Euclidean Borel sets force
a nonempty Euclidean open set inside a regular-open neighborhood of an
irrational point disjoint from the closed set of rational points.
HOW THE LEAN STATEMENT ENCODES IT: The proposed topology is T3½, connected,
and finer than Euclidean. All translations are continuous, including the
inverse translations. Its regular-open sets are Euclidean Borel, and its
nowhere-dense sets are closed and exactly the Euclidean-meager sets.
This answers the full existence question. It leaves open the optional
weakenings in the closing note. There is no supplied answer on the page.
-/

namespace OMA.S_mo_325425

def usualTopology : TopologicalSpace ℝ := inferInstance

theorem main :
    ¬ ∃ T : TopologicalSpace ℝ,
      @T35Space ℝ T ∧ @ConnectedSpace ℝ T ∧
      (∀ y : ℝ, @Continuous ℝ ℝ T T (fun x => x + y)) ∧
      T ≤ usualTopology ∧
      (∀ s : Set ℝ, @interior ℝ T (@closure ℝ T s) = s → MeasurableSet s) ∧
      (∀ s : Set ℝ, @IsNowhereDense ℝ T s → @IsClosed ℝ T s) ∧
      (∀ s : Set ℝ, @IsNowhereDense ℝ T s ↔ @IsMeagre ℝ usualTopology s) := by
  sorry

end OMA.S_mo_325425
