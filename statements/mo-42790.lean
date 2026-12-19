import Mathlib

/-!
# Open sets that contain no whole fiber

Source: https://mathoverflow.net/questions/42790

The third question asks whether an open subset with open image must contain a
whole fiber of a continuous surjection of Euclidean spaces with cellular fibers
of positive diameter. In fact, every continuous surjection with fibers of
positive diameter admits a nonempty counterexample, without any assumption of
cellularity. Extended metric diameter includes unbounded fibers.
-/

open Set

namespace OMA.S_mo_42790

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem main : ∀ (n : ℕ) (f : Space n → Space n),
    Continuous f → Function.Surjective f → (∀ y, 0 < Metric.ediam (f ⁻¹' {y})) →
    ∃ U : Set (Space n), IsOpen U ∧ U.Nonempty ∧ IsOpen (f '' U) ∧
      ∀ y, ¬ (f ⁻¹' {y} ⊆ U) := by
  sorry

end OMA.S_mo_42790
