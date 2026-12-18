import Mathlib

/-!
# The Tietze extension theorem for maps into ℝⁿ

The question asks for a classification of Polish spaces `Y` such that every continuous map from a
closed subset of a Polish space into `Y` extends, and names `ℝⁿ` as an example, by the Tietze
extension theorem. Formalized here: that example: for a metric space `X`, a closed `C ⊆ X` and a
continuous `f : C → ℝⁿ`, there is a continuous `g : X → ℝⁿ` that restricts to `f` on `C`.

Source: https://mathoverflow.net/questions/190623
-/

namespace OMA.S_mo_190623

theorem main : ∀ (n : ℕ) (X : Type) [MetricSpace X] (C : Set X), IsClosed C →
    ∀ f : C(C, EuclideanSpace ℝ (Fin n)), ∃ g : C(X, EuclideanSpace ℝ (Fin n)), g.restrict C = f := by
  sorry

end OMA.S_mo_190623
