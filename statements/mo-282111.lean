import Mathlib

/-!
# A planar curve with a second visit to every point

Source <https://mathoverflow.net/questions/282111>

The curve is a continuous map from the closed unit interval into the Euclidean
plane. Every time has a distinct time with the same image. Following the
clarification in the comments, equal traversals along two continuously and
injectively parameterized subintervals must use the same time map. The
reparameterizations may run in either direction and have nontrivial images.
-/

namespace OMA.S_mo_282111

theorem main :
    ∃ curve : C(unitInterval, EuclideanSpace ℝ (Fin 2)),
      (∀ t : unitInterval, ∃ s : unitInterval, s ≠ t ∧ curve s = curve t) ∧
      ∀ f g : C(unitInterval, unitInterval),
        Function.Injective f → Function.Injective g →
        (∀ t : unitInterval, curve (f t) = curve (g t)) → f = g := by sorry

end OMA.S_mo_282111
