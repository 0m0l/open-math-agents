import Mathlib

/-!
# Beck–Chevalley for measures?

Source: https://mathoverflow.net/questions/126994
Credit: @futurum-dev

For measures ordered by their values on measurable sets, does pushforward along a
measurable map have an adjoint? In particular, can one use a left adjoint as a
pullback of measures and ask for Beck–Chevalley on all pullback squares?

`main` gives the negative answer: there are measurable maps for which pushforward
has neither a left nor a right adjoint, so the proposed general Beck–Chevalley
comparison using left adjoints cannot be formed.
-/

open MeasureTheory

namespace OMA.S_mo_126994

theorem main : ¬ ∀ (X Y : Type) [MeasurableSpace X] [MeasurableSpace Y]
    (f : X → Y), Measurable f →
    (∃ L : Measure Y → Measure X, GaloisConnection L (Measure.map f)) ∨
    (∃ R : Measure Y → Measure X, GaloisConnection (Measure.map f) R) := by
  sorry

end OMA.S_mo_126994
