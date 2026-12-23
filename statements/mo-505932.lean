import Mathlib

/-!
# Measurability is preserved by addition for Banach-valued functions

Source: https://mathoverflow.net/questions/505932
Credit: @vince-gonzalez

The post asks what is known about vector-valued non-measurable functions, given that a Banach-valued
function on a probability space is usually required to be strongly measurable.

Formalized here is the closure property that makes the measurable class useful: the sum of two
functions that are almost everywhere strongly measurable with values in a Banach space is again
almost everywhere strongly measurable. Any construction of a non-measurable example has to escape
this class, not merely combine members of it.

NOT captured: the probability space, Pettis measurability, non-separable targets, and the
non-measurable examples the post is asking about.
-/

namespace OMA.S_mo_505932

theorem main : ∀ (α X : Type) [MeasurableSpace α] [NormedAddCommGroup X]
    (mu : MeasureTheory.Measure α) (f g : α → X),
    MeasureTheory.AEStronglyMeasurable f mu → MeasureTheory.AEStronglyMeasurable g mu →
      MeasureTheory.AEStronglyMeasurable (f + g) mu := by
  sorry

end OMA.S_mo_505932
