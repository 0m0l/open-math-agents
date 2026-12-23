import Mathlib

/-!
# The Jordan decomposition theorem

Source: https://mathoverflow.net/questions/140760
Credit: @vince-gonzalez

The post asks whether Prokhorov's characterization of relatively compact sets in the narrow
topology carries over from probability measures to finite signed measures on `ℝⁿ`.

Formalized here is the decomposition that any such extension rests on: every signed measure is the
signed measure of its Jordan decomposition, and the positive and negative parts of that
decomposition are mutually singular. Tightness and narrow convergence of a signed measure are
stated through those two parts, and mutual singularity is what makes them canonical rather than one
choice among many.

NOT captured: narrow convergence, tightness, the compactness characterization itself, the
restriction to `ℝⁿ`, and whether Prokhorov's theorem does extend to signed measures.
-/

namespace OMA.S_mo_140760

theorem main : ∀ (α : Type) [MeasurableSpace α] (s : MeasureTheory.SignedMeasure α),
    s.toJordanDecomposition.toSignedMeasure = s ∧
    MeasureTheory.Measure.MutuallySingular s.toJordanDecomposition.posPart
      s.toJordanDecomposition.negPart := by
  sorry

end OMA.S_mo_140760
