import Mathlib

/- Source: https://mathoverflow.net/questions/158371
   For the complexification SL(2,C) of SU(2), the quotient by the
   upper-triangular Borel subgroup is the projective line. In its
   one-point compactification coordinates the action is the usual
   projective action through GL(2,C). That quotient has no nonzero finite
   invariant Borel measure under the full complex group, so in general
   there is no such Haar-type measure for which to compute a density. -/

namespace OMA.S_mo_158371

open MeasureTheory

noncomputable local instance : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)

theorem main :
    ¬ ∃ μ : Measure (OnePoint ℂ), 0 < μ Set.univ ∧ μ Set.univ < ⊤ ∧
      ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
        MeasurePreserving (fun z : OnePoint ℂ => g.toGL • z) μ μ := by
  sorry

end OMA.S_mo_158371
