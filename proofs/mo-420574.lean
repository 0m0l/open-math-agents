import OMAStatements.S_mo_420574
import Mathlib

/-!
This is the Radon-Nikodym theorem of Mathlib (`Measure.withDensity_rnDeriv_eq`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_420574.main :=
  fun _ _ μ ν _ _ h => MeasureTheory.Measure.withDensity_rnDeriv_eq μ ν h
