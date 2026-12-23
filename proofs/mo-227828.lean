import OMAStatements.S_mo_227828
import Mathlib

/-!
The complement of the countable set s separates the two measures: it is measurable, μ-null by
hypothesis, and its complement s is ν-null because ν has no atoms and s is countable.
-/

theorem OMA.solution : type_of% @OMA.S_mo_227828.main := by
  intro μ ν _ s hs hμ
  refine ⟨sᶜ, hs.measurableSet.compl, hμ, ?_⟩
  rw [compl_compl]
  exact hs.measure_zero ν
