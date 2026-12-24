import OMAStatements.S_mo_441396
import Mathlib

/-- Countable sets of reals are null and meagre (countable union of nowhere dense singletons), so both hypotheses specialize to AX. -/
theorem OMA.solution : type_of% @OMA.S_mo_441396.main := by
  have key : ∀ S : Set ℝ, S.Countable → MeasureTheory.volume S = 0 ∧ IsMeagre S := by
    intro S hS
    refine ⟨hS.measure_zero _, ?_⟩
    have h : IsMeagre (⋃ x ∈ S, ({x} : Set ℝ)) :=
      isMeagre_biUnion hS (fun x _ =>
        (isClosed_singleton.isNowhereDense_iff.mpr (interior_singleton x)).isMeagre)
    rwa [Set.biUnion_of_singleton] at h
  refine ⟨key, ?_, ?_⟩
  · intro h f hf
    exact h f (fun x => (key _ (hf x)).1)
  · intro h f hf
    exact h f (fun x => (key _ (hf x)).2)
