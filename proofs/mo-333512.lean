import OMAStatements.S_mo_333512
import Mathlib

/-!
Closed sets are measurable and Lebesgue measure is s-finite, so a disjoint family has only countably
many members of positive measure. Every index has measure zero or positive measure, so if the null
indices were countable too, the whole index type would be countable.
-/

theorem OMA.solution : type_of% @OMA.S_mo_333512.main := by
  intro n ι s hs hd
  have h1 : Set.Countable {i | 0 < MeasureTheory.volume (s i)} :=
    MeasureTheory.Measure.countable_meas_pos_of_disjoint_iUnion (fun i => (hs i).measurableSet) hd
  refine ⟨h1, fun hU hN => hU ((h1.union hN).mono fun i _ => ?_)⟩
  rcases eq_zero_or_pos (MeasureTheory.volume (s i)) with h | h
  · exact Or.inr h
  · exact Or.inl h
