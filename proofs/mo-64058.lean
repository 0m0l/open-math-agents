import OMAStatements.S_mo_64058
import Mathlib

/-!
For each block, `Finset.exists_subsuperset_card_eq` gives a set between the seed and the block
with exactly the required size. Since the seeds are contained in the chosen sets, the union of
the seeds is contained in the union of the chosen sets, and the span is monotone.
-/

theorem OMA.solution : type_of% @OMA.S_mo_64058.main := by
  intro K V I _ _ _ _ B S k h
  choose T hT using fun i => Finset.exists_subsuperset_card_eq (h i).1 (h i).2.1 (h i).2.2
  refine ⟨T, hT, Submodule.span_mono (Set.iUnion_mono fun i => ?_)⟩
  exact Finset.coe_subset.mpr (hT i).1
