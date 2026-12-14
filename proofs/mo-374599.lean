import OMAStatements.S_mo_374599
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_374599.main := by
  intro R _ _ A B D f g hf hg P hp
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
  exact (associatedPrimes.subset_union_of_exact (hf i) (hg i) hi).imp (Set.mem_iUnion_of_mem i) (Set.mem_iUnion_of_mem i)
