import FormalConjectures.ErdosProblems.«939»

-- These six 8-powerful integers have greatest common divisor 1 and sum to 5^13.
theorem OMA.solution : type_of% @Erdos939.erdos_939.variants.eight := by
  refine ⟨{4096, 8192, 177147, 4782969, 400000000, 815730721}, ?_⟩
  unfold Erdos939.Erdos939Sums
  change _ ∧ _ ∧ _ ∧ _
  decide +kernel
