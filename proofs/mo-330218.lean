import OMAStatements.S_mo_330218

/-!
Source: https://mathoverflow.net/questions/330218
Credit: @Kay0k1

Conditional Eilenberg-Moore collapse criterion: for a page supported in columns zero and one, all cohomological differentials of length at least two vanish, for arbitrary internal grading. Does not construct or prove convergence of a virtual Morava spectral sequence.
-/

theorem OMA.solution : type_of% @OMA.S_mo_330218.main := by
  intro E _ h r hr p q d
  ext x
  by_cases hp : p < 0
  · rw [h p q (Or.inl hp) x, map_zero, map_zero]
  · exact h _ _ (Or.inr (by omega)) _
