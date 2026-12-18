import FormalConjectures.OptimizationConstants.«6a»

/-! Shortens the existing argument using the family consisting of the empty set
and a singleton. First proof credited to aspher1. -/

theorem OMA.solution : type_of% @Constant6a.c6a_upper_bound := by
  refine csSup_le ⟨0, by simp⟩ ?_
  intro c hc
  obtain ⟨i, h⟩ := hc {∅, {0}} (by decide) (by decide)
  by_cases e : i = 0 <;> simp [Finset.filter_insert, Finset.filter_singleton, e] at h <;> linarith
