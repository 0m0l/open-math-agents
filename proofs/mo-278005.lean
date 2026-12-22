import OMAStatements.S_mo_278005
open OMA.S_mo_278005
theorem OMA.solution : type_of% @OMA.S_mo_278005.main := by
  intro d hd h hh
  have s (j : ℚ) (hj : 0 ≤ j) (hjd : j ≤ d) : 1 - h * j ≠ 0 ∧ 1 + h * j ≠ 0 ∧ 1 - h ^ 2 * j ^ 2 ≠ 0 := by
    have := abs_lt.1 (show |h * j| < 1 by rw [abs_mul, abs_of_nonneg hj]; nlinarith [abs_nonneg h])
    exact ⟨by linarith, by linarith, by nlinarith⟩
  rcases (show d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 by simpa using hd) with rfl | rfl | rfl | rfl <;>
  (try (have := s 1 (by norm_num); norm_num at this; obtain ⟨_, _, _⟩ := this)) <;>
  (try (have := s 2 (by norm_num); norm_num at this; obtain ⟨_, _, _⟩ := this)) <;>
  (try (have := s 3 (by norm_num); norm_num at this; obtain ⟨_, _, _⟩ := this)) <;>
  (try (have := s 4 (by norm_num); norm_num at this; obtain ⟨_, _, _⟩ := this)) <;>
  simp only [hookSum, rhs, Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
      Finset.prod_range_zero, Finset.Icc_self, Finset.prod_singleton] <;>
  norm_num [Nat.factorial, Finset.Icc, LocallyFiniteOrder.finsetIcc, List.range'] <;>
  field_simp <;>
  ring
