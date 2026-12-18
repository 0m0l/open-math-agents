import OMAStatements.S_mo_397958

-- Original Lean proof by @ivillar, PR #27316.
-- An endpoint progression containing 2/3 has an even number of steps, so it contains zero.
open OMA.S_mo_397958 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397958.main) := by
  classical
  intro h
  let A : Finset ℝ := {-1, -2/3, -1/3, 1/3, 2/3, 1}
  have ha : ArithmeticSet A := by
    refine ⟨by norm_num [A], by simp [A], by simp [A], ?_, ?_⟩
    · intro a
      norm_num [A, neg_eq_iff_eq_neg, or_assoc, or_left_comm, or_comm]
    · norm_num [A, or_imp, forall_and, or_and_right, exists_or, exists_eq_left]
  obtain ⟨n, hn, hm, hs⟩ := h A ha (2/3) (by simp [A])
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hm
  have h0 : (n : ℝ) ≠ 0 := by positivity
  have : 6 * i = 5 * n := by field_simp at hi; exact_mod_cast (by linarith : (6 * i : ℝ) = 5 * n)
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
  exact (by norm_num [A] : (0 : ℝ) ∉ A) (hs (Finset.mem_image.mpr
    ⟨k, Finset.mem_range.2 (by omega), by field_simp; push_cast; ring⟩))
