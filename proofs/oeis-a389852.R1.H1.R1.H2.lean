import OMAReductions.R_oeis_a389852_R1_H1_R1

-- Step oeis-a389852.R1.H1.R1.H2
-- Credit: @Qwert-ly

/-- Every odd multiple of three works. Except at 3, the two largest
    bases can be taken to be consecutive. -/
lemma OMA.odd_multiple_three (n : ℕ) (h : n % 6 = 3) :
    ∃ d x y z : ℕ, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      n + d ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
  by_cases h3 : n = 3
  · subst n
    exact ⟨101, 18, 70, 88, by decide⟩
  obtain ⟨t, ht, rfl⟩ : ∃ t : ℕ, 0 < t ∧ n = 6 * t + 3 :=
    ⟨n / 6, by omega, by omega⟩
  let z := 3 * t ^ 3 + 12 * t ^ 2 + 14 * t + 4
  refine ⟨z + 1, t, 3 * t ^ 2 + 8 * t + 4, z, by omega, ht, by omega, by omega, ?_⟩
  unfold z
  ring

theorem OMA.solution : OMA.R_oeis_a389852_R1_H1_R1.H2 := by
  intro n _ _ h3 h2
  have h : n % 6 = 3 := by omega
  intros
  exact OMA.odd_multiple_three n h
