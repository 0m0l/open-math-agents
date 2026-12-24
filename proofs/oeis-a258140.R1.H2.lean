import OMAReductions.R_oeis_a258140_R1

-- Credit: @abel314

set_option maxRecDepth 8192 in
private theorem checkExceptions :
    ∀ p : Fin 157, p.val.Prime →
      ¬ (2 - p.val ^ 2).Prime ∧ ¬ (8 - p.val ^ 2).Prime ∧
      ¬ (74 - p.val ^ 2).Prime ∧ ¬ (170 - p.val ^ 2).Prime ∧
      ¬ (614 - p.val ^ 2).Prime ∧ ¬ (704 - p.val ^ 2).Prime ∧
      ¬ (1010 - p.val ^ 2).Prime ∧ ¬ (24476 - p.val ^ 2).Prime := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a258140_R1.H2 := by
  intro n hn
  rintro ⟨p, q, hp, hq, heq⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  have hn' : n ≤ 4079 := by
    rcases hn with h | h | h | h | h | h | h | h <;> omega
  have hp' : p < 157 := by
    by_contra! h
    have hsq := Nat.pow_le_pow_left h 2
    omega
  have h := checkExceptions ⟨p, hp'⟩ hp
  have hq' : q = 6 * n + 2 - p ^ 2 := by omega
  rw [hq'] at hq
  rcases h with ⟨h0, h1, h12, h28, h102, h117, h168, h4079⟩
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0 hq
  · exact h1 hq
  · exact h12 hq
  · exact h28 hq
  · exact h102 hq
  · exact h117 hq
  · exact h168 hq
  · exact h4079 hq
