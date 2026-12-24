import OMAStatements.S_mo_370785

open OMA.S_mo_370785

theorem OMA.solution : type_of% @OMA.S_mo_370785.main := by
  intro X _ f a hf ha
  have hstep : ∀ n, f (a (bestIndex f a (n+1))) ≤ f (a (bestIndex f a n)) ∧
      f (a (bestIndex f a (n+1))) ≤ f (a (n+1)) := by
    intro n
    simp only [bestIndex]
    split_ifs with h
    · exact ⟨h.le, le_rfl⟩
    · exact ⟨le_rfl, not_lt.mp h⟩
  have h2 : ∀ n k, k ≤ n → f (a (bestIndex f a n)) ≤ f (a k) := by
    intro n
    induction n with
    | zero =>
      intro k hk
      obtain rfl : k = 0 := by omega
      simp [bestIndex]
    | succ n ih =>
      intro k hk
      rcases Nat.lt_or_ge k (n+1) with h | h
      · exact (hstep n).1.trans (ih k (by omega))
      · obtain rfl : k = n+1 := by omega
        exact (hstep n).2
  refine ⟨?_, h2, ?_⟩
  · intro n
    induction n with
    | zero => simp [bestIndex]
    | succ n ih =>
      simp only [bestIndex]
      split_ifs <;> omega
  · rintro t ⟨x, hx⟩
    have hU : IsOpen {y | f y < t} := isOpen_lt hf continuous_const
    obtain ⟨k, hk⟩ := ha.exists_mem_open hU ⟨x, hx⟩
    exact ⟨k, fun n hn => (h2 n k hn).trans_lt hk⟩
