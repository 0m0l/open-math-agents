import OMAReductions.R_Erdos1003_erdos_1003_R2

open scoped Nat

theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_R2.H3 := by
  rintro ⟨n₀, hn₀⟩ hstep
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  suffices ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧ φ m = φ (m + 1) by
    obtain ⟨m, hm, hφ⟩ := this (N + 1)
    exact ⟨m, hφ, by omega⟩
  intro k
  induction k with
  | zero => exact ⟨n₀, Nat.zero_le _, hn₀⟩
  | succ k ih =>
    obtain ⟨m, hm, hφ⟩ := ih
    obtain ⟨m', hlt, hφ'⟩ := hstep m hφ
    exact ⟨m', by omega, hφ'⟩
