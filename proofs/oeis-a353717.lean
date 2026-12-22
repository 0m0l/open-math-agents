import OMAStatements.S_oeis_a353717

theorem OMA.solution : type_of% @OMA.S_oeis_a353717.main := by
  intro a _ hbij
  constructor
  · intro n
    unfold OMA.S_oeis_a353717.index
    split_ifs with h
    · exact congrArg ((↑) : ℕ → ℤ) (hbij.1 (Nat.find_spec h))
    · exact absurd ⟨n, rfl⟩ h
  · intro n
    obtain ⟨k, hk⟩ := hbij.2 n
    unfold OMA.S_oeis_a353717.index
    split_ifs with h
    · rw [Int.toNat_natCast]
      exact Nat.find_spec h
    · exact absurd ⟨k, hk⟩ h
