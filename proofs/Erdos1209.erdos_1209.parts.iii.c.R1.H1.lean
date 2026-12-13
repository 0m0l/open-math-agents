import OMAReductions.R_Erdos1209_erdos_1209_parts_iii_c_R1
theorem OMA.solution : OMA.R_Erdos1209_erdos_1209_parts_iii_c_R1.H1 := by
  rintro ⟨n, h2, h3, h5, h⟩
  have m (j : ℕ) : 2 ^ 2 ^ (j + 2) % 30 = 16 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ, pow_mul, sq, Nat.mul_mod, ih]
  refine ⟨n, Set.infinite_of_forall_exists_gt fun K => ?_⟩
  obtain ⟨k, hk, g⟩ := h (K + 1)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  refine ⟨j + 2, show Nat.Prime _ from ?_, by omega⟩
  have := m j
  by_contra hn
  generalize 2 ^ 2 ^ (j + 2) = x at *
  have p := Nat.minFac_prime (show n + x ≠ 1 by omega)
  have := Nat.minFac_dvd (n + x)
  have := p.two_le
  refine g _ p ?_ (Nat.minFac_sq_le_self (by omega) hn) ‹_›
  by_contra!
  interval_cases (n + x).minFac <;> omega
