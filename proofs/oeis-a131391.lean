import OMAStatements.S_oeis_a131391

open OMA.S_oeis_a131391

-- For m ≥ 1, m is a value of Nat.nth p (n - 1) iff p m (Nat.nth_mem_of_ne_zero, Nat.nth_count), no infinitude needed.
theorem OMA.solution : type_of% @OMA.S_oeis_a131391.main := fun h m hm => by
  classical
  have e (p) : (∃ n, 1 ≤ n ∧ Nat.nth p (n - 1) = m) ↔ p m :=
    ⟨fun ⟨n, _, e⟩ => e ▸ Nat.nth_mem_of_ne_zero (by omega), (⟨Nat.count p m + 1, by omega, Nat.nth_count ·⟩)⟩
  have := ((h 0).unique ⟨by omega, ·⟩ ⟨le_rfl, rfl⟩ : _ → m+1 = 1)
  simp only [A131391, A131392, e]
  omega
