import OMAStatements.S_oeis_a104230

open Finset

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a104230.main) := by
  intro h
  obtain ⟨s, -, hp, hs⟩ := h 2 le_rfl
  have : s ⊆ {2, 3} := fun p hq => by
    have : p ≤ 4 := by simpa [hs] using single_le_sum (f := fun q : ℕ => q) (fun _ _ => Nat.zero_le _) hq
    have := hp p hq
    interval_cases p <;> norm_num at *
  have k : ∀ t ∈ ({2, 3} : Finset ℕ).powerset, ∑ p ∈ t, p ≠ 2 ^ 2 := by decide
  exact k s (mem_powerset.2 this) hs
