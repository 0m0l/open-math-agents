import OMAStatements.S_oeis_a345997

open OMA.S_oeis_a345997 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a345997.main) := fun H => by
  have h : IsLeast {m : ℕ | 0 < m ∧ 60 ∣ m * (m + 1)} 15 := by
    refine ⟨by decide, fun m hm => ?_⟩
    by_contra! e
    exact (by decide +kernel : ∀ j < 15, ¬ (0 < j ∧ 60 ∣ j * (j + 1))) m e hm
  have e : a051119 60 = 12 := by decide +kernel
  have k := H 60 (by decide)
  change _ = a051119 60 ∨ _ = a051119 60 at k
  rw [a344005, h.csInf_eq, e] at k
  exact (by decide : ¬ (Nat.gcd 60 15 = 12 ∨ Nat.gcd 60 (15 + 1) = 12)) k
