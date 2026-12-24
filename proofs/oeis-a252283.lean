import OMAStatements.S_oeis_a252283

open OMA.S_oeis_a252283 in
-- Uses the incumbent witness. The first exponent whose odd digit sum is divisible by 43 is 57.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a252283.main) := by
  intro h
  obtain ⟨k, hk, d, least, eq⟩ :=
    ((h 5 Nat.prime_five).mpr (Or.inr rfl)) 43 (by decide) (by decide)
  have c : 43 ∣ s 5 57 ∧ s 5 57 ≠ 43 ∧
      (∀ j < 57, 1 ≤ j → ¬ 43 ∣ s 5 j) := by decide +kernel
  rcases lt_trichotomy k 57 with lt | rfl | gt
  · exact c.2.2 k lt hk d
  · exact c.2.1 eq
  · exact least 57 (by decide) gt c.1
