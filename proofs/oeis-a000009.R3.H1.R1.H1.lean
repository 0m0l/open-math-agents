import OMAReductions.R_oeis_a000009_R3_H1_R1

/-!
Zhi-Wei Sun's conjecture (https://oeis.org/A000009), registered by
dhairyajangir. Use the strict partition recurrence of Bondyboy2001
(building on Jwolf52) in cappuch's reduction. At index 100, primality
excludes all intermediate divisors, even without the partition condition.
Thanks to the Mathlib contributors to Nat.Prime, including Leonardo de
Moura, Jeremy Avigad and Mario Carneiro.
-/

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a000009_R3_H1_R1.H1 := by
  refine ⟨444793, ⟨100, by decide, ?_⟩, ?_, by decide, by decide⟩
  · rw [OMA.R_oeis_a000009_R3.strictPartitionCount_eq_rec 100 100 le_rfl]
    decide +kernel
  · intro s _ hs hbound hd
    have hp : Nat.Prime 444793 := by norm_num
    rcases hp.eq_one_or_self_of_dvd s hd with h | h <;> omega
