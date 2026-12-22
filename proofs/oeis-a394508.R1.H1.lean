import OMAReductions.R_oeis_a394508_R1

-- Step oeis-a394508.R1.H1: hypothesis H1 of reduction oeis-a394508.R1
-- Credit: @circular-reference-101
-- H1 := ∀ n : ℕ, 1 < n → 2 ≤ a n

open OMA.S_oeis_a394508 in
theorem OMA.solution : OMA.R_oeis_a394508_R1.H1 := by
  intro n hn
  have hT : 2 ≤ T 1 n := by
    obtain ⟨c, rfl⟩ : ∃ c, n = c + 1 := ⟨n - 1, by omega⟩
    rw [T, Function.iterate_succ_apply']
    exact (Nat.prime_nth_prime _).two_le
  have hmem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  calc 2 ≤ T 1 (n + 1 - 1) := by simpa using hT
    _ ≤ a n := Finset.single_le_sum (f := fun k => T k (n + 1 - k))
        (fun _ _ => Nat.zero_le _) hmem
