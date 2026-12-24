import OMAReductions.R_Erdos1072_erdos_1072_parts_i_R2

-- Step Erdos1072.erdos_1072.parts.i.R2.H1: hypothesis H1 of reduction Erdos1072.erdos_1072.parts.i.R2
-- Credit: @mkahugu
-- H1 := ∃ p : ℕ, p ∈ {p | p.Prime ∧ Erdos1072.f p = p - 1}

-- Witness p = 3: 0! + 1 = 2 and 1! + 1 = 2 are not divisible by 3, while 2! + 1 = 3 is, so f 3 = 2 = 3 - 1.
theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_parts_i_R2.H1 := by
  refine ⟨3, Nat.prime_three, ?_⟩
  show Erdos1072.f 3 = 3 - 1
  unfold Erdos1072.f
  apply le_antisymm
  · exact Nat.sInf_le (show (2 : ℕ).factorial + 1 ≡ 0 [MOD 3] by decide)
  · refine le_csInf ⟨2, show (2 : ℕ).factorial + 1 ≡ 0 [MOD 3] by decide⟩ fun n hn => ?_
    rw [Set.mem_setOf_eq] at hn
    by_contra h
    interval_cases n <;> revert hn <;> decide

