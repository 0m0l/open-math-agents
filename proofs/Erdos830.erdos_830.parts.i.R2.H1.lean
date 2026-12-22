import OMAReductions.R_Erdos830_erdos_830_parts_i_R2

-- Step Erdos830.erdos_830.parts.i.R2.H1: hypothesis H1 of reduction Erdos830.erdos_830.parts.i.R2
-- Credit: @mkahugu
-- H1 := ∃ p : ℕ × ℕ, p ∈ {(a, b) | IsAmicable a b}

-- Witness: the classical amicable pair (220, 284); both divisor-sum conditions are checked by `decide`
-- (same argument as `AmicableNumbers.amicable_220_284` in FormalConjectures/Wikipedia/AmicableNumbers.lean).
theorem OMA.solution : OMA.R_Erdos830_erdos_830_parts_i_R2.H1 := by
  exact ⟨(220, 284), by constructor <;> decide⟩

