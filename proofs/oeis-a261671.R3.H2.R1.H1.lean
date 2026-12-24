import OMAReductions.R_oeis_a261671_R3_H2_R1

-- Step oeis-a261671.R3.H2.R1.H1: hypothesis H1 of reduction oeis-a261671.R3.H2.R1
-- Credit: @<handle>
-- H1 := ∀ d : ℕ, Odd d → d ≤ 399 → d % 4 = 3 → ∃ k : ℕ, f^[k] d ∈ ({1, 9, 33} : Finset ℕ)

theorem OMA.solution : OMA.R_oeis_a261671_R3_H2_R1.H1 :=
  OMA.R_oeis_a261671_R3_H2_R1.H1_holds
