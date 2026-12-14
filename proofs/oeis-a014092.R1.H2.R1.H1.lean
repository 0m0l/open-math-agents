import OMAReductions.R_oeis_a014092_R1_H2_R1

-- Step oeis-a014092.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a014092.R1.H2.R1
-- Credit: @PetrouilFan
-- H1 := ∀ n : ℕ, 400 < n → n ≤ 550 → IsNotSumOfTwoPrimes n → Odd n
-- The reduction module itself proves `H1_holds : H1` (the finite range is checked there),
-- so the step is the direct citation of that lemma.

theorem OMA.solution : OMA.R_oeis_a014092_R1_H2_R1.H1 := OMA.R_oeis_a014092_R1_H2_R1.H1_holds
