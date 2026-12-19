import OMAReductions.R_OeisA259667_conjecture_1_R1_H2_R1_H2_R1

-- Step OeisA259667.conjecture_1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA259667.conjecture_1.R1.H2.R1.H2.R1
-- Credit: @Pampasgras
-- H1 := for k = 1 mod 6 with a (2 ^ k - 1) = 1, the residue k % 1458 lies in the 32 surviving classes.
-- Proof: this is the theorem verified_sieve of the reduction module itself
-- (powers of two have period 1458 modulo 2187; a ternary digit 2 among the first seven digits
-- of 2 ^ k - 1 rules out the other 211 classes).

theorem OMA.solution : OMA.R_OeisA259667_conjecture_1_R1_H2_R1_H2_R1.H1 := by
  intro k hk ha
  exact OMA.R_OeisA259667_conjecture_1_R1_H2_R1_H2_R1.verified_sieve k hk ha
