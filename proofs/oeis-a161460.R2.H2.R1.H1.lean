import OMAReductions.R_oeis_a161460_R2_H2_R1

-- Step oeis-a161460.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a161460.R2.H2.R1
-- Credit: @survexman
-- Witnesses: 47 and 79 are primes with 48 = 2^4 * 3 and 80 = 2^4 * 5, both with 10 divisors.

theorem OMA.solution : OMA.R_oeis_a161460_R2_H2_R1.H1 := by
  intro k _ _ _ _
  by_cases h : k = 47
  · exact ⟨79, by norm_num, by omega, by norm_num, by decide⟩
  · exact ⟨47, by norm_num, h ∘ Eq.symm, by norm_num, by decide⟩
