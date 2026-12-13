import OMAReductions.R_SternPrime_isSternPrime_iff_R1_H1_R1_H2_R1
import Mathlib

-- Step SternPrime.isSternPrime_iff.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction SternPrime.isSternPrime_iff.R1.H1.R1.H2.R1

/-!
# SternPrime.isSternPrime_iff.R1.H1.R1.H2.R1.H1

Bridge: a prime `q` with `q - 2 b ^ 2` prime is `(q - 2 b ^ 2) + 2 b ^ 2`, so it is not a Stern prime;
hence no Stern prime lies above the bound.
-/

theorem OMA.solution : OMA.R_SternPrime_isSternPrime_iff_R1_H1_R1_H2_R1.H1 := by
  intro h q hq hS
  obtain ⟨hp, hns⟩ := hS
  exfalso
  obtain ⟨b, hb, hlt, hpr⟩ := h q hq hp
  exact hns ⟨q - 2 * b ^ 2, b, hpr, hb, by omega⟩
