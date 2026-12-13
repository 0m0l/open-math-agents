import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R3.H2.R2.H3
-- Credit: @quenzburn

open Finset

namespace T3


lemma two_pow_odd (a : ℕ) (ha : 1 ≤ a) : (1 + 2 ^ a).factorization 2 = 0 ∧ Odd (2 ^ a + 1) := by
  have ho : Odd (2 ^ a + 1) := Even.add_one (Nat.even_pow.2 ⟨even_two, by omega⟩)
  refine ⟨Nat.factorization_eq_zero_of_not_dvd ?_, ho⟩
  rw [add_comm, ← even_iff_two_dvd, Nat.not_even_iff_odd]; exact ho

open Finset

end T3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H2_R2.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H2_R2.H3
  exact T3.two_pow_odd
