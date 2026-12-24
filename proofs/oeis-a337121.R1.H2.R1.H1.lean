import OMAReductions.R_oeis_a337121_R1_H2_R1
import Mathlib

-- Step: hypothesis H1 of the reduction, the single case n = 101. The kernel evaluates
-- pr 101 = 547. The pair (281, 271) is counted by a 101: both are odd primes, 271 < 281,
-- 281 - 271 = 10 = 2 * 5 so M 10 = 5, 271 < 281 + 5 and 281 + 271 = 552 = 547 + 5.

theorem OMA.solution : OMA.R_oeis_a337121_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a337121_R1_H2_R1.H1
  intro n _ hn
  subst hn
  have hp : OMA.S_oeis_a337121.pr 101 = 547 := by decide +kernel
  have hpf : Nat.primeFactors 10 = {2, 5} := by
    rw [show (10 : ℕ) = 2 * 5 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors (by norm_num)]
    all_goals first
      | decide
      | rfl
      | simp
  have hM : OMA.S_oeis_a337121.M (281 - 271) = 5 := by
    have h10 : (281 - 271 : ℕ) = 10 := by norm_num
    rw [h10]
    unfold OMA.S_oeis_a337121.M
    rw [hpf]
    all_goals first
      | decide
      | rfl
      | simp
  unfold OMA.S_oeis_a337121.a
  rw [hp]
  apply Finset.card_pos.mpr
  refine ⟨(281, 271), ?_⟩
  rw [Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · first
      | (rw [Finset.mem_product]
         exact ⟨Finset.mem_range.mpr (by norm_num), Finset.mem_range.mpr (by norm_num)⟩)
      | simp
  · show Nat.Prime 281 ∧ Nat.Prime 271 ∧ 281 ≠ 2 ∧ 271 ≠ 2 ∧ 271 < 281 ∧
      271 < 281 + OMA.S_oeis_a337121.M (281 - 271) ∧
      281 + 271 = 547 + OMA.S_oeis_a337121.M (281 - 271)
    rw [hM]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num⟩
