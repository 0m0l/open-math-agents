import OMAReductions.R_PartitionParity_zheng_odd_R2_H1_R1_H2_R1
import Mathlib

/-! The finite parity test at the seed discriminant `D = 23` already fails at
`n = 1`: the only divisor `m = 1` of `1` is coprime to `6` and contributes
`J(1 | 23) * p(1) = 1 * 1 = 1`, an odd coefficient, while the test range
`B = 12 * classNumber + 2` is at least `2` for any natural class number.
So the hypothesis of the finite test is contradictory and the implication
holds vacuously. Reduction credit: @josephabickel. -/

theorem OMA.solution : OMA.R_PartitionParity_zheng_odd_R2_H1_R1_H2_R1.H1 := by
  intro _ B C h
  have hB : 1 ≤ B := by
    show 1 ≤ 12 * NumberField.classNumber
      (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C (23 : ℚ))) + 2
    omega
  have hC1 : C 1 = 1 := by
    show (∑ m ∈ (1 : ℕ).divisors,
        if m.Coprime 6 then
          (m : ℤ) * jacobiSym (((1 : ℕ) / m : ℕ) : ℤ) 23 *
            (Nat.partitionNumber ((23 * m ^ 2 + 1) / 24) : ℤ) else 0) = 1
    rw [Nat.divisors_one, Finset.sum_singleton,
      if_pos (show Nat.Coprime 1 6 by decide)]
    have hdiv : (1 : ℕ) / 1 = 1 := by decide
    have hpow : (23 * 1 ^ 2 + 1) / 24 = 1 := by decide
    rw [hdiv, hpow, Nat.partitionNumber_one]
    simp only [Nat.cast_one]
    rw [show jacobiSym (1 : ℤ) 23 = 1 from jacobiSym.one_left 23]
    norm_num
  have hodd : ¬ Even (C 1) := by
    rw [hC1, Int.even_iff]
    decide
  exact (hodd (h 1 (by decide) hB)).elim