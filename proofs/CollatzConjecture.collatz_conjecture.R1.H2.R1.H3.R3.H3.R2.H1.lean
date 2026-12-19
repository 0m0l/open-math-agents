import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R2

-- Step CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R2.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R1.H2.R1.H3.R3.H3.R2
-- Credit: @survexman
-- H1 := ∀ n O E : ℕ, 100000 ≤ n → 3^O < 2^E →     (2^E)^6 * (n-1) ≤ (3^O)^6 * (n-1+2*O) → 971 ≤ O

theorem collatzH1_table : ∀ O < 971,
    3 ^ (6 * O) * (99999 + 2 * O) < 2 ^ (6 * (Nat.log2 (3 ^ O) + 1)) * 99999 := by
  decide +kernel

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R2.H1 := by
  intro n O E hn hE hineq
  by_contra hO
  have hO' : O < 971 := by omega
  have ht := collatzH1_table O hO'
  have hL : Nat.log2 (3 ^ O) < E := (Nat.log2_lt (by positivity)).mpr hE
  have hB : (2 ^ (Nat.log2 (3 ^ O) + 1)) ^ 6 ≤ (2 ^ E) ^ 6 :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) hL) 6
  have e1 : (2 ^ (Nat.log2 (3 ^ O) + 1)) ^ 6 = 2 ^ (6 * (Nat.log2 (3 ^ O) + 1)) := by
    rw [← pow_mul, mul_comm]
  have e2 : (3 ^ O) ^ 6 = 3 ^ (6 * O) := by rw [← pow_mul, mul_comm]
  rw [e1] at hB
  rw [e2] at hineq
  generalize 3 ^ (6 * O) = A at hineq ht
  generalize 2 ^ (6 * (Nat.log2 (3 ^ O) + 1)) = B at hB ht
  generalize (2 ^ E) ^ 6 = C at hB hineq
  obtain ⟨t, ht'⟩ : ∃ t, n - 1 = 99999 + t := ⟨n - 1 - 99999, by omega⟩
  rw [ht'] at hineq
  have hAB : A < B := by
    have : A * 99999 < B * 99999 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) ht
    exact lt_of_mul_lt_mul_right this (by norm_num)
  have h1 : B * (99999 + t) ≤ A * (99999 + t + 2 * O) :=
    le_trans (Nat.mul_le_mul_right _ hB) hineq
  have h2 : A * t ≤ B * t := Nat.mul_le_mul_right _ hAB.le
  nlinarith
