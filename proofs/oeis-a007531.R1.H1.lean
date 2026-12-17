import OMAReductions.R_oeis_a007531_R1

-- Step oeis-a007531.R1.H1: hypothesis H1 of reduction oeis-a007531.R1
-- Credit: @0bwd0
-- H1 := ∀ n k : ℕ, k ≤ 6 → n^3 - n = k! → n ∈ ({2,3,5,9} : Finset ℕ)

private theorem finite_check :
    ∀ n : ℕ, n ≤ 720 → ∀ k : ℕ, k ≤ 6 →
      n ^ 3 - n = Nat.factorial k → n ∈ ({2, 3, 5, 9} : Finset ℕ) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a007531_R1.H1 := by
  intro n k hk heq
  have hkfac : k.factorial ≤ 720 := by interval_cases k <;> norm_num
  have hnle : n ≤ 720 := by
    by_cases hsmall : n ≤ 1
    · omega
    have hn2 : 2 ≤ n := by omega
    have hsq2 : 2 ≤ n ^ 2 := by nlinarith [sq_nonneg (n - 2)]
    have hpos : 0 < n ^ 2 - 1 := by omega
    have hle : n ≤ n ^ 3 - n := by
      calc
        n = n * 1 := by omega
        _ ≤ n * (n ^ 2 - 1) := Nat.mul_le_mul_left n hpos
        _ = n ^ 3 - n := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_one]
          congr 1
          ring
    rw [heq] at hle
    exact le_trans hle hkfac
  exact finite_check n hnle k hk heq
