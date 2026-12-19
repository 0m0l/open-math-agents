import OMAReductions.R_oeis_a129758_R1

/-! A quadratic lower bound for the shifted sum of primes. -/

-- Step oeis-a129758.R1.H3: hypothesis H3 of reduction oeis-a129758.R1
-- Credit: @DTitovAI

open OMA.S_oeis_a129758
open scoped BigOperators

theorem OMA.solution : OMA.R_oeis_a129758_R1.H3 := by
  apply Filter.Eventually.of_forall
  intro N
  induction N with
  | zero => simp
  | succ n ih =>
      have hI : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
      have hprimeNat : n + 1 ≤ prime (n + 1 + 2) := by
        unfold prime
        have := Nat.add_two_le_nth_prime (n + 1 + 2 - 1)
        omega
      have hprime : (n : ℝ) + 1 ≤ (prime (n + 1 + 2) : ℝ) := by
        exact_mod_cast hprimeNat
      simp only [hI, Finset.sum_insert hnot, Nat.cast_succ, Nat.cast_add, Nat.cast_one]
      nlinarith only [ih, hprime]
