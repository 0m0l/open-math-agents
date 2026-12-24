import OMAReductions.R_oeis_a261306_R1_H2_R1

-- Step oeis-a261306.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a261306.R1.H2.R1
-- Credit: @mattdax
-- H1 := ∀ n : ℕ, 3000 < n → a n = 0 → n = 3001 → (6 * n + 5).Prime

open OMA.S_oeis_a261306

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/357235 (adapted from A261308)
/-- The gcd divides an odd number, so every transition reverses parity. -/
private lemma parity (n : ℕ) (hn : 1 ≤ n) : a n % 2 = n % 2 := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hg : Odd (Nat.gcd (a n) (6 * n + 5)) :=
      Odd.of_dvd_nat (Nat.odd_iff.mpr (by omega)) (Nat.gcd_dvd_right _ _)
    rw [Nat.odd_iff] at hg
    rw [a, if_neg (by omega)]
    omega

theorem OMA.solution : OMA.R_oeis_a261306_R1_H2_R1.H1 := by
  intro n hn hz he
  have h := parity n (by omega)
  rw [hz] at h
  omega
