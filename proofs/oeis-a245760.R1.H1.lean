import OMAReductions.R_oeis_a245760_R1

-- Step oeis-a245760.R1.H1: hypothesis H1 of reduction oeis-a245760.R1
-- Credit: @mattdax
-- H1 := ∀ b n : ℕ, 2 ≤ b → b ≤ n → S_oeis_a245760.dp b n < n

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/357702
open OMA.S_oeis_a245760

-- The quotient is positive whenever the number has more than one digit.
private lemma digit_bound (b : ℕ) (hb : 2 ≤ b) (n : ℕ) (hn : 0 < n) :
    dp b n ≤ n ∧ (b ≤ n → dp b n < n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < b
    · exact ⟨by simp [dp, Nat.digits_of_lt b n hn.ne' h], fun h' ↦ (h.not_ge h').elim⟩
    have hq : 0 < n / b := Nat.div_pos (le_of_not_gt h) (by omega)
    have hprod := (ih (n / b) (Nat.div_lt_self hn hb) hq).1
    have hs : dp b n < n := by
      calc
        dp b n = n % b * dp b (n / b) := by rw [dp, Nat.digits_def' hb hn, List.prod_cons, dp]
        _ ≤ n % b * (n / b) := Nat.mul_le_mul_left _ hprod
        _ < b * (n / b) := Nat.mul_lt_mul_of_pos_right (Nat.mod_lt n (by omega)) hq
        _ ≤ n := Nat.mul_div_le n b
    exact ⟨hs.le, fun _ ↦ hs⟩

theorem OMA.solution : OMA.R_oeis_a245760_R1.H1 := by
  intro b n hb hn
  exact (digit_bound b hb n (by omega)).2 hn

