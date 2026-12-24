import OMAReductions.R_mse_1595838_R1_H2_R1
import Mathlib

private theorem totBound (n : ℕ) : n ≤ 2*n.totient^2 ∧ (¬2 ∣ n → n ≤ n.totient^2) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p n hp =>
    rcases n with _ | n
    · simp
    have h := hp.two_le
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [Nat.totient_prime_pow_succ hp, pow_succ, mul_pow, Nat.add_sub_cancel]
    have hq := Nat.le_self_pow two_ne_zero ((q + 1) ^ n)
    refine ⟨(Nat.mul_le_mul hq ?_).trans_eq (mul_left_comm _ _ _), fun hd => Nat.mul_le_mul hq ?_⟩
    · nlinarith
    · have h3 : 2 ≤ q := by
        by_contra! h'
        exact hd (dvd_mul_of_dvd_right (by omega : 2 ∣ q + 1) _)
      nlinarith
  | coprime a b _ _ hab ha hb =>
    rw [Nat.totient_mul hab, mul_pow]
    refine ⟨?_, fun h => Nat.mul_le_mul (ha.2 fun d => h (dvd_mul_of_dvd_left d _)) (hb.2 fun d => h (dvd_mul_of_dvd_right d _))⟩
    by_cases h : 2 ∣ a
    · rw [← mul_assoc]
      exact Nat.mul_le_mul ha.1 (hb.2 fun k => by cases Nat.eq_one_of_dvd_coprimes hab h k)
    · rw [mul_left_comm]
      exact Nat.mul_le_mul (ha.2 h) hb.1

theorem OMA.solution : OMA.R_mse_1595838_R1_H2_R1.H1 := by
  intro n m hn hm
  have := Nat.fib_mono (show 2*n+1 ≤ m by omega)
  rw [Nat.fib_two_mul_add_one] at this
  by_contra! h
  have := Nat.pow_le_pow_left (h.trans (Nat.totient_le _)) 2
  have := Nat.pow_lt_pow_left (Nat.fib_lt_fib_succ (n := n) (by omega)) two_ne_zero
  have := (totBound (Nat.fib m)).1
  omega
