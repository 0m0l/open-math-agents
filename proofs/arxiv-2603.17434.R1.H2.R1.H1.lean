import OMAReductions.R_arxiv_2603_17434_R1_H2_R1
import Mathlib

/-! The preceding Chebyshev value is a square root of one modulo the current
value. For an odd prime power its two neighboring integers cannot both be
divisible by the prime, and neither can be divisible by the full power. -/

open Polynomial Polynomial.Chebyshev

theorem OMA.solution : OMA.R_arxiv_2603_17434_R1_H2_R1.H1 := by
  intro k j p e hk hj hp z9 z2
  let u (n : ℕ) := (S ℤ (n : ℤ)).eval (k : ℤ)
  have z0 (n : ℕ) : 1 ≤ u n ∧ u n + 2 ≤ u (n + 1) := by
    induction n with
    | zero => simpa [u] using hk
    | succ n ih =>
      have z7 : u (n + 2) = k * u (n + 1) - u n := by simp [u, Nat.cast_add, S_add_two, eval_sub, eval_mul]
      change 1 ≤ u (n + 1) ∧ u (n + 1) + 2 ≤ u (n + 2)
      rw [z7]
      have z5 : (3 : ℤ) ≤ k := by exact_mod_cast hk
      constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr z5) (show 0 ≤ u (n+1) by omega)]
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
  let b := u (n+1)
  change u (n+2) = (p : ℤ)^e at z2
  have z4 := congrArg (eval (k : ℤ)) (S_sq_add_S_sq ℤ (↑(n+1 : ℕ)))
  have z8 : b^2 + u (n+2)^2 - k*b*u (n+2) = 1 := by
    simpa [b, u, Nat.cast_add, add_assoc] using z4
  have hd : (p : ℤ)^e ∣ (b-1)*(b+1) := by
    refine ⟨k*b-u (n+2), ?_⟩
    rw [← z2]
    linear_combination z8
  have hb := z0 n
  have hc := z0 (n+1)
  change 1 ≤ b ∧ b + 2 ≤ u (n+2) at hc
  have z3 : 0 < b - 1 := by dsimp [b]; omega
  have z1 := Nat.prime_iff_prime_int.mp hp
  by_cases h : (p : ℤ) ∣ b - 1
  · have z6 : ¬ (p : ℤ) ∣ b + 1 := by
      intro h'
      have ht : (p : ℤ) ∣ 2 := by simpa using dvd_sub h' h
      have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) ht
      omega
    have := Int.le_of_dvd z3 (z1.pow_dvd_of_dvd_mul_right e z6 hd)
    omega
  · have := Int.le_of_dvd (by omega : 0 < b+1) (z1.pow_dvd_of_dvd_mul_left e h hd)
    omega
