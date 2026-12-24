import OMAStatements.S_mo_383467
import Mathlib

/-!
For composite `n > 5` we show `2 * n ∣ (n - 1).factorial`, using that `x * y ∣ m!` when `0 < x < y ≤ m`.
Write `n = p * b` with `p = minFac n ≤ b`. If `p ≥ 3`, use the factors `p < 2b ≤ n - 1`.
If `p = 2`, use `4` and `b` (for `b ≥ 5`); `n = 6, 8` are checked directly.
Then `Gamma n = (n-1)! = 2 n k`, so the argument of `sin` is `k π`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_383467.main := by
  intro n h5 hnp
  have H : ∀ x z m : ℕ, 0 < x → x ≤ z → z + 1 ≤ m → x * (z + 1) ∣ m.factorial := by
    intro x z m hx hxz hzm
    have h1 : x * (z + 1) ∣ (z + 1).factorial := by
      rw [Nat.factorial_succ, mul_comm (z + 1)]
      exact mul_dvd_mul (Nat.dvd_factorial hx hxz) (dvd_refl _)
    exact h1.trans (Nat.factorial_dvd_factorial hzm)
  have key : 2 * n ∣ (n - 1).factorial := by
    obtain ⟨b, hb⟩ := Nat.minFac_dvd n
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hp2 := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    generalize n.minFac = p at hb hsq hp2
    subst hb
    have hpb : p ≤ b := by nlinarith
    rcases (by omega : p = 2 ∨ 3 ≤ p) with rfl | hp3
    · rcases (by omega : b = 3 ∨ b = 4 ∨ 5 ≤ b) with rfl | rfl | hb5
      · decide
      · decide
      · have := H 4 (b - 1) (2 * b - 1) (by norm_num) (by omega) (by omega)
        rwa [show b - 1 + 1 = b by omega, show 4 * b = 2 * (2 * b) by omega] at this
    · have h3 : 3 * b ≤ p * b := Nat.mul_le_mul_right b hp3
      have := H p (2 * b - 1) (p * b - 1) (by omega) (by omega) (by omega)
      rwa [show 2 * b - 1 + 1 = 2 * b by omega, show p * (2 * b) = 2 * (p * b) by ring] at this
  obtain ⟨k, hk⟩ := key
  have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = n := by
    have : (n - 1 : ℕ) + 1 = n := by omega
    exact_mod_cast this
  have hG : Real.Gamma n = ((2 * n * k : ℕ) : ℝ) := by
    rw [← hk, ← hn1, Real.Gamma_nat_eq_factorial]
  have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hne : (2 * (n : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero hpos.ne'
  have harg : Real.pi * ((2 * n * k : ℕ) : ℝ) / (2 * n) = k * Real.pi := by
    rw [div_eq_iff hne]
    push_cast
    ring
  rw [hG, harg, Real.sin_nat_mul_pi]
  norm_num
