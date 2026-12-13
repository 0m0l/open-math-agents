import OMAStatements.S_mo_510782
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_510782.main := by
  intro x y z
  apply Nat.cast_injective (R := ℤ)
  push_cast
  have h1 : (1 + (x : ℤ) ^ 3) = (1 + x) * ((x : ℤ) ^ 2 - x + 1) := by ring
  have h2 : (1 + (x : ℤ) ^ 2 + (x : ℤ) ^ 4) = (1 + x + x ^ 2) * ((x : ℤ) ^ 2 - x + 1) := by ring
  rw [h1, h2]
  set t : ℤ := (x : ℤ) ^ 2 - x + 1
  set a : ℤ := 1 + (x : ℤ)
  set b : ℤ := 1 + (x : ℤ) + x ^ 2
  have e : ∀ n : ℕ, (a * t) ^ n + (b * t) ^ n = t ^ n * (a ^ n + b ^ n) := by
    intro n; rw [mul_pow, mul_pow]; ring
  rw [e, e, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm y z]
  ring
