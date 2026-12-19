import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H1_R2
import Mathlib

-- Step CollatzConjecture.collatz_conjecture.R3.H1.R3.H1.R2.H1

/-!
For X >= 3 ^ k0 let k be the integer logarithm of X to base 3. Then k0 <= k and 3 ^ k <= X < 3 * 3 ^ k,
so X < 3 * 3 ^ k <= 3 * d * f (3 ^ k) <= 3 * d * f X, because f is monotone.
-/

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H1_R2.H1 := by
  intro f d k₀ hf hd h X hX
  have hX0 : X ≠ 0 := by
    have : 0 < 3 ^ k₀ := by positivity
    omega
  have hk : k₀ ≤ Nat.log 3 X := Nat.le_log_of_pow_le (by norm_num) hX
  have h1 : 3 ^ Nat.log 3 X ≤ X := Nat.pow_log_le_self 3 hX0
  have h2 : X < 3 ^ (Nat.log 3 X + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
  have h3 := h _ hk
  have h4 : d * f (3 ^ Nat.log 3 X) ≤ d * f X := Nat.mul_le_mul_left d (hf h1)
  rw [pow_succ] at h2
  calc X ≤ 3 * (d * f X) := by omega
    _ = 3 * d * f X := by ring
