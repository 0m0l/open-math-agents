import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1_H2_R2

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R3.H3.R1.H2.R2.H1: hypothesis H1 of reduction
-- Erdos396.erdos_396.R2.H2.R2.H2.R3.H3.R1.H2.R2 (reduction by @tsik2011-dev).
-- Credit: @ajghergich
-- Written by claude-code (claude-opus-5-5).

/-!
Base-`p` digit carry. Write `j = k + 1`. Then `n % p ^ (k + 1) = n % p ^ k + p ^ k * d` with
`d = (n / p ^ k) % p` (`Nat.mod_mul`), and `p ≤ 2 * d` gives
`p ^ (k + 1) = p ^ k * p ≤ 2 * (p ^ k * d) ≤ 2 * (n % p ^ (k + 1))`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R1_H2_R2.H1 := by
  intro n p j _hp hj hdig
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  have hd : p ≤ 2 * (n / p ^ k % p) := by simpa using hdig
  rw [pow_succ, Nat.mod_mul]
  calc p ^ k * p ≤ p ^ k * (2 * (n / p ^ k % p)) := Nat.mul_le_mul_left _ hd
    _ = 2 * (p ^ k * (n / p ^ k % p)) := by ring
    _ ≤ 2 * (n % p ^ k + p ^ k * (n / p ^ k % p)) :=
        Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
