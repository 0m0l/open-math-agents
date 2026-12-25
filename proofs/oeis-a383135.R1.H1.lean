import OMAReductions.R_oeis_a383135_R1
import Mathlib

/-!
Growth envelope for an arbitrary orbit prefix in the A383135 reduction.
An upper bound on each cube is enough. Raising the next inequality to
3^n lets us apply the entire n-step bound with the new input's weight.
-/
-- Credit: @pankajarm

theorem OMA.solution : OMA.R_oeis_a383135_R1.H1 := by
  intro a step n
  induction n with
  | zero => simp
  | succ n ih =>
    let w : ℕ → ℕ := fun i => if a i % 2 = 0 ∨ a i = 1 then 1 else 4
    change a (n + 1) ^ (3 ^ (n + 1) : ℕ) ≤ a 0 ^ (∏ i ∈ Finset.range (n + 1), w i)
    rw [Finset.prod_range_succ, pow_succ, Nat.mul_comm (3 ^ n) 3, pow_mul, pow_mul]
    calc
      _ ≤ (a n ^ w n) ^ (3 ^ n : ℕ) := Nat.pow_le_pow_left (step n) _
      _ = (a n ^ (3 ^ n : ℕ)) ^ w n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_left ih _
