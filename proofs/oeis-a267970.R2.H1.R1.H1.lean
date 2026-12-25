import OMAReductions.R_oeis_a267970_R2_H1_R1
import Mathlib

-- Credit: @pankajarm
open OMA.S_oeis_a267970 Function Finset

-- A denominator-free Bernoulli bound. At each multiplication the new
-- error term a^(k+1) is bounded by (a+1)^(k+1).
private lemma step_bound (a k : ℕ) :
    (a+1)^k * a ≤ a^k * a + k * (a+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have scaled := Nat.mul_le_mul_right (a+1) ih
    have hp := Nat.pow_le_pow_left (Nat.le_succ a) (k+1)
    rw [pow_succ (a+1), pow_succ a] at hp ⊢
    linarith only [scaled,hp]

theorem OMA.solution : OMA.R_oeis_a267970_R2_H1_R1.H1 := by
  intro x hx
  have split : (5*x+1)^10 * (x-2) + (5*x+1)^10 * 2 = (5*x+1)^10 * x := by
    rw [← mul_add, Nat.sub_add_cancel hx.le]
  linarith only [step_bound (5*x) 10, split]
