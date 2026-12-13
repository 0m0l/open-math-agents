import OMAReductions.R_OeisA115366_conjecture_R1_H2_R1
import Mathlib

-- Step OeisA115366.conjecture.R1.H2.R1.H1: hypothesis H1 of reduction OeisA115366.conjecture.R1.H2.R1

/-!
Bridge. Take `α = 1.77` and `β = 1.78`. For `n ≥ max N₀ 1` the count `π'(10 ^ n)` is positive
(it counts the prime `2`), so dividing `177 π' ≤ 100 a n ≤ 178 π'` by `100 π'` gives the bounds.
-/

open Filter OeisA115366 in
theorem OMA.solution : OMA.R_OeisA115366_conjecture_R1_H2_R1.H1 := by
  unfold OMA.R_OeisA115366_conjecture_R1_H2_R1.H1
  rintro ⟨N₀, h⟩
  refine ⟨1.77, 1.78, le_rfl, le_rfl, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := h n (le_of_max_le_left hn)
  have hpos : 0 < Nat.primeCounting' (10 ^ n) := by
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have h3 : 3 ≤ 10 ^ n := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hn1)
    have := Nat.monotone_primeCounting' h3
    have h0 : 0 < Nat.primeCounting' 3 := by decide
    omega
  have hP : (0 : ℝ) < (Nat.primeCounting' (10 ^ n) : ℝ) := by exact_mod_cast hpos
  have h1' : (177 : ℝ) * Nat.primeCounting' (10 ^ n) ≤ 100 * (a n : ℝ) := by exact_mod_cast h1
  have h2' : (100 : ℝ) * (a n : ℝ) ≤ 178 * Nat.primeCounting' (10 ^ n) := by exact_mod_cast h2
  constructor
  · show (1.77 : ℝ) ≤ (a n : ℝ) / (Nat.primeCounting' (10 ^ n) : ℝ)
    rw [le_div_iff₀ hP]; norm_num; linarith
  · show (a n : ℝ) / (Nat.primeCounting' (10 ^ n) : ℝ) ≤ 1.78
    rw [div_le_iff₀ hP]; norm_num; linarith
