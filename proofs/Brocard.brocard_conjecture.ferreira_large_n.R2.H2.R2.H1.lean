import OMAReductions.R_Brocard_brocard_conjecture_ferreira_large_n_R2_H2_R2

/-!
# Lower bound for the odd-cutoff sieve density

When the cutoff increases from u to u+2, at most the odd number u+2 enters the
prime product. Its squared factor satisfies (u+2)(1−1/(u+2))² ≥ u.
-/

open Finset

theorem OMA.solution : OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R2_H2_R2.H1 := by
  intro m
  induction m with
  | zero =>
    change 1 ≤ 4 * (3 : ℝ) * (∏ r ∈ Nat.primesLE 3, (1 - 1 / (r : ℝ))) ^ 2
    norm_num [show Nat.primesLE 3 = {2, 3} by decide]
  | succ m ih =>
    let u := 2 * m + 3
    let P := ∏ r ∈ Nat.primesLE u, (1 - 1 / (r : ℝ))
    change 1 ≤ 4 * (u : ℝ) * P ^ 2 at ih
    have hs : 2 * (m + 1) + 3 = u + 2 := by dsimp [u]; omega
    have hn : ¬ (u + 1).Prime := by
      intro hp
      rcases hp.eq_two_or_odd with h | h <;> dsimp [u] at h <;> omega
    dsimp only
    rw [hs, Nat.primesLE_succ (u + 1), Nat.primesLE_succ u, if_neg hn]
    by_cases hp : (u + 2).Prime
    · have hnot : u + 2 ∉ Nat.primesLE u := by simp [Nat.mem_primesLE]
      rw [if_pos hp, prod_insert hnot]
      change 1 ≤ 4 * (↑(u + 2) : ℝ) * ((1 - 1 / ↑(u + 2)) * P) ^ 2
      push_cast
      have hu : 0 < (u : ℝ) + 2 := by positivity
      have hstep : (u : ℝ) ≤ (u + 2) * (1 - 1 / ((u : ℝ) + 2)) ^ 2 := by
        field_simp
        nlinarith
      nlinarith only [ih, mul_le_mul_of_nonneg_right hstep (sq_nonneg P)]
    · rw [if_neg hp]
      push_cast
      change 1 ≤ 4 * ((u : ℝ) + 2) * P ^ 2
      nlinarith [sq_nonneg P]
