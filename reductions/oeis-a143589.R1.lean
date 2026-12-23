import OMAStatements.S_oeis_a143589

-- Credit: @TheBeems
-- Compare the row-length observation in desk #542570.
namespace OMA.R_oeis_a143589_R1

open OMA.S_oeis_a143589

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    2 * (L (n + 1) : ℝ) - 3 * (L n : ℝ) =
      ((row n).count 2 : ℝ) - ((row n).count 1 : ℝ)

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    |((row n).count 2 : ℝ) - ((row n).count 1 : ℝ)| ≤ 3 * (4 / 3 : ℝ) ^ n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a143589.main := by
  intro h1 h2
  let f := fun n : ℕ => (L n : ℝ) * (2 / 3 : ℝ) ^ n
  have step : ∀ n : ℕ, dist (f n) (f (n + 1)) ≤ 1 * (8 / 9 : ℝ) ^ n := by
    intro n
    by_cases hz : n = 0
    · subst n
      norm_num [Real.dist_eq, f, L, row]
    have hn : 1 ≤ n := by omega
    have h : f (n + 1) - f n = (2 * (L (n + 1) : ℝ) - 3 * (L n : ℝ)) *
        ((2 / 3 : ℝ) ^ n / 3) := by
      dsimp [f]
      rw [pow_succ]
      ring
    rw [Real.dist_eq, abs_sub_comm, h, h1 n hn, abs_mul,
      abs_of_nonneg (show 0 ≤ (2 / 3 : ℝ) ^ n / 3 by positivity)]
    refine (mul_le_mul_of_nonneg_right (h2 n hn)
      (show 0 ≤ (2 / 3 : ℝ) ^ n / 3 by positivity)).trans ?_
    have he : (8 / 9 : ℝ) ^ n = (4 / 3 : ℝ) ^ n * (2 / 3 : ℝ) ^ n := by
      rw [← mul_pow]
      norm_num
    rw [he]
    exact le_of_eq (by ring)
  exact cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (8 / 9) 1 (by norm_num) step)

end OMA.R_oeis_a143589_R1
