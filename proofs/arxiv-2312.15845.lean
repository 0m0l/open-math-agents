import OMAStatements.S_arxiv_2312_15845
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_15845.main := by
  intro T
  have key : ∀ T : ℕ, 1 ≤ T → (∑ t ∈ Finset.Ico 1 T, ((t : ℝ) + 4)^2 * (1 / 4 : ℝ)^t) +
      (4 / 3 * (T : ℝ) ^ 2 + 104 / 9 * T + 692 / 27) * (1 / 4 : ℝ) ^ T = 260 / 27 := by
    intro T hT
    induction T, hT using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top hn]
      have e : ((n : ℝ) + 4) ^ 2 * (1 / 4 : ℝ) ^ n + (4 / 3 * ((n : ℝ) + 1) ^ 2 + 104 / 9 * ((n : ℝ) + 1)
          + 692 / 27) * (1 / 4 : ℝ) ^ (n + 1) = (4 / 3 * (n : ℝ) ^ 2 + 104 / 9 * n + 692 / 27) * (1 / 4 : ℝ) ^ n := by
        rw [pow_succ]; ring
      push_cast
      linarith
  rcases Nat.lt_or_ge T 1 with h | h
  · interval_cases T; simp
  · have := key T h
    have hpos : 0 ≤ (4 / 3 * (T : ℝ) ^ 2 + 104 / 9 * T + 692 / 27) * (1 / 4 : ℝ) ^ T := by positivity
    linarith
