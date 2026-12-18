import OMAStatements.S_arxiv_2609_30853
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30853.main := by
  intro e he0 h0 hs
  have key : ∀ n, e n ≤ (1 / 2 : ℝ) ^ n * e 0 ∧ e n ≤ (2 : ℝ) ^ (-20 : ℤ) := by
    intro n
    induction n with
    | zero => exact ⟨by simp, h0⟩
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      have hp : (2 : ℝ) ^ (-20 : ℤ) = 1 / 1048576 := by norm_num
      rw [hp] at h2 ⊢
      have hn := he0 n
      have hq : (0:ℝ) ≤ (1 / 2 : ℝ) ^ n * e 0 := mul_nonneg (by positivity) (he0 0)
      have h3 : e (n + 1) ≤ e n / 2 := by nlinarith [hs n]
      refine ⟨?_, ?_⟩
      · rw [pow_succ]; nlinarith
      · nlinarith
  exact fun n => (key n).1
