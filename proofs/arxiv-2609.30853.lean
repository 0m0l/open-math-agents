import OMAStatements.S_arxiv_2609_30853
import Mathlib

-- Problem: Faster Linear Programming with $\sqrt{\mathrm{rank}}$ Linear System Solves
-- Upstream: formal-conjectures statements/arxiv-2609.30853.lean:0 (declaration OMA.S_arxiv_2609_30853.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30853.main := by
  intro e he0 h0 hrec n
  have h00 : e 0 ≤ 1/8 := h0.trans (by norm_num)
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hen : e n ≤ e 0 := le_trans ih ((mul_le_mul_of_nonneg_right hp (he0 0)).trans_eq (one_mul _))
    have h4 : 4 * e n ≤ 1/2 := by linarith
    calc e (n+1) ≤ 4 * (e n)^2 := hrec n
      _ = (4 * e n) * e n := by ring
      _ ≤ (1/2) * e n := mul_le_mul_of_nonneg_right h4 (he0 n)
      _ ≤ (1/2) * ((1/2)^n * e 0) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1/2)^(n+1) * e 0 := by ring

