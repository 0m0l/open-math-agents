import OMAReductions.R_oeis_a183712_R1

-- Step oeis-a183712.R1.H1: hypothesis H1 of reduction oeis-a183712.R1
-- The root set is closed, bounded above by 4, and nonempty (sign change on [3, 4]),
-- so its supremum is a greatest element.

theorem OMA.solution : OMA.R_oeis_a183712_R1.H1 := by
  show ∃ k : ℝ, IsGreatest {x : ℝ | x ^ 3 - 3 * x ^ 2 - x + 1 = 0} k
  set S := {x : ℝ | x ^ 3 - 3 * x ^ 2 - x + 1 = 0} with hS
  have hcont : Continuous (fun x : ℝ => x ^ 3 - 3 * x ^ 2 - x + 1) := by fun_prop
  have hclosed : IsClosed S := isClosed_eq hcont continuous_const
  have hbdd : BddAbove S := by
    refine ⟨4, fun x hx => ?_⟩
    simp only [hS, Set.mem_ofPred_eq] at hx
    by_contra h
    push Not at h
    nlinarith [sq_nonneg x, mul_pos (by linarith : (0:ℝ) < x - 4) (by nlinarith : (0:ℝ) < x ^ 2)]
  have hne : S.Nonempty := by
    have h34 : (3:ℝ) ≤ 4 := by norm_num
    have := intermediate_value_Icc h34 hcont.continuousOn
    have h0 : (0:ℝ) ∈ Set.Icc ((3:ℝ) ^ 3 - 3 * 3 ^ 2 - 3 + 1) ((4:ℝ) ^ 3 - 3 * 4 ^ 2 - 4 + 1) := by
      norm_num
    obtain ⟨c, -, hc⟩ := this h0
    exact ⟨c, hc⟩
  exact ⟨sSup S, hclosed.csSup_mem hne hbdd, fun x hx => le_csSup hbdd hx⟩
