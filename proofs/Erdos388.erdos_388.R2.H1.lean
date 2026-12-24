import OMAReductions.R_Erdos388_erdos_388_R2

-- Step Erdos388.erdos_388.R2.H1: hypothesis H1 of reduction Erdos388.erdos_388.R2
-- Credit: @lennyRug
-- H1 := ∀ m d k l : ℕ, 3 < l → l < k → k ≤ d →     (m + 1).ascFactorial k = (m + d + 1).ascFactorial l → m < 2 * l * d

theorem OMA.solution : OMA.R_Erdos388_erdos_388_R2.H1 := by
  -- The reduction file proves this hypothesis itself (theorem size_bound); nothing new is needed here.
  exact OMA.R_Erdos388_erdos_388_R2.size_bound

