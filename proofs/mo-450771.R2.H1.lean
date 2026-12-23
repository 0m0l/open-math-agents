import OMAReductions.R_mo_450771_R2

-- Step mo-450771.R2.H1: hypothesis H1 of reduction mo-450771.R2
-- Credit: @StarExplorerWorldDestroyer
-- H1 := ∀ n : ℕ, n < 1024 → n ≠ 2 →     (8 * n.factorial + 9).sqrt ^ 2 ≠ 8 * n.factorial + 9

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mo_450771_R2.H1 := by
  (try unfold OMA.R_mo_450771_R2.H1)
  first
    | (intro n; intros; interval_cases n <;> (first | decide | (norm_num [OMA.R_mo_450771_R2.H1]; done) | (simp_all [OMA.R_mo_450771_R2.H1]; done) | omega); done)
    | (intro n; intros; interval_cases n <;> (first | (simp only [OMA.R_mo_450771_R2.H1]; decide) | (simp [OMA.R_mo_450771_R2.H1]; decide) | rfl); done)
