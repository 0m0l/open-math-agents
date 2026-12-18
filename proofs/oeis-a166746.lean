import OMAStatements.S_oeis_a166746

open OMA.S_oeis_a166746

theorem OMA.solution : type_of% @OMA.S_oeis_a166746.main := by
  refine ⟨1, by norm_num, 0, ?_⟩
  have h : (fun _ : ℕ => (0 : ℝ)) =ᶠ[Filter.atTop] (fun n : ℕ => (a n : ℝ) / (1 : ℝ) ^ n) := by
    apply Filter.eventually_atTop.mpr
    refine ⟨13, ?_⟩
    intro n hn
    have ha : a n = 0 := by
      unfold a
      apply List.getD_eq_default
      change 12 ≤ n - 1
      omega
    simp [ha]
  exact (Filter.tendsto_congr' h).mp tendsto_const_nhds
