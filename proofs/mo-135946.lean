import OMAStatements.S_mo_135946

-- Problem: derivatives mapping [0,1] into itself have fixed points (MathOverflow 135946)
-- Upstream: formal-conjectures statements/mo-135946.lean (declaration OMA.S_mo_135946.main)
-- Credit: @yhay81
-- h(x) = f(x) - x²/2 has derivative g(x) - x, which is ≥ 0 at 0 and ≤ 0 at 1; if neither is 0,
-- Darboux's theorem gives a zero in between.

theorem OMA.solution : type_of% @OMA.S_mo_135946.main := by
  intro f g hf hg
  have hh : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun y => f y - y * y / 2) (g x - x) (Set.Icc 0 1) x := by
    intro x hx
    have := (hf x hx).sub (((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2).hasDerivWithinAt
    refine this.congr_deriv ?_
    simp only [id]
    ring
  have h0 := hg 0 (by norm_num)
  have h1 := hg 1 (by norm_num)
  by_cases e0 : g 0 = 0
  · exact ⟨0, by norm_num, e0⟩
  by_cases e1 : g 1 = 1
  · exact ⟨1, by norm_num, e1⟩
  obtain ⟨c, hc, hc0⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt (by norm_num) hh (sub_pos.2 (h0.1.lt_of_ne (Ne.symm e0))) (sub_neg.2 (h1.2.lt_of_ne e1))
  exact ⟨c, Set.Ioo_subset_Icc_self hc, by linarith⟩
