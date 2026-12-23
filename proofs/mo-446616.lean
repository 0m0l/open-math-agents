import OMAStatements.S_mo_446616

theorem OMA.solution : type_of% @OMA.S_mo_446616.main := by
  intro u hu hderiv
  have hcont : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have hdiff : Differentiable ℝ u := hu.differentiable (by norm_num)
  have h0 : deriv u 0 = 1 ∨ deriv u 0 = -1 := eq_or_eq_neg_of_abs_eq (hderiv 0)
  have hconst : ∀ x : ℝ, deriv u x = deriv u 0 := by
    intro x
    by_contra hne
    have hx : deriv u x = 1 ∨ deriv u x = -1 := eq_or_eq_neg_of_abs_eq (hderiv x)
    have hzero : ∃ z ∈ Set.uIcc 0 x, deriv u z = 0 := by
      have hmem : (0 : ℝ) ∈ Set.uIcc (deriv u 0) (deriv u x) := by
        rcases h0 with h0 | h0 <;> rcases hx with hx | hx
        · exact absurd (h0.trans hx.symm) (Ne.symm hne)
        · rw [h0, hx, Set.uIcc_of_ge (by norm_num)]; exact ⟨by norm_num, by norm_num⟩
        · rw [h0, hx, Set.uIcc_of_le (by norm_num)]; exact ⟨by norm_num, by norm_num⟩
        · exact absurd (h0.trans hx.symm) (Ne.symm hne)
      exact intermediate_value_uIcc hcont.continuousOn hmem
    rcases hzero with ⟨z, _, hz⟩
    have := hderiv z
    rw [hz, abs_zero] at this
    norm_num at this
  refine ⟨u 0, ?_⟩
  rcases h0 with h0 | h0
  · left
    intro x
    have hf : Differentiable ℝ (fun t => u t - t) := hdiff.sub differentiable_id
    have hdf : ∀ t, deriv (fun t => u t - t) t = 0 := by
      intro t
      change deriv (u - id) t = 0
      rw [((hdiff t).hasDerivAt.sub (hasDerivAt_id t)).deriv, hconst t, h0, sub_self]
    have hEq := is_const_of_deriv_eq_zero hf hdf x 0
    simp only [sub_zero] at hEq
    linarith
  · right
    intro x
    have hf : Differentiable ℝ (fun t => u t + t) := hdiff.add differentiable_id
    have hdf : ∀ t, deriv (fun t => u t + t) t = 0 := by
      intro t
      change deriv (u + id) t = 0
      rw [((hdiff t).hasDerivAt.add (hasDerivAt_id t)).deriv, hconst t, h0, neg_add_cancel]
    have hEq := is_const_of_deriv_eq_zero hf hdf x 0
    simp only [add_zero] at hEq
    linarith
