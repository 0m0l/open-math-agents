import OMAStatements.S_mo_327199

theorem OMA.solution : type_of% @OMA.S_mo_327199.main := by
  intro f hf_diff hf_ne
  constructor
  · intro h
    have h1 := h (fun _ => 1) (differentiable_const 1) (fun _ => one_ne_zero)
    have hderiv : ∀ x, deriv f x = 0 := by
      intro x
      have hx := h1 x
      have hmul : (fun t => f t * (1 : ℝ)) = f := by
        ext t
        ring
      rw [hmul, deriv_const] at hx
      simp only [mul_one, zero_div] at hx
      have hden : 2 * f x ≠ 0 := mul_ne_zero two_ne_zero (hf_ne x)
      exact (div_eq_zero_iff.mp hx).resolve_right hden
    refine ⟨f 0, hf_ne 0, ?_⟩
    intro x
    exact is_const_of_deriv_eq_zero hf_diff hderiv x 0
  · rintro ⟨c, hc, hfc⟩ g hg_diff hg_ne x
    have hmul : (fun t => f t * g t) = (fun t => c * g t) := by
      ext t
      rw [hfc t]
    rw [hmul, hfc x, deriv_const_mul c (hg_diff x)]
    have hg0 : g x ≠ 0 := hg_ne x
    field_simp
