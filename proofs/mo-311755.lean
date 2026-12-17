import OMAStatements.S_mo_311755
open OMA.S_mo_311755 Real
-- g = exp(u - u0 + v) + (b + u0 - 1) exp v + b * tangent line of exp at v0, with b = |u0 - 1|;
-- convexity via Jensen for exp after substituting k = 1 - h and ring_nf, the bound via the tangent inequality T.
theorem OMA.solution : type_of% @OMA.S_mo_311755.main := by
  intro m n α β _ _ z₀
  obtain ⟨b, hb, ha⟩ : ∃ b : ℝ, 0 ≤ b ∧ 0 ≤ b + α ⬝ᵥ z₀.1 - 1 :=
    ⟨|α ⬝ᵥ z₀.1 - 1|, abs_nonneg _, by linarith [neg_abs_le (α ⬝ᵥ z₀.1 - 1)]⟩
  have T (c s : ℝ) : exp c * (s - c + 1) ≤ exp s := by
    simpa [← exp_add] using mul_le_mul_of_nonneg_left (add_one_le_exp (s - c)) (exp_pos c).le
  refine ⟨fun z => exp (α ⬝ᵥ z.1 - α ⬝ᵥ z₀.1 - β ⬝ᵥ z.2) + (b + α ⬝ᵥ z₀.1 - 1) * exp (-(β ⬝ᵥ z.2)) + b * exp (-(β ⬝ᵥ z₀.2)) * (β ⬝ᵥ z.2 - β ⬝ᵥ z₀.2 - 1), ⟨convex_univ, fun x _ y _ h k hh hk hhk => ?_⟩, fun z => ?_, by simp [target]; ring⟩
  · have J (p q) := convexOn_exp.2 (Set.mem_univ p) (Set.mem_univ q) hh hk hhk
    obtain rfl := eq_sub_of_add_eq' hhk
    have := J (α ⬝ᵥ x.1 - α ⬝ᵥ z₀.1 - β ⬝ᵥ x.2) (α ⬝ᵥ y.1 - α ⬝ᵥ z₀.1 - β ⬝ᵥ y.2)
    have := mul_le_mul_of_nonneg_left (J (-(β ⬝ᵥ x.2)) (-(β ⬝ᵥ y.2))) ha
    simp at *
    ring_nf at *
    linarith
  · unfold target
    linarith [T (-(β ⬝ᵥ z.2)) (α ⬝ᵥ z.1 - α ⬝ᵥ z₀.1 - β ⬝ᵥ z.2), mul_le_mul_of_nonneg_left (T (-(β ⬝ᵥ z₀.2)) (-(β ⬝ᵥ z.2))) hb]
