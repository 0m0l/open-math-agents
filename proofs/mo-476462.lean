import OMAStatements.S_mo_476462

open Complex Real

theorem OMA.solution : type_of% @OMA.S_mo_476462.main := by
  have inj : Set.InjOn Complex.exp {z : ℂ | 0 ≤ z.im ∧ z.im < 2 * π} := by
    rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ h
    apply sub_right_inj (a := (π : ℂ) * I) |>.mp
    refine Complex.exp_inj_of_neg_pi_lt_of_le_pi ?_ ?_ ?_ ?_ ?_
    all_goals try simp only [sub_im, mul_I_im, ofReal_re] <;> linarith
    rw [Complex.exp_sub, Complex.exp_sub, h]
  have alg := Algebraic.countable ℚ ℂ
  have many : ¬ Set.Countable {z : ℂ | 0 ≤ z.im ∧ z.im < 2 * π ∧ Transcendental ℚ z} := by
    intro hc
    apply Set.not_countable_univ (α := ℝ)
    refine ((alg.union hc).preimage Complex.ofReal_injective).mono ?_
    intro x _
    by_cases ha : IsAlgebraic ℚ (x : ℂ)
    · exact Or.inl ha
    · exact Or.inr ⟨by simp, by simpa using Real.two_pi_pos, ha⟩
  refine ⟨inj, alg, many, ?_⟩
  intro hc
  have bad : Set.Countable {z : ℂ | 0 ≤ z.im ∧ z.im < 2 * π ∧ IsAlgebraic ℚ (Complex.exp z)} :=
    by
      refine Set.MapsTo.countable_of_injOn (f := Complex.exp) ?_ ?_ alg
      · exact fun _ hz => hz.2.2
      · apply inj.mono
        exact fun _ hz => ⟨hz.1, hz.2.1⟩
  apply many
  refine (bad.union hc).mono ?_
  rintro z ⟨hz, hz', ht⟩
  by_cases ha : IsAlgebraic ℚ (Complex.exp z)
  · exact Or.inl ⟨hz, hz', ha⟩
  · exact Or.inr ⟨hz, hz', ht, ha⟩
