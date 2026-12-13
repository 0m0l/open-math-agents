import OMAStatements.S_mo_486745

open OMA.S_mo_486745

theorem OMA.solution : type_of% @OMA.S_mo_486745.main := by
  intro Q ρ π γ hγ0 hγ1 hQ hπ hρ t ht
  set v : ℝ → MeasureTheory.Lp ℝ 1 (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
    fun s => Real.exp s • (F (ρ s) - F π) with hv
  have hderiv : ∀ x ∈ Set.Ici (0:ℝ),
      HasDerivWithinAt v (Real.exp x • (F (Q (ρ x)) - F π)) (Set.Ici 0) x := by
    intro x hx
    have h1 := (Real.hasDerivAt_exp x).hasDerivWithinAt (s := Set.Ici (0:ℝ))
    have h2 := (hρ x hx).sub_const (F π)
    have h3 := h1.smul h2
    have hd : Real.exp x • (F (Q (ρ x)) - F (ρ x)) + Real.exp x • (F (ρ x) - F π)
        = Real.exp x • (F (Q (ρ x)) - F π) := by
      rw [← smul_add, sub_add_sub_cancel]
    exact h3.congr_deriv hd
  have hnv : ∀ s, ‖v s‖ = Real.exp s * W₁ (ρ s) π := by
    intro s
    simp only [hv, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos s), W₁]
  have hcont : ContinuousOn v (Set.Icc 0 t) := by
    intro x hx
    exact (hderiv x hx.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
  have hderiv' : ∀ x ∈ Set.Ico (0:ℝ) t,
      HasDerivWithinAt v (Real.exp x • (F (Q (ρ x)) - F π)) (Set.Ici x) x :=
    fun x hx => (hderiv x hx.1).mono (Set.Ici_subset_Ici.mpr hx.1)
  have hbound : ∀ x ∈ Set.Ico (0:ℝ) t,
      ‖Real.exp x • (F (Q (ρ x)) - F π)‖ ≤ γ * ‖v x‖ + 0 := by
    intro x _
    rw [hnv, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x), add_zero]
    have hq : ‖F (Q (ρ x)) - F π‖ ≤ γ * W₁ (ρ x) π := by
      have := hQ (ρ x) π
      rw [hπ] at this
      exact this
    calc Real.exp x * ‖F (Q (ρ x)) - F π‖ ≤ Real.exp x * (γ * W₁ (ρ x) π) :=
          mul_le_mul_of_nonneg_left hq (Real.exp_pos x).le
      _ = γ * (Real.exp x * W₁ (ρ x) π) := by ring
  have key := norm_le_gronwallBound_of_norm_deriv_right_le hcont hderiv' le_rfl hbound t
    ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0, sub_zero, hnv, hnv, Real.exp_zero, one_mul] at key
  have e : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  calc W₁ (ρ t) π = Real.exp (-t) * (Real.exp t * W₁ (ρ t) π) := by
        rw [← mul_assoc, e, one_mul]
    _ ≤ Real.exp (-t) * (W₁ (ρ 0) π * Real.exp (γ * t)) :=
        mul_le_mul_of_nonneg_left key (Real.exp_pos _).le
    _ = W₁ (ρ 0) π * Real.exp ((γ - 1) * t) := by
        rw [show (γ - 1) * t = γ * t + -t by ring, Real.exp_add]; ring
