import OMAStatements.S_mo_486745
import Mathlib

-- Credit: @pankajarm
theorem OMA.solution : type_of% @OMA.S_mo_486745.main := by
  intro Q ρ π γ hγ0 hγ1 hQ hπ hρ t ht
  simp only [OMA.S_mo_486745.W₁] at hQ ⊢
  set G : ℝ → MeasureTheory.Lp ℝ 1 (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
    fun s => OMA.S_mo_486745.F (ρ s) with hG
  set g := fun s : ℝ => Real.exp s • (G s - OMA.S_mo_486745.F π) with hg
  have hderiv : ∀ s ∈ Set.Ici (0:ℝ), HasDerivWithinAt g
      (Real.exp s • (OMA.S_mo_486745.F (Q (ρ s)) - OMA.S_mo_486745.F (Q π))) (Set.Ici 0) s := by
    intro s hs
    have h1 := (hρ s hs).sub_const (OMA.S_mo_486745.F π)
    have h2 := ((Real.hasDerivAt_exp s).hasDerivWithinAt (s := Set.Ici 0)).smul h1
    refine h2.congr_deriv ?_
    rw [hπ, ← smul_add]
    congr 1
    simp only [hG]
    abel
  have hcont : ContinuousOn g (Set.Icc 0 t) := fun x hx =>
    ((hderiv x hx.1).continuousWithinAt).mono Set.Icc_subset_Ici_self
  have key := norm_le_gronwallBound_of_norm_deriv_right_le (f := g) (δ := ‖g 0‖) (K := γ)
    (ε := 0) hcont
    (fun x hx => (hderiv x hx.1).mono (Set.Ici_subset_Ici.mpr hx.1)) le_rfl
    (fun x hx => by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x), add_zero]
      have := hQ (ρ x) π
      rw [hπ] at this ⊢
      calc Real.exp x * ‖OMA.S_mo_486745.F (Q (ρ x)) - OMA.S_mo_486745.F π‖
          ≤ Real.exp x * (γ * ‖OMA.S_mo_486745.F (ρ x) - OMA.S_mo_486745.F π‖) :=
            mul_le_mul_of_nonneg_left this (Real.exp_pos x).le
        _ = γ * (Real.exp x * ‖G x - OMA.S_mo_486745.F π‖) := by simp only [hG]; ring)
    t ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0, sub_zero] at key
  simp only [hg, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_zero,
    abs_one, one_mul] at key
  have hexp : Real.exp ((γ - 1) * t) = Real.exp (γ * t) / Real.exp t := by
    rw [← Real.exp_sub]; ring_nf
  rw [hexp, mul_div_assoc', le_div_iff₀ (Real.exp_pos t)]
  simp only [hG] at key
  linarith
