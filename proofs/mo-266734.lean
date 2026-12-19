import OMAStatements.S_mo_266734

open OMA.S_mo_266734 MvPolynomial

private theorem tilde_zero_dim (P : MvPolynomial (Fin 0) ℂ) (x : Fin 0 → ℝ) :
    tilde P x = ‖eval (fun i => (x i : ℂ)) P‖ := by
  classical
  letI : Unique (Fin 0 → ℕ) := ⟨⟨fun _ => 0⟩, fun a => funext fun i => Fin.elim0 i⟩
  simp [tilde, dAlpha, tsum_fintype, Real.sqrt_sq_eq_abs]

theorem OMA.solution : type_of% @OMA.S_mo_266734.main := by
  intro h
  have h₁ : EqualStrength (1 : MvPolynomial (Fin 0) ℂ) 1 := by
    exact ⟨1, fun x => by simp⟩
  have h₂ : EqualStrength (1 : MvPolynomial (Fin 0) ℂ) (-1) := by
    refine ⟨1, fun x => ?_⟩
    simp [tilde_zero_dim]
  obtain ⟨C, hC⟩ := h 0 0 1 1 1 (-1) h₁ h₂
  have hh := (hC (fun _ => 0)).1
  simp [tensorSum, tilde_zero_dim] at hh
