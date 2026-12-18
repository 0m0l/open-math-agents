import OMAStatements.S_mo_382521

private lemma norm_eq_norm_zero {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (H : E →ₗ[ℂ] E) (hH : ∀ u v : E, inner ℂ (H u) v = inner ℂ u (H v))
    (ψ : ℝ → E) (hψ : ∀ t : ℝ, HasDerivAt ψ (-Complex.I • H (ψ t)) t) (t : ℝ) :
    ‖ψ t‖ = ‖ψ 0‖ := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun x => inner ℂ (ψ x) (ψ x)) 0 s := by
    intro s
    have h1 := (hψ s).inner (𝕜 := ℂ) (hψ s)
    have hzero : inner ℂ (ψ s) (-Complex.I • H (ψ s)) +
        inner ℂ (-Complex.I • H (ψ s)) (ψ s) = 0 := by
      rw [inner_smul_left, inner_smul_right, hH (ψ s) (ψ s)]
      simp
    rwa [hzero] at h1
  have hconst : inner ℂ (ψ t) (ψ t) = inner ℂ (ψ 0) (ψ 0) :=
    is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
      (fun s => (hderiv s).deriv) t 0
  have hsq : ‖ψ t‖ ^ 2 = ‖ψ 0‖ ^ 2 := by
    have ht := congrArg Complex.re hconst
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using ht
  exact (sq_eq_sq₀ (norm_nonneg (ψ t)) (norm_nonneg (ψ 0))).mp hsq

theorem OMA.solution : type_of% @OMA.S_mo_382521.main := by
  intro E _ _ H hH
  refine ⟨fun ψ hψ t => norm_eq_norm_zero H hH ψ hψ t, ?_⟩
  intro ψ₁ ψ₂ hψ₁ hψ₂ h0 t
  have hdiff : ∀ s : ℝ, HasDerivAt (fun x => ψ₁ x - ψ₂ x)
      (-Complex.I • H (ψ₁ s - ψ₂ s)) s := by
    intro s
    have h := (hψ₁ s).sub (hψ₂ s)
    rw [map_sub, smul_sub]
    exact h
  have hn := norm_eq_norm_zero H hH (fun x => ψ₁ x - ψ₂ x) hdiff t
  have hzero : ‖ψ₁ t - ψ₂ t‖ = 0 := by
    simpa [h0] using hn
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
