import OMAStatements.S_arxiv_1804_08475

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_08475.main := by
  intro Γ G Y _ _ σ μ l hcompat c a hcomm
  -- key commutation
  have hX : ∀ s t g, Commute (μ s * a t * (μ s)⁻¹) (l g) := by
    intro s t g
    have h1 : σ s ((σ s)⁻¹ g) = g := by
      show ((σ s) * (σ s)⁻¹) g = g
      rw [mul_inv_cancel]; rfl
    have h2 : l g = μ s * l ((σ s)⁻¹ g) * (μ s)⁻¹ := by
      have := hcompat s ((σ s)⁻¹ g)
      rw [h1] at this
      rw [this]; group
    rw [h2]
    have := hcomm t ((σ s)⁻¹ g)
    unfold Commute SemiconjBy at *
    calc μ s * a t * (μ s)⁻¹ * (μ s * l ((σ s)⁻¹ g) * (μ s)⁻¹)
        = μ s * (a t * l ((σ s)⁻¹ g)) * (μ s)⁻¹ := by group
      _ = μ s * (l ((σ s)⁻¹ g) * a t) * (μ s)⁻¹ := by rw [this]
      _ = _ := by group
  have key : ∀ s t, (a s * l (c s) * μ s) * (a t * l (c t) * μ t)
      = (a s * (μ s * a t * (μ s)⁻¹) * l (c s) * l (σ s (c t))) * μ (s * t) := by
    intro s t
    have e1 : μ s * a t = (μ s * a t * (μ s)⁻¹) * μ s := by group
    have e2 := hcompat s (c t)
    have e3 := (hX s t (c s)).eq
    rw [map_mul]
    calc (a s * l (c s) * μ s) * (a t * l (c t) * μ t)
        = a s * l (c s) * (μ s * a t) * l (c t) * μ t := by simp only [mul_assoc]
      _ = a s * l (c s) * (μ s * a t * (μ s)⁻¹) * (μ s * l (c t)) * μ t := by
          group
      _ = a s * (l (c s) * (μ s * a t * (μ s)⁻¹)) * l (σ s (c t)) * μ s * μ t := by
          rw [e2]; simp only [mul_assoc]
      _ = _ := by rw [← e3]; simp only [mul_assoc]
  have target : ∀ s t, a s * (μ s * a t * (μ s)⁻¹) *
        l (c s * σ s (c t) * (c (s * t))⁻¹) * (a (s * t))⁻¹
      = (a s * (μ s * a t * (μ s)⁻¹) * l (c s) * l (σ s (c t))) *
        (a (s * t) * l (c (s * t)))⁻¹ := by
    intro s t
    simp only [map_mul, map_inv, mul_inv_rev, mul_assoc]
  constructor
  · rintro ⟨μ₀, hμ₀⟩ s t
    have h := map_mul μ₀ s t
    rw [hμ₀, hμ₀, hμ₀, key] at h
    rw [target, mul_inv_eq_one]
    have h' := mul_right_cancel h
    rw [h', mul_assoc]
  · intro H
    refine ⟨MonoidHom.mk' (fun s => a s * l (c s) * μ s) ?_, fun s => rfl⟩
    intro s t
    rw [key]
    have := H s t
    rw [target, mul_inv_eq_one] at this
    rw [this, mul_assoc]
