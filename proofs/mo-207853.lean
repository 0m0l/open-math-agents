import OMAStatements.S_mo_207853

theorem OMA.solution : type_of% @OMA.S_mo_207853.main := by
  intro H _ _ d δ h lap
  have adj (x y : H) : inner ℂ (δ x) y = inner ℂ x (d y) := by
    rw [← inner_conj_symm, ← h, inner_conj_symm]
  have form (x y : H) :
      inner ℂ (lap x) y = inner ℂ (δ x) (δ y) + inner ℂ (d x) (d y) := by
    change inner ℂ (d (δ x) + δ (d x)) y = _
    rw [inner_add_left, h, adj (d x) y]
  have energy (x : H) :
      (inner ℂ (lap x) x).re = ‖δ x‖ ^ 2 + ‖d x‖ ^ 2 := by
    rw [form, Complex.add_re]
    exact congrArg₂ (· + ·) (norm_sq_eq_re_inner (𝕜 := ℂ) (δ x)).symm
      (norm_sq_eq_re_inner (𝕜 := ℂ) (d x)).symm
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    rw [form]
    change _ = inner ℂ x (d (δ y) + δ (d y))
    rw [inner_add_right, ← adj x (δ y), ← h x (d y)]
  · intro x
    exact ⟨energy x, (energy x).symm ▸ add_nonneg (sq_nonneg _) (sq_nonneg _)⟩
  · intro x
    constructor
    · intro hx
      have e := (energy x).symm
      rw [hx, inner_zero_left, Complex.zero_re] at e
      have z := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp e
      simpa using z.symm
    · rintro ⟨hd, hδ⟩
      change d (δ x) + δ (d x) = 0
      simp [hd, hδ]
