import OMAStatements.S_mo_207853

theorem OMA.solution : type_of% @OMA.S_mo_207853.main := by
  intro H _ _ d δ hadj
  dsimp only
  have hadj' : ∀ x y : H, inner ℂ (δ x) y = inner ℂ x (d y) := by
    intro x y
    rw [← inner_conj_symm, ← hadj y x, inner_conj_symm]
  have hquad : ∀ x y : H,
      inner ℂ ((d.comp δ + δ.comp d) x) y = inner ℂ (δ x) (δ y) + inner ℂ (d x) (d y) := by
    intro x y
    simp only [LinearMap.add_apply, LinearMap.comp_apply, inner_add_left, hadj, hadj']
  have hre : ∀ x : H, (inner ℂ ((d.comp δ + δ.comp d) x) x).re = ‖δ x‖ ^ 2 + ‖d x‖ ^ 2 := by
    intro x
    rw [hquad x x, Complex.add_re, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      ← map_pow, ← map_pow, Complex.coe_algebraMap, Complex.ofReal_re, Complex.ofReal_re]
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    rw [hquad x y, hadj' x (δ y), hadj x (d y)]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, inner_add_right]
  · intro x
    refine ⟨hre x, ?_⟩
    rw [hre x]
    positivity
  · intro x
    constructor
    · intro hx
      have h0 : ‖δ x‖ ^ 2 + ‖d x‖ ^ 2 = 0 := by
        rw [← hre x, hx, inner_zero_left, Complex.zero_re]
      have h1 : ‖δ x‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖δ x‖, sq_nonneg ‖d x‖]
      have h2 : ‖d x‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖δ x‖, sq_nonneg ‖d x‖]
      exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp h2), norm_eq_zero.mp (sq_eq_zero_iff.mp h1)⟩
    · rintro ⟨hd, hδ⟩
      simp only [LinearMap.add_apply, LinearMap.comp_apply, hd, hδ, map_zero, add_zero]
