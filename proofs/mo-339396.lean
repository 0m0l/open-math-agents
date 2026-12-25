import OMAStatements.S_mo_339396

open OMA.S_mo_339396

theorem OMA.solution : type_of% @OMA.S_mo_339396.main := by
  intro H _ _ T _ hnonneg
  have hbound (x : H) : ‖x‖ ≤ ‖T x + x‖ := by
    by_cases hx : x = 0
    · simpa [hx]
    apply (mul_le_mul_iff_right₀ (norm_pos_iff.mpr hx)).mp
    calc
      ‖x‖ * ‖x‖ = (inner ℂ x x).re := (inner_self_eq_norm_mul_norm (𝕜 := ℂ) x).symm
      _ ≤ (inner ℂ x (T x + x)).re := by
        rw [inner_add_right, Complex.add_re]
        exact le_add_of_nonneg_left (hnonneg x)
      _ ≤ ‖x‖ * ‖T x + x‖ := re_inner_le_norm (𝕜 := ℂ) x (T x + x)
  refine ⟨hbound, ?_⟩
  intro x y hxy
  let S : H →ₗ[ℂ] H := T + LinearMap.id
  change S x = S y at hxy
  have hz : S (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  have h := hbound (x - y)
  change ‖x - y‖ ≤ ‖S (x - y)‖ at h
  rw [hz, norm_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
