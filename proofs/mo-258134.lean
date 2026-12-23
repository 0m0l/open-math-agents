import OMAStatements.S_mo_258134

open OMA.S_mo_258134
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_258134.main := by
  intro H _ _ K hK f
  have E (u d : H) : energy f (u + d) - energy f u = ⟪u, d⟫ - ⟪f, d⟫ + ‖d‖ ^ 2 / 2 := by
    simp [energy, norm_add_sq_real, inner_add_right]; ring
  refine ⟨fun u hu => ⟨fun h v hv => ?_, fun h v hv => ?_⟩, fun u hu w hw h1 h2 => ?_⟩
  · linarith [show energy f v - energy f u = _ by simpa using E u (v - u), h v hv, sq_nonneg ‖v - u‖]
  · by_contra! hc
    set d := v - u
    set a := ⟪f, d⟫ - ⟪u, d⟫
    set b := ‖d‖ ^ 2
    set t := min 1 (a / (b + 1))
    have ht : 0 < t := lt_min one_pos (div_pos (by linarith) (by positivity))
    have hm := h (u + t • d) (by
      rw [show u + t • d = (1 - t) • u + t • v by simp only [d]; module]
      exact hK hu hv (by linarith [min_le_left 1 (a / (b + 1))]) ht.le (by ring))
    have he := E u (t • d)
    simp only [inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le, mul_pow] at he
    nlinarith [(le_div_iff₀ (show 0 < b + 1 by positivity)).mp (min_le_right 1 (a / (b + 1))),
      sq_nonneg ‖d‖]
  · have h1 := h1 w hw; have h2 := h2 u hu
    rw [show w - u = -(u - w) by abel, inner_neg_right, inner_neg_right] at h1
    exact sub_eq_zero.mp (norm_eq_zero.mp (by
      nlinarith [norm_nonneg (u - w),
        show ‖u - w‖ ^ 2 = ⟪u, u - w⟫ - ⟪w, u - w⟫ by
          rw [← real_inner_self_eq_norm_sq, inner_sub_left]]))
