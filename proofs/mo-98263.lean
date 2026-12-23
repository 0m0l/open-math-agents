import OMAStatements.S_mo_98263

open MeasureTheory Complex
open scoped FourierTransform

theorem OMA.solution : type_of% @OMA.S_mo_98263.main := by
  intro f hf hd hdi hxf R δ M samples hR hnet hM y
  have nb : ∀ g : ℝ → ℂ, ∀ w, ‖𝓕 g w‖ ≤ ∫ x, ‖g x‖ := fun g w =>
    VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar _ (innerₗ ℝ) g w
  set C := 2 * Real.pi * ∫ x : ℝ, ‖x • f x‖ with hC
  have hderiv := Real.hasDerivAt_fourier hf hxf
  have hbound : ∀ w,
      ‖𝓕 (fun x : ℝ ↦ (-2 * Real.pi * I * x) • f x) w‖ ≤ C := by
    intro w
    refine (nb _ w).trans (le_of_eq ?_)
    rw [hC, ← integral_const_mul]
    congr 1
    ext x
    simp [abs_of_pos Real.pi_pos]
    ring
  rcases le_or_gt |y| R with hy | hy
  · obtain ⟨s, hs, hys⟩ := hnet y hy
    apply le_max_of_le_left
    have lip : ‖𝓕 f y - 𝓕 f s‖ ≤ C * ‖y - s‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun w _ => (hderiv w).hasDerivWithinAt) (fun w _ => hbound w) convex_univ
        (Set.mem_univ _) (Set.mem_univ _)
    have hC0 : 0 ≤ C :=
      mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
    have h1 := norm_sub_norm_le (𝓕 f y) (𝓕 f s)
    have h2 : C * ‖y - s‖ ≤ C * δ :=
      mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact hys) hC0
    have h3 := hM s hs
    linarith
  · apply le_max_of_le_right
    have h := congrFun (Real.fourier_deriv hf hd hdi) y
    have hy0 : 0 < |y| := lt_trans hR hy
    have hn : ‖𝓕 (deriv f) y‖ = 2 * Real.pi * |y| * ‖𝓕 f y‖ := by
      rw [h, norm_smul]
      simp [abs_of_pos Real.pi_pos]
    rw [le_div_iff₀ (by positivity)]
    have h2 := nb (deriv f) y
    calc ‖𝓕 f y‖ * (2 * Real.pi * R) ≤ ‖𝓕 f y‖ * (2 * Real.pi * |y|) := by
          gcongr
      _ = ‖𝓕 (deriv f) y‖ := by rw [hn]; ring
      _ ≤ _ := h2
