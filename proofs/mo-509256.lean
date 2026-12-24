import OMAStatements.S_mo_509256

theorem OMA.solution : type_of% @OMA.S_mo_509256.main := by
  intro R hR
  have hRne : R ≠ 0 := ne_of_gt hR
  refine ⟨fun y => Real.sin (y / R), ?_, ?_, ?_⟩
  · intro y
    dsimp only
    have harg : (y + Real.pi * R) / R = y / R + Real.pi := by
      field_simp [hRne]
    rw [harg, Real.sin_add_pi]
  · refine ⟨Real.pi * R / 2, ?_⟩
    dsimp only
    have harg : Real.pi * R / 2 / R = Real.pi / 2 := by
      field_simp [hRne]
    rw [harg, Real.sin_pi_div_two]
    exact one_ne_zero
  · have hdu : deriv (fun y : ℝ => Real.sin (y / R)) = fun y => Real.cos (y / R) / R := by
      funext y
      have h1 : HasDerivAt (fun x : ℝ => x / R) (1 / R) y := (hasDerivAt_id y).div_const R
      have h2 : HasDerivAt (fun x : ℝ => Real.sin (x / R)) (Real.cos (y / R) * (1 / R)) y :=
        h1.sin
      rw [h2.deriv]
      ring
    have hddu : deriv (deriv (fun y : ℝ => Real.sin (y / R))) =
        fun y => -(Real.sin (y / R) / R ^ 2) := by
      rw [hdu]
      funext y
      have h1 : HasDerivAt (fun x : ℝ => x / R) (1 / R) y := (hasDerivAt_id y).div_const R
      have h2 : HasDerivAt (fun x : ℝ => Real.cos (x / R)) (-Real.sin (y / R) * (1 / R)) y :=
        h1.cos
      have h3 : HasDerivAt (fun x : ℝ => Real.cos (x / R) / R)
          ((-Real.sin (y / R) * (1 / R)) / R) y := h2.div_const R
      rw [h3.deriv]
      ring
    intro y hcos
    rw [hddu, hdu, Real.tan_eq_sin_div_cos]
    field_simp [hRne, hcos]
    ring
