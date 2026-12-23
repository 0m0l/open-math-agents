import OMAStatements.S_mo_258975

open OMA.S_mo_258975

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258975.main) := by
  rintro ⟨C, hPoisson, hCohom⟩
  have hExact : cohom 1 2 := by
    refine ⟨fun _ => 0, -(Prod.fst : E → ℝ), contDiff_const, contDiff_fst.neg, ?_⟩
    intro p u v
    simp [area, fderiv_const_apply, fderiv_neg, fderiv_fst]
    ring
  have hOne : (1 : ℝ) ≠ 0 := one_ne_zero
  have hTwo : (2 : ℝ) ≠ 0 := two_ne_zero
  obtain ⟨T, hT⟩ := hCohom 1 2 hOne hTwo hExact
  let x : A := ⟨Prod.fst, contDiff_fst⟩
  let y : A := ⟨Prod.snd, contDiff_snd⟩
  have hProd : prod x y = prod y x :=
    Subtype.ext (funext fun p => mul_comm (x.val p) (y.val p))
  -- The Hochschild coboundary is symmetric in its two arguments.
  have hSymm : (C 1 x y).val 0 - (C 2 x y).val 0 =
      (C 1 y x).val 0 - (C 2 y x).val 0 := by
    rw [hT x y 0, hT y x 0, hProd]
    ring
  have hBracket (c : ℝ) : poisson c x y 0 = 1 / c := by
    simp [poisson, x, y, fderiv_fst, fderiv_snd]
  have h₁ := hPoisson 1 hOne x y 0
  have h₂ := hPoisson 2 hTwo x y 0
  rw [hBracket] at h₁ h₂
  linarith
