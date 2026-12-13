import OMAStatements.S_mo_363035

/-!
Disproof for MathOverflow 363035 (answer by the MO community: “On `ℂ`, try `ω = sin(|z|²) dz`”).
On `E = ℂ`, the smooth `1`-form `form z = sin(‖z‖²) dz` is bounded, while
`dω(r; 1, i) = 2 r cos(r²) i` for real `r`, which is unbounded along `r = √(2πn)`.
-/

open scoped ContDiff RealInnerProductSpace

namespace OMA.P363035

/-- The real `1`-form `dz` on `ℂ`. -/
noncomputable def dz : ℂ [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1) (ContinuousLinearMap.id ℝ ℂ)

/-- The form `form = sin(‖z‖²) dz`. -/
noncomputable def form (z : ℂ) : ℂ [⋀^Fin 1]→L[ℝ] ℂ := Real.sin (‖z‖ ^ 2) • dz

theorem form_smooth : ContDiff ℝ ∞ form :=
  (Real.contDiff_sin.comp (contDiff_norm_sq ℝ)).smul contDiff_const

theorem form_bdd (x : ℂ) : ‖form x‖ ≤ ‖dz‖ := by
  unfold form
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)

theorem hasFDerivAt_coef (x c : ℂ) :
    HasFDerivAt (fun z : ℂ => Real.sin (‖z‖ ^ 2) • c)
      ((Real.cos (‖x‖ ^ 2) • (2 • innerSL ℝ x)).smulRight c) x :=
  ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sin).smul_const c

theorem form_apply (z : ℂ) (w : Fin 1 → ℂ) : form z w = Real.sin (‖z‖ ^ 2) • w 0 := by
  simp [form, dz]

theorem extDeriv_real (r : ℝ) :
    extDeriv form (r : ℂ) ![1, Complex.I] = ((Real.cos (r ^ 2) * (2 * r) : ℝ) : ℂ) * Complex.I := by
  have hd : DifferentiableAt ℝ form (r : ℂ) :=
    (form_smooth.differentiable (by simp)).differentiableAt
  rw [extDeriv_apply hd, Fin.sum_univ_two]
  simp only [form_apply]
  rw [(hasFDerivAt_coef _ _).fderiv, (hasFDerivAt_coef _ _).fderiv]
  simp [Fin.removeNth_apply, Complex.inner, Complex.norm_real, sq_abs]

end OMA.P363035

open OMA.P363035 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363035.main) := by
  intro h
  obtain ⟨C, hC⟩ := h ℂ 1 form form_smooth ⟨‖dz‖, form_bdd⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2)
  set r := Real.sqrt (2 * Real.pi * n) with hrdef
  have hr2 : r ^ 2 = 2 * Real.pi * n := Real.sq_sqrt (by positivity)
  have hcos : Real.cos (r ^ 2) = 1 := by
    rw [hr2, show 2 * Real.pi * n = n * (2 * Real.pi) by ring]
    exact Real.cos_nat_mul_two_pi n
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr : |C| < r := by
    rw [hrdef, Real.lt_sqrt (abs_nonneg _), sq_abs]
    have : (n : ℝ) ≤ 2 * Real.pi * n := by nlinarith [Real.pi_gt_three, (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    linarith
  have key := (extDeriv form (r : ℂ)).le_opNorm ![1, Complex.I]
  rw [extDeriv_real, hcos] at key
  simp [Fin.prod_univ_two, abs_of_nonneg hr0] at key
  have := hC r
  linarith [le_abs_self C]
