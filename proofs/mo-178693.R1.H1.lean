import OMAReductions.R_mo_178693_R1

-- Credit: @bigdegenenergy

open OMA.S_mo_178693 (E sphere GeneratesFlow compactified)
open scoped InnerProductSpace

private noncomputable def spin (x : E) : E :=
  WithLp.toLp 2 ![-x 1, x 0, 0]

private noncomputable def turn (t : ℝ) (x : E) : E :=
  WithLp.toLp 2 ![Real.cos t * x 0 - Real.sin t * x 1,
    Real.sin t * x 0 + Real.cos t * x 1, x 2]

private theorem turn_zero (x : E) : turn 0 x = x := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).injective
  funext i
  fin_cases i <;> simp [turn, PiLp.continuousLinearEquiv_apply]

private theorem turn_height (t : ℝ) (x : E) : turn t x 2 = x 2 := by
  simp [turn, PiLp.toLp_apply]

private theorem turn_sphere (t : ℝ) (x : E) (hx : x ∈ sphere) : turn t x ∈ sphere := by
  have hs : ‖turn t x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change (Real.cos t * x 0 - Real.sin t * x 1) ^ 2 +
      (Real.sin t * x 0 + Real.cos t * x 1) ^ 2 + x 2 ^ 2 =
        x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq t
  change x ∈ Metric.sphere 0 1 at hx
  change turn t x ∈ Metric.sphere 0 1
  rw [mem_sphere_zero_iff_norm] at hx ⊢
  rw [hx] at hs
  nlinarith [norm_nonneg (turn t x)]

private theorem compactified_spin (x : E) :
    compactified (-MvPolynomial.X 1) (MvPolynomial.X 0) x = spin x := by
  have h : ⟪x, spin x⟫_ℝ = 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, spin] <;> ring
  simp only [compactified, MvPolynomial.eval_neg, MvPolynomial.eval_X]
  change spin x - ⟪x, spin x⟫_ℝ • x = spin x
  simp [h]

private theorem turn_deriv (a t : ℝ) (x : E) :
    HasDerivAt (fun s => turn (a * s) x) (a • spin (turn (a * t) x)) t := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap
  let c : ℝ → Fin 3 → ℝ := fun s => ![Real.cos (a * s) * x 0 - Real.sin (a * s) * x 1,
    Real.sin (a * s) * x 0 + Real.cos (a * s) * x 1, x 2]
  let v := a • spin (turn (a * t) x)
  change HasDerivAt (fun s => L (c s)) (L v.ofLp) t
  have hc : HasDerivAt c v.ofLp t := by
    apply hasDerivAt_pi.mpr
    intro i
    have hcos := (Real.hasDerivAt_cos (a * t)).comp t (hasDerivAt_const_mul a (x := t))
    have hsin := (Real.hasDerivAt_sin (a * t)).comp t (hasDerivAt_const_mul a (x := t))
    fin_cases i
    · convert ((hcos.mul_const (x 0)).sub (hsin.mul_const (x 1))) using 1
      · funext s
        simp [c]
      · change a * -(Real.sin (a * t) * x 0 + Real.cos (a * t) * x 1) = _
        ring
    · convert ((hsin.mul_const (x 0)).add (hcos.mul_const (x 1))) using 1
      · funext s
        simp [c]
      · change a * (Real.cos (a * t) * x 0 - Real.sin (a * t) * x 1) = _
        ring
    · convert (hasDerivAt_const t (x 2)) using 1
      · funext s
        simp [c]
      · change a * 0 = 0
        exact mul_zero a
  exact L.hasFDerivAt.comp_hasDerivAt t hc

theorem OMA.solution : OMA.R_mo_178693_R1.H1 := by
  intro X f _ hX
  refine ⟨fun t x => turn (f (x 2) * t) x, turn, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨by simp [turn_zero], fun t => ⟨turn_sphere _ x hx, ?_⟩⟩
    rw [hX _ (turn_sphere _ x hx), turn_height]
    exact turn_deriv (f (x 2)) t x
  · intro x hx
    refine ⟨turn_zero x, fun t => ⟨turn_sphere t x hx, ?_⟩⟩
    rw [compactified_spin]
    simpa only [one_mul, one_smul] using turn_deriv 1 t x
  · intros
    rfl
