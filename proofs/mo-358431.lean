import OMAStatements.S_mo_358431
import Mathlib

/-! Reduce the Jacobian identity to the algebraic relation on the coordinates. -/
open OMA.S_mo_358431 in
open Real in
theorem OMA.solution : type_of% @OMA.S_mo_358431.main := by
  have d (p q S Q s c g ax : ℝ) (h1 : p ≠ 0) (h2 : q ≠ 0) (h3 : S ≠ 0)
      (h4 : Q ≠ 0) (h5 : s ≠ 0) :
      2 * (p⁻¹ * ax) * (-2 * ((S * Q / q)⁻¹ * (0 * (p / q) + c * (g * (S / 2 * Q / s))))) -
        2 * (p⁻¹ * (S / 2 * Q / s)) * (-2 * ((S * Q / q)⁻¹ * (s * (1 / 2) * (p / q) + c * (g * ax))))
        = 1 := by
    field_simp
    ring

  intro l0 l τ hl0 hl hτ k
  have hk : 0 < k := by
    show 0 < (1 + cosh (l0 / 2)) / 2
    have := cosh_pos (l0 / 2)
    linarith
  have hs : 0 < sinh (l / 2) := sinh_pos_iff.2 (by linarith)
  have hS : 0 < sinh (τ / 2) := sinh_pos_iff.2 (by linarith)
  have hc2 : cosh (l / 2) ^ 2 = sinh (l / 2) ^ 2 + 1 := cosh_sq _
  have hC2 : cosh (τ / 2) ^ 2 = sinh (τ / 2) ^ 2 + 1 := cosh_sq _
  have hcpos : 0 < cosh (l / 2) := cosh_pos _
  have hCpos : 0 < cosh (τ / 2) := cosh_pos _
  set s := sinh (l / 2) with hsdef
  set c := cosh (l / 2) with hcdef
  set S := sinh (τ / 2) with hSdef
  set C := cosh (τ / 2) with hCdef
  have hQpos : 0 < sqrt (s ^ 2 + k) := sqrt_pos.2 (by positivity)
  have hQ2 : sqrt (s ^ 2 + k) ^ 2 = s ^ 2 + k := sq_sqrt (by positivity)
  set Q := sqrt (s ^ 2 + k) with hQdef
  have ha : lengthArgument k l τ = C * Q / s := rfl
  set a := lengthArgument k l τ with hadef
  have hu : a ^ 2 - 1 = (S ^ 2 * s ^ 2 + C ^ 2 * k) / s ^ 2 := by
    rw [ha]
    field_simp
    rw [hQ2, hC2]
    ring
  have hupos : 0 < a ^ 2 - 1 := by rw [hu]; positivity
  have hapos : 0 < a := by rw [ha]; positivity
  have ha1 : 1 < a := by nlinarith
  set u := a ^ 2 - 1 with hudef
  have hsu : 0 < sqrt u := sqrt_pos.2 hupos
  have hsuk : 0 < sqrt (u + k) := sqrt_pos.2 (by linarith)
  have hg_val : twistScale k a = sqrt u / sqrt (u + k) := rfl
  set b := c * twistScale k a with hbdef
  have hb2 : b ^ 2 - 1 = S ^ 2 * Q ^ 2 / (u + k) := by
    rw [hbdef, hg_val, mul_pow, div_pow, sq_sqrt hupos.le,
      sq_sqrt (by linarith), hQ2]
    have e : u * s ^ 2 = S ^ 2 * s ^ 2 + C ^ 2 * k := by rw [hu]; field_simp
    field_simp
    nlinarith [e, hc2, hC2]
  have hbpos : 0 < b := by rw [hbdef, hg_val]; positivity
  have hb1 : 1 < b := by
    have : 0 < b ^ 2 - 1 := by rw [hb2]; positivity
    nlinarith
  have hsb : sqrt (b ^ 2 - 1) = S * Q / sqrt (u + k) := by
    rw [hb2, sqrt_div' _ (by linarith), sqrt_mul' _ (by positivity),
      sqrt_sq hS.le, sqrt_sq hQpos.le]
  have hAx : DifferentiableAt ℝ (fun x => lengthArgument k x τ) l := by
    unfold lengthArgument
    apply DifferentiableAt.div
    · apply DifferentiableAt.mul (differentiableAt_const _)
      apply DifferentiableAt.sqrt (by fun_prop)
      exact ne_of_gt (by nlinarith [sq_nonneg s])
    · fun_prop
    · exact hs.ne'
  have hAx' := hAx.hasDerivAt
  set ax := deriv (fun x => lengthArgument k x τ) l
  have hAy : HasDerivAt (fun y => lengthArgument k l y) (S / 2 * Q / s) τ := by
    unfold lengthArgument
    have := (((hasDerivAt_cosh (τ / 2)).comp τ ((hasDerivAt_id τ).div_const 2)).mul_const Q).div_const s
    exact this.congr_deriv (by ring)
  have hg : DifferentiableAt ℝ (twistScale k) a := by
    unfold twistScale
    apply DifferentiableAt.div
    · exact DifferentiableAt.sqrt (by fun_prop) hupos.ne'
    · exact DifferentiableAt.sqrt (by fun_prop) (by linarith)
    · exact hsuk.ne'
  have hg' := hg.hasDerivAt
  set g' := deriv (twistScale k) a
  have harcA : HasDerivAt arcosh (√(a ^ 2 - 1))⁻¹ a := hasDerivAt_arcosh (Set.mem_Ioi.2 ha1)
  have harcB : HasDerivAt arcosh (√(b ^ 2 - 1))⁻¹ b := hasDerivAt_arcosh (Set.mem_Ioi.2 hb1)
  have hLx0 := harcA.comp l hAx'
  have hLx : HasDerivAt (fun x => newLength k x τ) (2 * ((√(a ^ 2 - 1))⁻¹ * ax)) l :=
    hLx0.const_mul 2
  have hLy0 := harcA.comp τ hAy
  have hLy : HasDerivAt (fun y => newLength k l y) (2 * ((√(a ^ 2 - 1))⁻¹ * (S / 2 * Q / s))) τ :=
    hLy0.const_mul 2
  have hTx : HasDerivAt (fun x => newTwist k x τ)
      (-2 * ((√(b ^ 2 - 1))⁻¹ * (sinh (l / 2) * (1 / 2) * twistScale k a + c * (g' * ax)))) l := by
    have hin := ((hasDerivAt_cosh (l / 2)).comp l ((hasDerivAt_id l).div_const 2)).mul
      (hg'.comp l hAx')
    exact (harcB.comp l hin).const_mul (-2)
  have hTy : HasDerivAt (fun y => newTwist k l y)
      (-2 * ((√(b ^ 2 - 1))⁻¹ * (0 * twistScale k a + c * (g' * (S / 2 * Q / s))))) τ := by
    have hin := (hasDerivAt_const τ c).mul (hg'.comp τ hAy)
    exact (harcB.comp τ hin).const_mul (-2)
  rw [hLx.deriv, hTy.deriv, hLy.deriv, hTx.deriv, hsb, hg_val]
  exact d _ _ _ _ _ _ _ _ hsu.ne' hsuk.ne' hS.ne' hQpos.ne' hs.ne'
