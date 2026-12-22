import OMAReductions.R_mo_357028_R1

open MeasureTheory
open OMA.S_mo_357028

private theorem mo357028_partials (p : ℝ × ℝ) :
    fderiv ℝ extremal p (1, 0) =
        -Real.pi * Real.sin (Real.pi * p.1) * Real.sin (Real.pi * p.2) ∧
      fderiv ℝ extremal p (0, 1) =
        Real.pi * Real.cos (Real.pi * p.1) * Real.cos (Real.pi * p.2) := by
  have h₁ := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul Real.pi
  have h₂ := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul Real.pi
  have hc := (Real.hasDerivAt_cos (Real.pi * p.1)).comp_hasFDerivAt p h₁
  have hs := (Real.hasDerivAt_sin (Real.pi * p.2)).comp_hasFDerivAt p h₂
  have h := (hc.mul hs).fderiv
  change fderiv ℝ extremal p = _ at h
  rw [h]
  constructor <;> simp [smul_eq_mul] <;> ring

private theorem mo357028_integral_c :
    (∫ x in (0 : ℝ)..1, Real.cos (Real.pi * x) ^ 2) = 1 / 2 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x ^ 2) Real.pi_ne_zero]
  simp [Real.sin_pi, smul_eq_mul]
  field_simp [Real.pi_ne_zero]

private theorem mo357028_integral_s :
    (∫ x in (0 : ℝ)..1, Real.sin (Real.pi * x) ^ 2) = 1 / 2 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x ^ 2) Real.pi_ne_zero]
  simp [Real.sin_pi, smul_eq_mul]
  field_simp [Real.pi_ne_zero]

/-- The two directional derivatives have the same integrated squared norm. -/
theorem OMA.solution : OMA.R_mo_357028_R1.H3 := by
  let C : ℝ → ℝ := fun x => Real.cos (Real.pi * x) ^ 2
  let S : ℝ → ℝ := fun x => Real.sin (Real.pi * x) ^ 2
  have hC : (∫ x in (0 : ℝ)..1, C x) = 1 / 2 := mo357028_integral_c
  have hS : (∫ x in (0 : ℝ)..1, S x) = 1 / 2 := mo357028_integral_s
  have hnorm : sqNorm extremal = 1 / 4 := by
    have he (x y : ℝ) : extremal (x,y) ^ 2 = C x * S y := by
      simp [extremal, C, S, mul_pow]
    unfold sqNorm
    simp only [he, intervalIntegral.integral_const_mul, hS,
      intervalIntegral.integral_mul_const, hC]
    norm_num
  have henergy : energy extremal = Real.pi ^ 2 / 2 := by
    have he (x y : ℝ) :
        (fderiv ℝ extremal (x,y) (1,0)) ^ 2 + (fderiv ℝ extremal (x,y) (0,1)) ^ 2 =
          Real.pi ^ 2 * (S x * S y + C x * C y) := by
      rw [(mo357028_partials (x,y)).1, (mo357028_partials (x,y)).2]
      dsimp [C, S]
      ring
    have hs : Continuous S := by dsimp [S]; fun_prop
    have hc : Continuous C := by dsimp [C]; fun_prop
    have hinner (x : ℝ) :
        (∫ y in (0 : ℝ)..1, (S x * S y + C x * C y)) = S x * (1 / 2) + C x * (1 / 2) := by
      rw [intervalIntegral.integral_add ((hs.const_mul (S x)).intervalIntegrable 0 1)
        ((hc.const_mul (C x)).intervalIntegrable 0 1)]
      simp only [intervalIntegral.integral_const_mul, hS, hC]
    unfold energy
    simp only [he, intervalIntegral.integral_const_mul, hinner]
    rw [intervalIntegral.integral_add ((hs.mul_const (1 / 2)).intervalIntegrable 0 1)
      ((hc.mul_const (1 / 2)).intervalIntegrable 0 1)]
    simp only [intervalIntegral.integral_mul_const, hS, hC]
    ring
  change sqNorm extremal = 1 / (2 * Real.pi ^ 2) * energy extremal
  rw [hnorm, henergy]
  field_simp [Real.pi_ne_zero] <;> norm_num
