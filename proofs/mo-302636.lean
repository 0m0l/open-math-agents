import OMAStatements.S_mo_302636
open OMA.S_mo_302636 Complex
theorem OMA.solution : type_of% @OMA.S_mo_302636.main := fun T hT => by
  have hc (y : ℝ) : HasDerivAt (fun z : ℝ => (z : ℂ)) 1 y := by
    simpa [real_smul] using (hasDerivAt_id y).smul_const (1 : ℂ)
  have hx (b : ℂ) (y : ℝ) : HasDerivAt (fun z : ℝ => exp (I * ((z : ℂ) - b))) (I * exp (I * ((y : ℂ) - b))) y :=
    (((hc y).sub_const b).const_mul I).cexp.congr_deriv (by ring)
  have ht (c d : ℂ) (s : ℝ) : HasDerivAt (fun u : ℝ => exp (I * (c - d * (u : ℂ)))) (-I * d * exp (I * (c - d * (s : ℂ)))) s := by
    convert (((hasDerivAt_const s c).sub ((hc s).const_mul d)).const_mul I).cexp using 1
    · ext u; simp
    · simp; ring
  refine ⟨fun x t => ?_, fun x t => ?_, fun x => by simp [f0, f1], fun x => ?_, fun h => ?_⟩
  · simp only [f0]
    rw [show (fun y : ℝ => deriv (fun z : ℝ => exp (I * (↑z - ↑t))) y) = fun y : ℝ => I * exp (I * (↑y - ↑t)) from funext fun y => (hx t y).deriv,
      ((hx t x).const_mul I).deriv, (by simpa using ht x 1 t : HasDerivAt (fun s : ℝ => exp (I * (↑x - ↑s))) _ t).deriv]
    simp [g0, ← mul_assoc]
  · simp only [f1]
    rw [show (fun y : ℝ => deriv (fun z : ℝ => exp (I * (↑z - ↑(1 + 2 * Real.pi / T) * ↑t))) y) = fun y : ℝ => I * exp (I * (↑y - ↑(1 + 2 * Real.pi / T) * ↑t)) from funext fun y => (hx _ y).deriv,
      ((hx _ x).const_mul I).deriv, (ht x ((1 + 2 * Real.pi / T : ℝ) : ℂ) t).deriv]
    simp only [g1]; push_cast; ring_nf; simp [I_sq]; ring
  · have h1 : (((1 + 2 * Real.pi / T : ℝ) : ℂ) * T) = T + 2 * Real.pi := by
      exact_mod_cast (by field_simp [hT.ne'] : (1 + 2 * Real.pi / T) * T = T + 2 * Real.pi)
    simp only [f0, f1, h1]
    rw [show I * (x - (T + 2 * Real.pi)) = I * (x - T) - 2 * Real.pi * I by ring, exp_sub, exp_two_pi_mul_I, div_one]
  · have := congrFun h 0; simp [g0, g1] at this; linarith [div_pos (by positivity : (0 : ℝ) < 2 * Real.pi) hT]
