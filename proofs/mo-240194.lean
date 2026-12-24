import OMAStatements.S_mo_240194
import Mathlib

-- Problem: mo-240194
-- Upstream: https://mathoverflow.net/questions/240194
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_240194.main := by
  have g0 : Complex.exp (((Real.pi * Real.smoothTransition (2 * 0 - 1 / 2) : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num)]; simp
  have g1 : Complex.exp (((Real.pi * Real.smoothTransition (2 * 1 - 1 / 2) : ℝ) : ℂ) * Complex.I) = -1 := by
    rw [Real.smoothTransition.one_of_one_le (by norm_num)]; simp
  refine ⟨fun x => Complex.exp (((Real.pi * Real.smoothTransition (2 * x - 1 / 2) : ℝ) : ℂ) * Complex.I),
    -1, 1, 1, ?_, ?_, ⟨1 / 4, by norm_num, by norm_num, ?_, ?_⟩, by simp, by simp, by simp, ?_, ?_, ?_⟩
  · have h : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => Real.pi * Real.smoothTransition (2 * x - 1 / 2)) :=
      contDiff_const.mul (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const))
    exact ((Complex.ofRealCLM.contDiff.comp h).mul contDiff_const).cexp
  · intro x
    exact Complex.norm_exp_ofReal_mul_I _
  · intro x hx
    have := hx.2
    beta_reduce
    rw [g0, Real.smoothTransition.zero_of_nonpos (by linarith)]; simp
  · intro x hx
    have := hx.1
    beta_reduce
    rw [g1, Real.smoothTransition.one_of_one_le (by linarith)]; simp
  · rintro ⟨a, b⟩
    simp only [OMA.S_mo_240194.graphProjection, OMA.S_mo_240194.cauchyData, Set.mem_ofPred_eq,
      Prod.mk.injEq, star_one, one_mul]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun _ => a, contDiff_const, ?_, rfl, ?_⟩
      · intro x _
        simp [OMA.S_mo_240194.intervalDirac]
      · exact h1.symm.trans h2
    · rintro ⟨f, hf, hd, h0, h1⟩
      have key := constant_of_has_deriv_right_zero (f := f) (a := 0) (b := 1)
        hf.continuous.continuousOn (fun x hx => by
          have h := hd x ⟨hx.1, hx.2.le⟩
          have h' : deriv f x = 0 := by
            simpa [OMA.S_mo_240194.intervalDirac] using h
          have hh := (hf.differentiable (by simp) x).hasDerivAt
          rw [h'] at hh
          exact hh.hasDerivWithinAt) 1 (by simp)
      have hab : b = a := by rw [← h0, ← h1, key]
      subst hab
      constructor <;> ring
  · rintro ⟨a, b⟩
    simp only [OMA.S_mo_240194.graphProjection, OMA.S_mo_240194.boundaryAction]
    rw [g0, g1]
    simp only [star_one, star_neg, Prod.mk.injEq]
    constructor <;> ring
  · simp [OMA.S_mo_240194.tripleIndex, Complex.arg_neg_one, Real.pi_ne_zero]
