import OMAStatements.S_mo_373579

open OMA.S_mo_373579
open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373579.main) := by
  intro h
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let p : Unit × Unit := ((), ())
  have hb : b 0 = 1 :=
    b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have hs : swap Unit = 1 := by
    have he : Equiv.prodComm Unit Unit = (1 : Equiv.Perm (Unit × Unit)) := by
      ext x
    rw [swap, he, Matrix.permMatrix_one]
  have hp : swapPower (-1 : ℂ) = -(1 : TensorMatrix Unit) := by
    have hc : ((-1 : ℂ) + (-1)⁻¹) / 2 = -1 := by norm_num
    simp [swapPower, hc]
  have ht : twist (1 : (TensorMatrix Unit)ˣ) = 1 := by simp [twist, hs]
  have hv (t : ℝ) : inverseR (-1) (1 : (TensorMatrix Unit)ˣ) t p p =
      ((if t < 0 then -1 else if 0 < t then -1 else 1 : ℝ) : ℂ) := by
    by_cases hneg : t < 0
    · simp [inverseR, hneg, hp, ht]
    by_cases hpos : 0 < t
    · simp [inverseR, hneg, hpos, hp, ht]
    · simp [inverseR, hneg, hpos, ht]
  have heq := h Unit (-1 : ℂ) (by norm_num) 1 0 p p b b.contDiff b.hasCompactSupport
  have him := congrArg Complex.im heq
  have hreal : (derivativePairing (-1) (1 : (TensorMatrix Unit)ˣ) 0 p p b).im = 0 := by
    unfold derivativePairing
    simp_rw [hv, Complex.real_smul, ← Complex.ofReal_mul]
    rw [integral_complex_ofReal]
    simp
  rw [hreal, hb, one_smul, hs, Matrix.one_apply_eq, mul_one, Complex.log_neg_one] at him
  norm_num [Complex.mul_im] at him
