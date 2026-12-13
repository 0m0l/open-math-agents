import OMAStatements.S_mo_179414
import Mathlib

open OMA.S_mo_179414
open scoped Quaternion

theorem OMA.solution : type_of% @OMA.S_mo_179414.main := by
  intro b c d hbcd
  have hq2 : q b c d * q b c d = -1 := by
    ext
    · rw [Quaternion.re_mul, Quaternion.re_neg, Quaternion.re_one]
      dsimp [q]; nlinarith
    · rw [Quaternion.imI_mul, Quaternion.imI_neg, Quaternion.imI_one]
      dsimp [q]; ring
    · rw [Quaternion.imJ_mul, Quaternion.imJ_neg, Quaternion.imJ_one]
      dsimp [q]; ring
    · rw [Quaternion.imK_mul, Quaternion.imK_neg, Quaternion.imK_one]
      dsimp [q]; ring
  refine ⟨hq2, ?_, ?_, ?_⟩
  · intro z w
    simp only [φ, Complex.mul_re, Complex.mul_im]
    have hcomm : ∀ r : ℝ, (r : Quaternion ℝ) * q b c d = r • q b c d := fun r =>
      Quaternion.coe_mul_eq_smul r (q b c d)
    have hcomm2 : ∀ r : ℝ, q b c d * (r : Quaternion ℝ) = r • q b c d := fun r => by
      ext
      · rw [Quaternion.re_mul, Quaternion.re_smul, Quaternion.re_coe, Quaternion.imI_coe,
          Quaternion.imJ_coe, Quaternion.imK_coe]; dsimp [q]; simp
      · rw [Quaternion.imI_mul, Quaternion.imI_smul, Quaternion.re_coe, Quaternion.imI_coe,
          Quaternion.imJ_coe, Quaternion.imK_coe]; dsimp [q]; simp [mul_comm]
      · rw [Quaternion.imJ_mul, Quaternion.imJ_smul, Quaternion.re_coe, Quaternion.imI_coe,
          Quaternion.imJ_coe, Quaternion.imK_coe]; dsimp [q]; simp [mul_comm]
      · rw [Quaternion.imK_mul, Quaternion.imK_smul, Quaternion.re_coe, Quaternion.imI_coe,
          Quaternion.imJ_coe, Quaternion.imK_coe]; dsimp [q]; simp [mul_comm]
    have hsmul1 : (z.im * w.im) • (1 : Quaternion ℝ) = ((z.im * w.im : ℝ) : Quaternion ℝ) := by
      rw [← Quaternion.coe_mul_eq_smul, mul_one]
    rw [mul_add, add_mul, add_mul, ← Quaternion.coe_mul,
        Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm, hcomm, hcomm2, hq2, smul_smul, smul_smul, smul_smul,
        smul_neg, hsmul1, Quaternion.coe_sub, add_smul,
        mul_comm w.im z.re]
    abel
  · simp [φ, zero_smul]
  · intro z hz
    have hnorm : z.re ^ 2 + z.im ^ 2 = 1 := by
      have h1 : ‖z‖ ^ 2 = 1 := by rw [hz]; norm_num
      rw [Complex.sq_norm, Complex.normSq_apply] at h1
      linarith
    rw [Quaternion.normSq_def', φ, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
      Quaternion.imK_add, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe,
      Quaternion.imK_coe, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
      Quaternion.imK_smul]
    dsimp [q]
    simp only [mul_zero, zero_add, add_zero]
    nlinarith
