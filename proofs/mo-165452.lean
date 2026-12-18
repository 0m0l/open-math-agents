import OMAStatements.S_mo_165452

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
For positive `f = ‖F‖`, extend `F/f` by the identity on the orthogonal
complement of the range of `P`. The resulting operator has norm at most
one. After compression by `S`, the perturbed matrix is a convex
combination of this contraction and the original matrix.
-/

open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace OMA.Mo165452

private abbrev q0 (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable abbrev q1 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    q0 n →L[ℝ] q0 m :=
  (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A

private theorem q2 {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) :
    q1 (A * B) = (q1 A).comp (q1 B) := by
  apply ContinuousLinearMap.ext
  intro x
  exact congr(WithLp.toLp 2 ($(Matrix.toLin'_mul A B) x))

private theorem q3 (n : ℕ) :
    q1 (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  change WithLp.toLp 2 ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) = x
  rw [Matrix.one_mulVec]

private theorem q4 {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    q1 (A + B) = q1 A + q1 B :=
  map_add (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A B

private theorem q5 {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    q1 (A - B) = q1 A - q1 B :=
  map_sub (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A B

private theorem q6 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    q1 Aᵀ = (q1 A).adjoint := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  change A.conjTranspose.toEuclideanLin.toContinuousLinearMap =
    A.toEuclideanLin.toContinuousLinearMap.adjoint
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_toContinuousLinearMap]

private theorem q7 {m n : ℕ} (P : Matrix (Fin n) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) (hP : Pᵀ * P = 1) (hB : ‖B‖ ≤ 1) :
    ‖1 - P * Pᵀ + P * B * Pᵀ‖ ≤ 1 := by
  let p := q1 P
  let b := q1 B
  have hcomp : p.adjoint.comp p = 1 := by
    rw [← q6, ← q2, hP, q3]
  have hleft (y : q0 m) : p.adjoint (p y) = y :=
    DFunLike.congr_fun hcomp y
  have hp (y : q0 m) : ‖p y‖ = ‖y‖ :=
    (p.norm_map_iff_adjoint_comp_self.mpr hcomp) y
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  let y := p.adjoint x
  let z := x - p y
  have hz : p.adjoint z = 0 := by simp [z, y, hleft]
  have orth (u : q0 m) : inner ℝ (p u) z = 0 := by
    rw [← p.adjoint_inner_right, hz, inner_zero_right]
  have hx : p y + z = x := by dsimp [z]; abel
  have hact : q1 (1 - P * Pᵀ + P * B * Pᵀ) x = p (b y) + z := by
    simp only [q4, q5, q2, q3, q6,
      add_apply, sub_apply,
      one_apply_eq_self, ContinuousLinearMap.comp_apply]
    change z + p (b y) = p (b y) + z
    exact add_comm _ _
  have hb : ‖b y‖ ≤ ‖y‖ := by
    calc
      ‖b y‖ ≤ ‖B‖ * ‖y‖ := b.le_opNorm y
      _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hB (norm_nonneg _)
      _ = ‖y‖ := one_mul _
  change ‖q1 (1 - P * Pᵀ + P * B * Pᵀ) x‖ ≤ 1 * ‖x‖
  rw [one_mul, hact]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    ‖p (b y) + z‖ ^ 2 = ‖b y‖ ^ 2 + ‖z‖ ^ 2 := by
      simp only [norm_add_sq_real, orth (b y), hp, mul_zero, add_zero]
    _ ≤ ‖y‖ ^ 2 + ‖z‖ ^ 2 :=
      add_le_add_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hb) _
    _ = ‖x‖ ^ 2 := by
      rw [← hx]
      simp only [norm_add_sq_real, orth y, hp, mul_zero, add_zero]

set_option maxHeartbeats 700000 in
private theorem q8 {n m : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin m) ℝ) (F : Matrix (Fin m) (Fin m) ℝ)
    (hS : ‖S‖ ≤ 1) (hP : Pᵀ * P = 1) (hF : ‖F‖ < 1)
    (hE : ‖Sᵀ * (1 - P * Pᵀ) * S‖ < 1) :
    ‖Sᵀ * (1 - P * (1 - F) * Pᵀ) * S‖ ≤
      ‖Sᵀ * (1 - P * Pᵀ) * S‖ + ‖F‖ * (1 - ‖Sᵀ * (1 - P * Pᵀ) * S‖) ∧
    ‖Sᵀ * (1 - P * (1 - F) * Pᵀ) * S‖ < 1 := by
  let E := Sᵀ * (1 - P * Pᵀ) * S
  let T := Sᵀ * (1 - P * (1 - F) * Pᵀ) * S
  change ‖E‖ < 1 at hE
  change ‖T‖ ≤ ‖E‖ + ‖F‖ * (1 - ‖E‖) ∧ ‖T‖ < 1
  by_cases hz : ‖F‖ = 0
  · have hFzero : F = 0 := norm_eq_zero.mp hz
    have hTE : T = E := by simp [T, E, hFzero]
    simp [hz, hTE, hE]
  have hf : 0 < ‖F‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
  have hInv : 0 ≤ ‖F‖⁻¹ := inv_nonneg.mpr hf.le
  have hOne : 0 ≤ 1 - ‖F‖ := sub_nonneg.mpr hF.le
  let C := 1 - P * Pᵀ + P * (‖F‖⁻¹ • F) * Pᵀ
  have hB : ‖‖F‖⁻¹ • F‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hInv, inv_mul_cancel₀ hz]
  have hC : ‖C‖ ≤ 1 := q7 P _ hP hB
  have hSt : ‖Sᵀ‖ ≤ 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
    exact hS
  have hComp : ‖Sᵀ * C * S‖ ≤ 1 := by
    calc
      ‖Sᵀ * C * S‖ ≤ ‖Sᵀ * C‖ * ‖S‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Sᵀ‖ * ‖C‖) * ‖S‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * 1 : ℝ) * 1 :=
        mul_le_mul (mul_le_mul hSt hC (norm_nonneg _) zero_le_one) hS (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hDecomp : T = (1 - ‖F‖) • E + ‖F‖ • (Sᵀ * C * S) := by
    dsimp [T, E, C]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul,
      mul_inv_cancel₀ hz, one_smul, sub_smul]
    abel
  have hBound : ‖T‖ ≤ ‖E‖ + ‖F‖ * (1 - ‖E‖) := by
    calc
      ‖T‖ ≤ (1 - ‖F‖) * ‖E‖ + ‖F‖ * ‖Sᵀ * C * S‖ := by
        rw [hDecomp]
        simpa only [norm_smul, Real.norm_of_nonneg hOne, Real.norm_of_nonneg hf.le] using
          norm_add_le ((1 - ‖F‖) • E) (‖F‖ • (Sᵀ * C * S))
      _ ≤ (1 - ‖F‖) * ‖E‖ + ‖F‖ * 1 :=
        add_le_add_right (mul_le_mul_of_nonneg_left hComp hf.le) _
      _ = ‖E‖ + ‖F‖ * (1 - ‖E‖) := by ring
  refine ⟨hBound, hBound.trans_lt ?_⟩
  have hGap := mul_pos (sub_pos.mpr hF) (sub_pos.mpr hE)
  nlinarith

end OMA.Mo165452

open scoped Matrix Matrix.Norms.L2Operator in
theorem OMA.solution : type_of% @OMA.S_mo_165452.main := by
  intro n m _ S P F hS hP _ hF
  dsimp only
  exact OMA.Mo165452.q8 S P F hS hP hF
