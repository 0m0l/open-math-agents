import OMAStatements.S_mo_486673
import Mathlib

namespace OMA.P486673
open Matrix

theorem lap_psd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : OMA.S_mo_486673.Laplacian A) :
    A.PosSemidef := by
  obtain ⟨hs, _, hoff, hrow⟩ := h
  have hsym : ∀ i j, A i j = A j i := fun i j => by
    have := congrFun (congrFun hs j) i
    simpa [Matrix.transpose_apply] using this
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hs
  · intro x
    rw [star_trivial]
    show 0 ≤ ∑ i, x i * ∑ j, A i j * x j
    have h1 : ∑ i, ∑ j, A i j * x i ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [← Finset.sum_mul, hrow i, zero_mul]
    have h3 : ∑ i, ∑ j, A i j * x j ^ 2 = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      rw [← Finset.sum_mul]
      have : ∑ i, A i j = 0 := by
        rw [← hrow j]
        exact Finset.sum_congr rfl (fun i _ => hsym i j)
      rw [this, zero_mul]
    have key : 2 * ∑ i, x i * ∑ j, A i j * x j =
        ∑ i, ∑ j, (-A i j) * (x i - x j) ^ 2 := by
      have e : ∀ i j, (-A i j) * (x i - x j) ^ 2 =
          2 * (x i * (A i j * x j)) - A i j * x i ^ 2 - A i j * x j ^ 2 := by
        intro i j; ring
      simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h3, sub_zero]
    have hnn : 0 ≤ ∑ i, ∑ j, (-A i j) * (x i - x j) ^ 2 := by
      apply Finset.sum_nonneg
      intro i _
      apply Finset.sum_nonneg
      intro j _
      by_cases hij : i = j
      · subst hij; simp
      · exact mul_nonneg (by linarith [hoff i j hij]) (sq_nonneg _)
    linarith

theorem alg1 {R : Type*} [Ring R] (Y Ht H Ci B : R) (hB : B = Y + Y * Ht * Ci * H * Y)
    (key : Ci * (H * Y * Ht) = Ci - 1) : (1 + B * (Ht * H)) * Y = B := by
  calc (1 + B * (Ht * H)) * Y = Y + Y * Ht * H * Y + Y * Ht * (Ci * (H * Y * Ht)) * H * Y := by
        rw [hB]; noncomm_ring
    _ = B := by rw [key, hB]; noncomm_ring

end OMA.P486673

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_486673.main := by
  intro n A hA
  have hApsd := OMA.P486673.lap_psd A hA
  obtain ⟨H, hH⟩ : ∃ H : Matrix (Fin n) (Fin n) ℝ, A = star H * H := by
    open scoped MatrixOrder in
    exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hApsd.nonneg
  have hHt : star H = H.transpose := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hHt] at hH
  refine ⟨H, hH.symm, ?_⟩
  intro m X
  simp only
  obtain ⟨B, hBdef⟩ : ∃ B, B = X.transpose * X := ⟨_, rfl⟩
  rw [← hBdef]
  have hBpsd : B.PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self X
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    rw [hBdef]; exact this
  have hBs : B.transpose = B := by
    rw [hBdef, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hAs : A.transpose = A := by
    rw [hH, Matrix.transpose_mul, Matrix.transpose_transpose]
  obtain ⟨K, hK⟩ : ∃ K, K = H * B * H.transpose := ⟨_, rfl⟩
  have hKpsd : K.PosSemidef := by
    have := hBpsd.mul_mul_conjTranspose_same H
    rw [hK]
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  obtain ⟨E, hE⟩ : ∃ E : Matrix (Fin n) (Fin n) ℝ, E = 1 + K := ⟨_, rfl⟩
  have hEpd : E.PosDef := hE ▸ Matrix.PosDef.one.add_posSemidef hKpsd
  have hEu : IsUnit E.det := (Matrix.isUnit_iff_isUnit_det E).mp hEpd.isUnit
  obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin n) (Fin n) ℝ, D = 1 + B * A := ⟨_, rfl⟩
  have hDdet : D.det = E.det := by
    rw [hD, hE, hK, hH, ← Matrix.mul_assoc, Matrix.det_one_add_mul_comm, ← Matrix.mul_assoc]
  have hDu : IsUnit D.det := hDdet ▸ hEu
  rw [← hD]
  -- push-through
  have hpush : D⁻¹ * (B * H.transpose) = (B * H.transpose) * E⁻¹ := by
    have h0 : D * (B * H.transpose) = (B * H.transpose) * E := by
      rw [hD, hE, hK, hH]; noncomm_ring
    calc D⁻¹ * (B * H.transpose) = D⁻¹ * (B * H.transpose) * (E * E⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hEu, Matrix.mul_one]
      _ = D⁻¹ * ((B * H.transpose) * E) * E⁻¹ := by simp only [Matrix.mul_assoc]
      _ = D⁻¹ * (D * (B * H.transpose)) * E⁻¹ := by rw [h0]
      _ = (D⁻¹ * D) * (B * H.transpose) * E⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (B * H.transpose) * E⁻¹ := by rw [Matrix.nonsing_inv_mul _ hDu, Matrix.one_mul]
  constructor
  · intro hdiag
    refine ⟨D⁻¹ * B, ?_, ?_, hdiag, ?_⟩
    · -- PSD
      have hDt : D.transpose = 1 + A * B := by
        rw [hD, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul, hAs, hBs]
      have hFu : IsUnit (1 + A * B).det := by
        rw [← hDt, Matrix.det_transpose]; exact hDu
      have heq : D⁻¹ * B = D⁻¹ * (B + B * A * B) * (D⁻¹).transpose := by
        rw [Matrix.transpose_nonsing_inv, hDt]
        have : B + B * A * B = B * (1 + A * B) := by noncomm_ring
        rw [this, Matrix.mul_assoc D⁻¹, Matrix.mul_assoc B, Matrix.mul_nonsing_inv _ hFu,
          Matrix.mul_one]
      rw [heq]
      have hM : (B + B * A * B).PosSemidef := by
        apply hBpsd.add
        have := hApsd.conjTranspose_mul_mul_same B
        rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hBs] at this
      have := hM.mul_mul_conjTranspose_same D⁻¹
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    · -- 1 - H Y Hᵀ = E⁻¹
      have : 1 - H * (D⁻¹ * B) * H.transpose = E⁻¹ := by
        have e1 : H * (D⁻¹ * B) * H.transpose = K * E⁻¹ := by
          rw [show H * (D⁻¹ * B) * H.transpose = H * (D⁻¹ * (B * H.transpose)) by
            simp only [Matrix.mul_assoc], hpush, hK]
          simp only [Matrix.mul_assoc]
        rw [e1]
        have e2 : K = E - 1 := by rw [hE]; abel
        rw [e2, Matrix.sub_mul, Matrix.mul_nonsing_inv _ hEu, Matrix.one_mul]
        abel
      rw [this]
      exact hEpd.inv
    · -- generate
      unfold OMA.S_mo_486673.generate
      have e1 : 1 - H * (D⁻¹ * B) * H.transpose = E⁻¹ := by
        have e1 : H * (D⁻¹ * B) * H.transpose = K * E⁻¹ := by
          rw [show H * (D⁻¹ * B) * H.transpose = H * (D⁻¹ * (B * H.transpose)) by
            simp only [Matrix.mul_assoc], hpush, hK]
          simp only [Matrix.mul_assoc]
        rw [e1]
        have e2 : K = E - 1 := by rw [hE]; abel
        rw [e2, Matrix.sub_mul, Matrix.mul_nonsing_inv _ hEu, Matrix.one_mul]
        abel
      rw [e1, Matrix.nonsing_inv_nonsing_inv _ hEu]
      have e3 : D⁻¹ * B * H.transpose = B * H.transpose * E⁻¹ := by
        rw [Matrix.mul_assoc, hpush]
      rw [e3]
      have e4 : B * H.transpose * E⁻¹ * E = B * H.transpose := by
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hEu, Matrix.mul_one]
      rw [e4]
      calc D⁻¹ * B + B * H.transpose * H * (D⁻¹ * B)
          = (1 + B * A) * (D⁻¹ * B) := by rw [hH]; noncomm_ring
        _ = B := by
          rw [← hD, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hDu, Matrix.one_mul]
  · rintro ⟨Y, _, hC, hdiag, hgen⟩
    set C := 1 - H * Y * H.transpose with hCdef
    have hCu : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det C).mp hC.isUnit
    have key : C⁻¹ * (H * Y * H.transpose) = C⁻¹ - 1 := by
      have : H * Y * H.transpose = 1 - C := by rw [hCdef]; abel
      rw [this, Matrix.mul_sub, Matrix.nonsing_inv_mul _ hCu, Matrix.mul_one]
    have hB : B = Y + Y * H.transpose * C⁻¹ * H * Y := by
      rw [← hgen]; rfl
    have h1 : D * Y = B := by
      rw [hD, hH]
      exact OMA.P486673.alg1 Y H.transpose H C⁻¹ B hB key
    have hY : D⁻¹ * B = Y := by
      rw [← h1, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hDu, Matrix.one_mul]
    rw [hY]
    exact hdiag

