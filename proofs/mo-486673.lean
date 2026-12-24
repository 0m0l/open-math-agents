import OMAStatements.S_mo_486673
import Mathlib

open Matrix

namespace P486

lemma ct {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ) : Mᴴ = Mᵀ :=
  conjTranspose_eq_transpose_of_trivial M

lemma lap_psd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : OMA.S_mo_486673.Laplacian A) :
    A.PosSemidef := by
  obtain ⟨hs, -, hoff, hrow⟩ := hA
  have hsym : ∀ i j, A i j = A j i := fun i j => by
    have := congrFun (congrFun hs j) i
    simpa [transpose_apply] using this
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [IsHermitian, ct]; exact hs
  · simp only [star_trivial, dotProduct, mulVec]
    have h1 : ∑ i, ∑ j, A i j * x i ^ 2 = 0 := by
      apply Finset.sum_eq_zero; intro i _
      rw [← Finset.sum_mul, hrow i, zero_mul]
    have h2 : ∑ i, ∑ j, A i j * x j ^ 2 = 0 := by
      rw [Finset.sum_comm]; apply Finset.sum_eq_zero; intro j _
      simp_rw [hsym _ j]; rw [← Finset.sum_mul, hrow j, zero_mul]
    have h3 : ∑ i, ∑ j, A i j * (x i - x j) ^ 2 ≤ 0 := by
      apply Finset.sum_nonpos; intro i _; apply Finset.sum_nonpos; intro j _
      by_cases hij : i = j
      · subst hij; simp
      · exact mul_nonpos_of_nonpos_of_nonneg (hoff i j hij) (sq_nonneg _)
    have h4 : ∑ i, ∑ j, A i j * (x i - x j) ^ 2 =
        ∑ i, ∑ j, A i j * x i ^ 2 + ∑ i, ∑ j, A i j * x j ^ 2
          - 2 * ∑ i, x i * ∑ j, A i j * x j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    linarith

lemma qf_zero {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosSemidef) (w : Fin n → ℝ)
    (h : w ⬝ᵥ (B *ᵥ w) = 0) : B *ᵥ w = 0 := by
  have := (hB.dotProduct_mulVec_zero_iff w).1 (by simpa [star_trivial] using h)
  exact this

lemma qf_nonneg {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosSemidef) (w : Fin n → ℝ) :
    0 ≤ w ⬝ᵥ (B *ᵥ w) := by simpa [star_trivial] using hB.dotProduct_mulVec_nonneg w

lemma unit_of {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    IsUnit (1 + B * A).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hBv⟩ := (exists_mulVec_eq_zero_iff).2 hdet
  set w := A *ᵥ v with hw
  have hv' : v = -(B *ᵥ w) := by
    rw [add_mulVec, one_mulVec, ← mulVec_mulVec] at hBv
    exact eq_neg_of_add_eq_zero_left hBv
  have e1 : v ⬝ᵥ (A *ᵥ v) = -(w ⬝ᵥ (B *ᵥ w)) := by
    rw [← hw]; conv_lhs => rw [hv']
    rw [neg_dotProduct, dotProduct_comm]
  have p1 := qf_nonneg hA v
  have p2 := qf_nonneg hB w
  have z : w ⬝ᵥ (B *ᵥ w) = 0 := by linarith
  have := qf_zero hB w z
  apply hv; rw [hv', this, neg_zero]


lemma core {n : ℕ} {A B H : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hAH : Hᵀ * H = A) :
    OMA.S_mo_486673.diagonalMax ((1 + B * A)⁻¹ * B) ↔
      ∃ Y : Matrix (Fin n) (Fin n) ℝ, Y.PosSemidef ∧ (1 - H * Y * H.transpose).PosDef ∧
        OMA.S_mo_486673.diagonalMax Y ∧ OMA.S_mo_486673.generate H Y = B := by
  have hu1 := unit_of hA hB
  have hu2 := unit_of hB hA
  have hAs : Aᵀ = A := by have := hA.1; rwa [IsHermitian, ct] at this
  have hBs : Bᵀ = B := by have := hB.1; rwa [IsHermitian, ct] at this
  constructor
  · intro hd
    set Y := (1 + B * A)⁻¹ * B with hY
    have F1 : (1 + B * A) * Y = B := mul_nonsing_inv_cancel_left _ _ hu1
    have F2 : Y * (1 + A * B) = B := by
      have : B * (1 + A * B) = (1 + B * A) * B := by noncomm_ring
      rw [hY, Matrix.mul_assoc, this, nonsing_inv_mul_cancel_left _ _ hu1]
    have F2' : Y + Y * A * B = B := by
      calc Y + Y * A * B = Y * (1 + A * B) := by noncomm_ring
        _ = B := F2
    have F1' : Y + B * A * Y = B := by
      calc Y + B * A * Y = (1 + B * A) * Y := by noncomm_ring
        _ = B := F1
    have F3 : Y = B * (1 + A * B)⁻¹ := by
      have : Y * (1 + A * B) * (1 + A * B)⁻¹ = Y := by
        rw [Matrix.mul_assoc, mul_nonsing_inv _ hu2, Matrix.mul_one]
      rw [F2] at this; exact this.symm
    have hYs : Yᵀ = Y := by
      conv_lhs => rw [hY]
      rw [transpose_mul, transpose_nonsing_inv, transpose_add, transpose_mul, hAs, hBs,
        transpose_one, F3]
    have hYpsd : Y.PosSemidef := by
      refine PosSemidef.of_dotProduct_mulVec_nonneg (by rw [IsHermitian, ct]; exact hYs) fun x => ?_
      rw [star_trivial]
      set z := (1 + A * B)⁻¹ *ᵥ x
      have hx : x = (1 + A * B) *ᵥ z := by
        rw [mulVec_mulVec, mul_nonsing_inv _ hu2, one_mulVec]
      have hYx : Y *ᵥ x = B *ᵥ z := by rw [hx, mulVec_mulVec, F2]
      rw [hYx, hx, add_mulVec, one_mulVec, add_dotProduct, ← mulVec_mulVec,
        dotProduct_comm (A *ᵥ (B *ᵥ z))]
      exact add_nonneg (qf_nonneg hB z) (qf_nonneg hA _)
    set T := 1 + H * B * Hᵀ with hT
    have hST : (1 - H * Y * Hᵀ) * T = 1 := by
      calc (1 - H * Y * Hᵀ) * T = 1 + H * (B - (Y + Y * (Hᵀ * H) * B)) * Hᵀ := by
            rw [hT]; noncomm_ring
        _ = 1 := by rw [hAH, F2']; simp
    have hTpd : T.PosDef := by
      have h1 : (H * B * Hᵀ).PosSemidef := by
        have := hB.mul_mul_conjTranspose_same H
        rwa [ct] at this
      have h2 : (1 : Matrix (Fin n) (Fin n) ℝ).PosDef := PosDef.one
      exact h2.add_posSemidef h1
    have hSinv : (1 - H * Y * Hᵀ)⁻¹ = T := inv_eq_right_inv hST
    have hTinv : T⁻¹ = 1 - H * Y * Hᵀ := inv_eq_left_inv hST
    refine ⟨Y, hYpsd, ?_, hd, ?_⟩
    · rw [← hTinv]; exact hTpd.inv
    · unfold OMA.S_mo_486673.generate
      rw [hSinv, hT]
      calc Y + Y * Hᵀ * (1 + H * B * Hᵀ) * H * Y
          = Y + Y * (Hᵀ * H) * (Y + B * (Hᵀ * H) * Y) := by noncomm_ring
        _ = B := by rw [hAH, F1']; exact F2'
  · rintro ⟨Y, -, hS, hd, hgen⟩
    unfold OMA.S_mo_486673.generate at hgen
    set Si := (1 - H * Y * Hᵀ)⁻¹ with hSi
    have hdet : IsUnit (1 - H * Y * Hᵀ).det := isUnit_iff_ne_zero.2 hS.det_pos.ne'
    have e0 : Si * (1 - H * Y * Hᵀ) = 1 := nonsing_inv_mul _ hdet
    have e : Si * (H * Y * Hᵀ) = Si - 1 := by
      rw [eq_sub_iff_add_eq, ← e0]; noncomm_ring
    have key : (1 + B * A) * Y = B := by
      calc (1 + B * A) * Y = Y + Y * Hᵀ * H * Y + Y * Hᵀ * (Si * (H * Y * Hᵀ)) * H * Y := by
            rw [← hgen, ← hAH]; noncomm_ring
        _ = Y + Y * Hᵀ * Si * H * Y := by rw [e]; noncomm_ring
        _ = B := hgen
    have : (1 + B * A)⁻¹ * B = Y := by
      calc (1 + B * A)⁻¹ * B = (1 + B * A)⁻¹ * ((1 + B * A) * Y) := by rw [key]
        _ = Y := nonsing_inv_mul_cancel_left _ _ hu1
    rw [this]; exact hd

end P486

open scoped MatrixOrder in
theorem OMA.solution : type_of% @OMA.S_mo_486673.main := by
  intro n A hA
  have hpsd := P486.lap_psd A hA
  obtain ⟨H, hH⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hpsd.nonneg
  refine ⟨H, ?_, ?_⟩
  · rw [hH, star_eq_conjTranspose, P486.ct]
  · intro m X B
    have hB : B.PosSemidef := by
      have := posSemidef_conjTranspose_mul_self X
      rwa [P486.ct] at this
    exact P486.core hpsd hB (by rw [hH, star_eq_conjTranspose, P486.ct])
