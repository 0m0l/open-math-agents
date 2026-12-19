import OMAStatements.S_mo_485964
import Mathlib

namespace OMA.P485964

open Matrix OMA.S_mo_485964

/-- Row expansion of the determinant of a sum. -/
theorem det_add_eq {k : ℕ} (M D : Matrix (Fin k) (Fin k) ℝ) :
    (M + D).det = ∑ s : Finset (Fin k),
      (Matrix.of (s.piecewise (fun i => M i) (fun i => D i))).det := by
  change detRowAlternating (fun i => M i + D i) = _
  rw [show (fun i => M i + D i) = (fun i => M i) + (fun i => D i) from rfl,
    AlternatingMap.map_add_univ]
  rfl

theorem prod_ite_card {k : ℕ} (s : Finset (Fin k)) (c : ℝ) :
    ∏ i, (if i ∈ s then (1 : ℝ) else c) = c ^ (k - s.card) := by
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_sdiff,
    Finset.card_univ, Fintype.card_fin, Finset.inter_univ]

/-- Rows outside `s` equal to `c` times identity rows. -/
theorem det_piecewise_smul {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) (s : Finset (Fin k))
    (D : Matrix (Fin k) (Fin k) ℝ) (hD : ∀ i, i ∉ s → D i = c • (1 : Matrix (Fin k) (Fin k) ℝ) i) :
    (Matrix.of (s.piecewise (fun i => M i) (fun i => D i))).det =
      c ^ (k - s.card) * (M.submatrix ((↑) : s → Fin k) ((↑) : s → Fin k)).det := by
  have h : Matrix.of (s.piecewise (fun i => M i) (fun i => D i)) =
      Matrix.of (fun i j => (if i ∈ s then (1 : ℝ) else c) *
        (Matrix.of (s.piecewise M.row (1 : Matrix (Fin k) (Fin k) ℝ).row)) i j) := by
    ext i j
    by_cases hi : i ∈ s
    · simp [Finset.piecewise, hi, Matrix.row]
    · simp [Finset.piecewise, hi, Matrix.row, hD i hi]
  rw [h, det_mul_column, det_piecewise_one_eq_submatrix_det, prod_ite_card]


theorem gram_eq {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (S : Finset (Fin k)) :
    (cols X S)ᵀ * cols X S = (Xᵀ * X).submatrix ((↑) : S → Fin k) ((↑) : S → Fin k) := by
  ext i j
  simp [cols, mul_apply]

theorem bvec_eq {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ) (S : Finset (Fin k)) :
    (cols X S)ᵀ *ᵥ y = fun i : S => (Xᵀ *ᵥ y) i.1 := by
  ext i
  simp [cols, mulVec, dotProduct]

theorem inv_mulVec_apply {m : Type} [Fintype m] [DecidableEq m] (P : Matrix m m ℝ) (v : m → ℝ)
    (i : m) : (P⁻¹ *ᵥ v) i = (P.det)⁻¹ * (P.updateCol i v).det := by
  rw [inv_def, smul_mulVec, ← cramer_eq_adjugate_mulVec, Pi.smul_apply, cramer_apply,
    Ring.inverse_eq_inv', smul_eq_mul]

theorem det_upd_zero {n : ℕ} {m : Type} [Fintype m] [DecidableEq m] (Z : Matrix (Fin n) m ℝ)
    (y : Fin n → ℝ) (j : m) (h : (Zᵀ * Z).det = 0) :
    ((Zᵀ * Z).updateCol j (Zᵀ *ᵥ y)).det = 0 := by
  obtain ⟨v, hv, hZ⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hZv : Z *ᵥ v = 0 := by
    have h1 : v ⬝ᵥ ((Zᵀ * Z) *ᵥ v) = (Z *ᵥ v) ⬝ᵥ (Z *ᵥ v) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [hZ, dotProduct_zero] at h1
    exact dotProduct_self_eq_zero.mp h1.symm
  rw [← mul_updateCol, ← det_transpose]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v, hv, ?_⟩
  rw [transpose_mul, transpose_transpose, ← mulVec_mulVec, hZv, mulVec_zero]

theorem det_A_eq {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (lam : ℝ) :
    (Xᵀ * X + lam • (1 : Matrix (Fin k) (Fin k) ℝ)).det =
      ∑ S : Finset (Fin k), lam ^ (k - S.card) * ((cols X S)ᵀ * cols X S).det := by
  rw [det_add_eq]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [det_piecewise_smul (Xᵀ * X) lam S (lam • 1) (fun i _ => rfl), gram_eq]

theorem det_upd_eq {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℝ) (y : Fin n → ℝ) (lam : ℝ) (j : Fin k) :
    ((Xᵀ * X + lam • (1 : Matrix (Fin k) (Fin k) ℝ)).updateCol j (Xᵀ *ᵥ y)).det =
      ∑ S : Finset (Fin k), if h : j ∈ S then lam ^ (k - S.card) *
        (((cols X S)ᵀ * cols X S).updateCol ⟨j, h⟩ ((cols X S)ᵀ *ᵥ y)).det else 0 := by
  have hsplit : (Xᵀ * X + lam • (1 : Matrix (Fin k) (Fin k) ℝ)).updateCol j (Xᵀ *ᵥ y) =
      (Xᵀ * X).updateCol j (Xᵀ *ᵥ y) +
        (lam • (1 : Matrix (Fin k) (Fin k) ℝ)).updateCol j 0 := by
    ext a c
    by_cases hc : c = j
    · subst hc
      simp
    · simp [updateCol_apply, hc]
  rw [hsplit, det_add_eq]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  by_cases hj : j ∈ S
  · rw [dif_pos hj, det_piecewise_smul _ lam S _ ?_]
    · congr 2
      ext a c
      by_cases hc : (c : Fin k) = j
      · have : c = ⟨j, hj⟩ := Subtype.ext hc
        subst this
        simp [bvec_eq]
      · have : c ≠ ⟨j, hj⟩ := fun e => hc (congrArg Subtype.val e)
        simp [updateCol_apply, hc, this, gram_eq]
    · intro i hi
      have hij : i ≠ j := fun e => hi (e ▸ hj)
      ext c
      by_cases hc : c = j
      · subst hc
        simp [Matrix.one_apply, hij]
      · simp [updateCol_apply, hc]
  · rw [dif_neg hj]
    apply det_eq_zero_of_row_eq_zero j
    intro c
    simp [Finset.piecewise, hj, updateCol_apply, Matrix.one_apply]
    intro h1 h2
    exact absurd h2.symm h1

end OMA.P485964

open Matrix OMA.P485964 OMA.S_mo_485964 in
theorem OMA.solution : type_of% @OMA.S_mo_485964.main := by
  intro n k X y lam hlam
  have hA : (Xᵀ * X + lam • (1 : Matrix (Fin k) (Fin k) ℝ)).PosDef := by
    have h1 : (Xᵀ * X).PosSemidef := by
      have := posSemidef_conjTranspose_mul_self X
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    rw [add_comm]
    exact Matrix.PosDef.add_posSemidef (Matrix.PosDef.smul Matrix.PosDef.one hlam) h1
  have hdet := hA.det_pos
  refine ⟨fun S => ?_, ?_, ?_⟩
  · unfold weight
    have h1 : ((cols X S)ᵀ * cols X S).PosSemidef := by
      have := posSemidef_conjTranspose_mul_self (cols X S)
      rwa [conjTranspose_eq_transpose_of_trivial] at this
    have := h1.det_nonneg
    positivity
  · unfold weight
    rw [← Finset.sum_div, ← det_A_eq]
    exact div_self hdet.ne'
  · ext j
    unfold ridge
    rw [inv_mulVec_apply, det_upd_eq, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, subsetOLS]
    by_cases hj : j ∈ S
    · rw [dif_pos hj, dif_pos hj]
      unfold ols weight
      rw [inv_mulVec_apply]
      by_cases hg : ((cols X S)ᵀ * cols X S).det = 0
      · rw [det_upd_zero _ _ _ hg, hg]
        simp
      · field_simp
    · rw [dif_neg hj, dif_neg hj]
      simp
