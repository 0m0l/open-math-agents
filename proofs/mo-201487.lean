import OMAStatements.S_mo_201487
import Mathlib

theorem OMA.po_inl (n : ℕ) (i : Fin n) :
    ((OMA.S_mo_201487.parityOrder n) (Sum.inl i)).val = 2 * i.val := rfl
theorem OMA.po_inr (n : ℕ) (i : Fin n) :
    ((OMA.S_mo_201487.parityOrder n) (Sum.inr i)).val = 2 * i.val + 1 := rfl

theorem OMA.ite_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    (if p then (1:ℚ) else 0) = if q then 1 else 0 := by
  by_cases hq : q
  · rw [if_pos hq, if_pos (h.mpr hq)]
  · rw [if_neg hq, if_neg (fun hp => hq (h.mp hp))]

open OMA.S_mo_201487 Matrix in
theorem OMA.gen (n a b : ℕ) :
    let A := bands n a b
    let T := evenBands n a b
    let D := pivot n
    let S := Dᵀ - T * D⁻¹ * T
    let A' := A.submatrix (parityOrder n) (fun i => parityOrder n (Sum.swap i))
    D.det = 1 ∧ A'.det = S.det ∧
      A' = fromBlocks 1 0 (T * D⁻¹) 1 *
        fromBlocks D 0 0 S * fromBlocks 1 (D⁻¹ * T) 0 1 := by
  intro A T D S A'
  have hD : D.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular _ ?_]
    · apply Finset.prod_eq_one
      intro i _
      show (if _ then _ else _) = _
      rw [if_pos (Or.inl rfl)]
    · intro i j hij
      have h2 : i.val < j.val := hij
      show (if _ then _ else _) = _
      rw [if_neg (by omega)]
  have hu : IsUnit D.det := by rw [hD]; exact isUnit_one
  have hA' : A' = fromBlocks D T T Dᵀ := by
    ext (i|i) (j|j) <;>
      simp only [A', A, bands, D, pivot, T, evenBands, atOffset, fromBlocks,
        Matrix.transpose_apply, Matrix.submatrix_apply, Sum.swap_inl, Sum.swap_inr,
        Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, OMA.po_inl, OMA.po_inr] <;>
      (apply OMA.ite_iff; constructor <;> intro h <;> omega)
  have hprod : fromBlocks D T T Dᵀ = fromBlocks 1 0 (T * D⁻¹) 1 *
        fromBlocks D 0 0 S * fromBlocks 1 (D⁻¹ * T) 0 1 := by
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
      Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, S]
    congr 1
    · simp [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu]
    · simp
  refine ⟨hD, ?_, hA'.trans hprod⟩
  rw [hA', hprod, Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, hD]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_201487.main := by
  intro n A T D S A'
  exact OMA.gen 2621440 256 131072
