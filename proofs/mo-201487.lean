import OMAStatements.S_mo_201487

open Matrix OMA.S_mo_201487

namespace OMA.S_mo_201487_Proof

private lemma pivot_isLowerTriangular (n : ℕ) : (pivot n).IsLowerTriangular := by
  intro i j hij
  have hlt : i.val < j.val := hij
  unfold pivot
  rw [if_neg (by omega)]

private lemma pivot_det (n : ℕ) : (pivot n).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular (pivot n) (pivot_isLowerTriangular n)]
  apply Finset.prod_eq_one
  intro i _
  unfold pivot
  rw [if_pos (Or.inl rfl)]

private lemma submatrix_eq_fromBlocks (n a b : ℕ) :
    (bands n a b).submatrix (parityOrder n) (fun i => parityOrder n (Sum.swap i)) =
      fromBlocks (pivot n) (evenBands n a b) (evenBands n a b) (pivot n)ᵀ := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [submatrix_apply, Sum.swap_inl, parityOrder, Equiv.coe_fn_mk, fromBlocks_apply₁₁,
        bands, pivot]
      exact ite_congr (by unfold atOffset; exact propext ⟨by omega, by omega⟩) (fun _ => rfl) (fun _ => rfl)
    | inr j =>
      simp only [submatrix_apply, Sum.swap_inr, parityOrder, Equiv.coe_fn_mk, fromBlocks_apply₁₂,
        bands, evenBands]
      exact ite_congr (by unfold atOffset; exact propext ⟨by omega, by omega⟩) (fun _ => rfl) (fun _ => rfl)
  | inr i =>
    cases j with
    | inl j =>
      simp only [submatrix_apply, Sum.swap_inl, parityOrder, Equiv.coe_fn_mk, fromBlocks_apply₂₁,
        bands, evenBands]
      exact ite_congr (by unfold atOffset; exact propext ⟨by omega, by omega⟩) (fun _ => rfl) (fun _ => rfl)
    | inr j =>
      simp only [submatrix_apply, Sum.swap_inr, parityOrder, Equiv.coe_fn_mk, fromBlocks_apply₂₂,
        transpose_apply, bands, pivot]
      exact ite_congr (by unfold atOffset; exact propext ⟨by omega, by omega⟩) (fun _ => rfl) (fun _ => rfl)

private theorem main_general (n a b : ℕ) :
    let A := bands n a b
    let T := evenBands n a b
    let D := pivot n
    let S := Dᵀ - T * D⁻¹ * T
    let A' := A.submatrix (parityOrder n) (fun i => parityOrder n (Sum.swap i))
    D.det = 1 ∧ A'.det = S.det ∧
      A' = fromBlocks 1 0 (T * D⁻¹) 1 *
        fromBlocks D 0 0 S * fromBlocks 1 (D⁻¹ * T) 0 1 := by
  intro A T D S A'
  have hDdet : D.det = 1 := pivot_det n
  have hDunit : IsUnit D.det := by rw [hDdet]; exact isUnit_one
  have hDinv_mul : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hDunit
  have hDmul_inv : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hDunit
  have hLDU : A' = fromBlocks 1 0 (T * D⁻¹) 1 *
      fromBlocks D 0 0 S * fromBlocks 1 (D⁻¹ * T) 0 1 := by
    rw [show A' = fromBlocks D T T Dᵀ from submatrix_eq_fromBlocks n a b]
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, zero_add]
    congr 1
    · rw [← Matrix.mul_assoc, hDmul_inv, Matrix.one_mul]
    · rw [Matrix.mul_assoc, hDinv_mul, Matrix.mul_one]
    · rw [Matrix.mul_assoc T D⁻¹ D, hDinv_mul, Matrix.mul_one]
      simp [S, Matrix.mul_assoc]
  refine ⟨hDdet, ?_, hLDU⟩
  rw [hLDU, det_mul, det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂,
    det_fromBlocks_zero₂₁, det_one, hDdet]
  ring

end OMA.S_mo_201487_Proof

theorem OMA.solution : type_of% @OMA.S_mo_201487.main :=
  OMA.S_mo_201487_Proof.main_general 2621440 256 131072
