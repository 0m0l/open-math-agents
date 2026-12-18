import OMAStatements.S_mo_390125
import Mathlib

open Matrix

namespace OMA.P390125

theorem sum_castLE {n k : ℕ} (hk : k ≤ n) (f : Fin n → ℝ) (hf : ∀ l : Fin n, k ≤ l.val → f l = 0) :
    ∑ l, f l = ∑ l : Fin k, f (Fin.castLE hk l) := by
  have e := Finset.sum_map (Finset.univ : Finset (Fin k)) ⟨Fin.castLE hk, Fin.castLE_injective hk⟩ f
  refine Eq.trans ?_ e
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro l _ hl
  apply hf
  by_contra h
  push Not at h
  exact hl (Finset.mem_map.mpr ⟨⟨l.val, h⟩, Finset.mem_univ _, rfl⟩)

theorem block_mul {n k : ℕ} (hk : k ≤ n) (L U : Matrix (Fin n) (Fin n) ℝ)
    (hL : ∀ i j : Fin n, i < j → L i j = 0) :
    (L * U).submatrix (Fin.castLE hk) (Fin.castLE hk) =
      L.submatrix (Fin.castLE hk) (Fin.castLE hk) * U.submatrix (Fin.castLE hk) (Fin.castLE hk) := by
  ext i j
  simp only [submatrix_apply, mul_apply]
  apply sum_castLE hk
  intro l hl
  rw [hL _ _ (by rw [Fin.lt_def]; simp; omega), zero_mul]

theorem fwd {n : ℕ} (M L U : Matrix (Fin n) (Fin n) ℝ) (hL : ∀ i j : Fin n, i < j → L i j = 0)
    (hLd : L.det ≠ 0) (hU : ∀ i j : Fin n, j < i → U i j = 0) (hU1 : ∀ i : Fin n, U i i = 1)
    (hM : M = L * U) (k : ℕ) (hk : k < n) :
    (M.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).det ≠ 0 := by
  rw [hM, block_mul hk.le L U hL, det_mul]
  have hLd' : ∀ i, L i i ≠ 0 := by
    rw [det_of_isLowerTriangular L (fun i j h => hL i j (OrderDual.toDual_lt_toDual.mp h))] at hLd
    exact fun i => (Finset.prod_ne_zero_iff.mp hLd) i (Finset.mem_univ _)
  have h1 : (L.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).IsLowerTriangular := by
    intro i j h
    have h' := OrderDual.toDual_lt_toDual.mp h
    exact hL _ _ (by rw [Fin.lt_def, Fin.val_castLE, Fin.val_castLE]; exact h')
  have h2 : (U.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).IsUpperTriangular := by
    intro i j h
    exact hU _ _ (by rw [Fin.lt_def, Fin.val_castLE, Fin.val_castLE]; exact h)
  rw [det_of_isLowerTriangular _ h1, det_of_isUpperTriangular h2]
  simp [hU1, Finset.prod_ne_zero_iff, hLd']

theorem bwd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hMd : M.det ≠ 0)
    (hmin : ∀ (k : ℕ) (hk : k < n), (M.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).det ≠ 0) :
    ∃ L U : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j : Fin n, i < j → L i j = 0) ∧ L.det ≠ 0 ∧
      (∀ i j : Fin n, j < i → U i j = 0) ∧ (∀ i : Fin n, U i i = 1) ∧ M = L * U := by
  let x : ∀ j : Fin n, Fin j.val → ℝ := fun j =>
    -((M.submatrix (Fin.castLE j.isLt.le) (Fin.castLE j.isLt.le))⁻¹ *ᵥ
      (fun i : Fin j.val => M (Fin.castLE j.isLt.le i) j))
  have hx : ∀ j : Fin n, (M.submatrix (Fin.castLE j.isLt.le) (Fin.castLE j.isLt.le)) *ᵥ x j =
      -(fun i : Fin j.val => M (Fin.castLE j.isLt.le i) j) := by
    intro j
    simp only [x, mulVec_neg, mulVec_mulVec]
    rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hmin j.val j.isLt)), one_mulVec]
  let V : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    if h : i.val < j.val then x j ⟨i.val, h⟩ else if i = j then 1 else 0
  have hVu : V.IsUpperTriangular := by
    intro i j h
    have h' : j < i := h
    have : ¬ i.val < j.val := by rw [Fin.lt_def] at h'; omega
    simp only [V, of_apply, dif_neg this, if_neg (ne_of_lt h').symm]
  have hV1 : ∀ i, V i i = 1 := by intro i; simp [V]
  have hVd : V.det = 1 := by
    rw [det_of_isUpperTriangular hVu]; simp [hV1]
  have hVunit : IsUnit V.det := by rw [hVd]; exact isUnit_one
  let _ := invertibleOfIsUnitDet V hVunit
  have hUu : (V⁻¹).IsUpperTriangular := blockTriangular_inv_of_blockTriangular hVu
  have hLlow : ∀ i j : Fin n, i < j → (M * V) i j = 0 := by
    intro i j hij
    rw [mul_apply, sum_castLE (Nat.succ_le_of_lt j.isLt)]
    · rw [Fin.sum_univ_castSucc]
      have elast : Fin.castLE (Nat.succ_le_of_lt j.isLt) (Fin.last j.val) = j := Fin.ext (by simp)
      have hrest : ∀ l : Fin j.val, M i (Fin.castLE (Nat.succ_le_of_lt j.isLt) (Fin.castSucc l)) *
          V (Fin.castLE (Nat.succ_le_of_lt j.isLt) (Fin.castSucc l)) j =
          M (Fin.castLE j.isLt.le ⟨i.val, hij⟩) (Fin.castLE j.isLt.le l) * x j l := by
        intro l
        have e1 : Fin.castLE (Nat.succ_le_of_lt j.isLt) (Fin.castSucc l) = Fin.castLE j.isLt.le l :=
          Fin.ext (by simp)
        have e2 : Fin.castLE j.isLt.le ⟨i.val, hij⟩ = i := Fin.ext (by simp)
        rw [e1, e2]
        have hl : (Fin.castLE j.isLt.le l).val < j.val := by simp
        simp only [V, of_apply, hl, dif_pos]
        rfl
      rw [elast, hV1, Finset.sum_congr rfl (fun l _ => hrest l)]
      have := congrFun (hx j) ⟨i.val, hij⟩
      simp only [mulVec, dotProduct, submatrix_apply, Pi.neg_apply] at this
      rw [this]
      have e2 : Fin.castLE j.isLt.le ⟨i.val, hij⟩ = i := Fin.ext (by simp)
      rw [e2]
      ring
    · intro l hl
      have h1 : ¬ l.val < j.val := by omega
      have h2 : l ≠ j := by intro h; rw [h] at hl; omega
      simp only [V, of_apply, dif_neg h1, if_neg h2, mul_zero]
  refine ⟨M * V, V⁻¹, hLlow, ?_, fun i j h => hUu h, ?_, ?_⟩
  · rw [det_mul, hVd, mul_one]; exact hMd
  · intro i
    have h := congrFun (congrFun (nonsing_inv_mul V hVunit) i) i
    rw [mul_apply, Finset.sum_eq_single i] at h
    · rw [hV1, mul_one] at h; simpa using h
    · intro l _ hli
      rcases lt_or_gt_of_ne hli with h' | h'
      · rw [hUu h', zero_mul]
      · rw [hVu h', mul_zero]
    · simp
  · rw [Matrix.mul_assoc, mul_nonsing_inv V hVunit, Matrix.mul_one]

end OMA.P390125

open Matrix OMA.P390125 in
theorem OMA.solution : type_of% @OMA.S_mo_390125.main := by
  intro n A σ hA
  have hMd : (A.submatrix σ id).det ≠ 0 := by
    rw [det_permute]
    refine mul_ne_zero ?_ hA
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  constructor
  · rintro ⟨L, U, hL, hLd, hU, hU1, hM⟩ k hk
    exact fwd _ L U hL hLd hU hU1 hM k hk
  · intro hmin
    exact bwd _ hMd hmin
