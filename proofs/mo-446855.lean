import OMAStatements.S_mo_446855
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic

open OMA.S_mo_446855

theorem OMA.solution : type_of% @OMA.S_mo_446855.main := by
  intro k N
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp
  · intro M₁ M₂ h₁ h₂ i j
    change (N : ℤ) ∣ (M₁.val * M₂.val) (Sum.inr i) (Sum.inl j)
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    refine dvd_add ?_ ?_
    · refine Finset.dvd_sum fun m _ => ?_
      exact dvd_mul_of_dvd_left (h₁ i m) _
    · refine Finset.dvd_sum fun m _ => ?_
      exact dvd_mul_of_dvd_right (h₂ m j) _
  · intro M hM i j
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    let π : ℤ →+* ZMod N := Int.castRingHom (ZMod N)
    let D : Matrix (Fin k) (Fin k) (ZMod N) :=
      Matrix.of fun r s => π (M.val (Sum.inr r) (Sum.inr s))
    let D' : Matrix (Fin k) (Fin k) (ZMod N) :=
      Matrix.of fun r s => π ((M⁻¹).val (Sum.inr r) (Sum.inr s))
    let C' : Matrix (Fin k) (Fin k) (ZMod N) :=
      Matrix.of fun r s => π ((M⁻¹).val (Sum.inr r) (Sum.inl s))
    have hC0 : ∀ r s : Fin k, π (M.val (Sum.inr r) (Sum.inl s)) = 0 := fun r s =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hM r s)
    have hMM : M.val * (M⁻¹).val = 1 := M.mul_inv
    have hDD' : D * D' = 1 := by
      ext r s
      have h := congrArg (fun X : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℤ =>
        π (X (Sum.inr r) (Sum.inr s))) hMM
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, map_add, map_sum, map_mul,
        Matrix.one_apply] at h
      have hleft : ∑ x : Fin k, π (M.val (Sum.inr r) (Sum.inl x)) *
          π ((M⁻¹).val (Sum.inl x) (Sum.inr s)) = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [hC0 r x, zero_mul]
      rw [hleft, zero_add] at h
      simpa [D, D', Matrix.mul_apply, Matrix.one_apply] using h
    have hdet : IsUnit D.det :=
      isUnit_iff_exists_inv.mpr ⟨D'.det, by rw [← Matrix.det_mul, hDD', Matrix.det_one]⟩
    have hD'D : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hdet
    have hDC' : D * C' = 0 := by
      ext r s
      have h := congrArg (fun X : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℤ =>
        π (X (Sum.inr r) (Sum.inl s))) hMM
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, map_add, map_sum, map_mul,
        Matrix.one_apply, reduceCtorEq, ↓reduceIte, map_zero] at h
      have hleft : ∑ x : Fin k, π (M.val (Sum.inr r) (Sum.inl x)) *
          π ((M⁻¹).val (Sum.inl x) (Sum.inl s)) = 0 :=
        Finset.sum_eq_zero fun x _ => by rw [hC0 r x, zero_mul]
      rw [hleft, zero_add] at h
      simpa [D, C', Matrix.mul_apply] using h
    have hC'0 : C' = 0 := by
      calc C' = (D⁻¹ * D) * C' := by rw [hD'D, Matrix.one_mul]
        _ = D⁻¹ * (D * C') := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hDC', Matrix.mul_zero]
    exact congrArg (fun X : Matrix (Fin k) (Fin k) (ZMod N) => X i j) hC'0
