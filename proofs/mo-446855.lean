import OMAStatements.S_mo_446855
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

open OMA.S_mo_446855
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_446855.main := by
  intro k N
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    change (N : ℤ) ∣ (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℤ) (Sum.inr i) (Sum.inl j)
    rw [Matrix.one_apply_ne (by simp)]
    exact dvd_zero _
  · intro M₁ M₂ h₁ h₂ i j
    change (N : ℤ) ∣ (M₁.val * M₂.val) (Sum.inr i) (Sum.inl j)
    rw [Matrix.mul_apply]
    apply Finset.dvd_sum
    intro l _
    cases l with
    | inl l => exact dvd_mul_of_dvd_left (h₁ i l) _
    | inr l => exact dvd_mul_of_dvd_right (h₂ l j) _
  · intro M hM i j
    let f := Int.castRingHom (ZMod N)
    let U := GeneralLinearGroup.map f M
    let A := U.val.toBlocks₁₁
    let B := U.val.toBlocks₁₂
    let D := U.val.toBlocks₂₂
    have hC : U.val.toBlocks₂₁ = 0 := by
      ext a b
      change ((M.val (Sum.inr a) (Sum.inl b) : ℤ) : ZMod N) = 0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hM a b)
    have hU : fromBlocks A B 0 D = U.val := by
      change fromBlocks U.val.toBlocks₁₁ U.val.toBlocks₁₂ 0 U.val.toBlocks₂₂ = U.val
      rw [← hC, fromBlocks_toBlocks]
    have hUnit : IsUnit (fromBlocks A B 0 D) := hU ▸ U.isUnit
    obtain ⟨hA, hD⟩ := isUnit_fromBlocks_zero₂₁.mp hUnit
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    change (GeneralLinearGroup.map f M⁻¹).val (Sum.inr i) (Sum.inl j) = 0
    rw [map_inv]
    change ((↑U⁻¹ : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod N)) (Sum.inr i) (Sum.inl j)) = 0
    rw [GeneralLinearGroup.coe_inv, ← hU,
      inv_fromBlocks_zero₂₁_of_isUnit_iff A B D ⟨fun _ => hD, fun _ => hA⟩]
    rfl
