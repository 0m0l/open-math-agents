import OMAStatements.S_mo_326918
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_326918.main := by
  intro R _ G _ _ Δ _ hcard e he x
  rw [RingHom.mem_ker, map_mul]
  have hsum : OMA.S_mo_326918.augmentation R G
      (∑ δ : Δ, MonoidAlgebra.single (δ : G) (1 : R)) = (Fintype.card Δ : R) := by
    rw [map_sum]
    simp [OMA.S_mo_326918.augmentation]
  have hzero : OMA.S_mo_326918.augmentation R G e * (Fintype.card Δ : R) = 0 := by
    have h := congr_arg (OMA.S_mo_326918.augmentation R G) he
    rw [map_mul, map_zero, hsum] at h
    exact h
  have he0 : OMA.S_mo_326918.augmentation R G e = 0 := by
    obtain ⟨u, hu⟩ := hcard
    rw [← hu] at hzero
    calc OMA.S_mo_326918.augmentation R G e
        = OMA.S_mo_326918.augmentation R G e * (u : R) * (u⁻¹ : Rˣ) := by
            rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      _ = 0 := by rw [hzero, zero_mul]
  rw [he0, zero_mul]
