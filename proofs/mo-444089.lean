import OMAStatements.S_mo_444089
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444089.main) := by
  rintro ⟨C, hC⟩
  obtain ⟨p, hp, hpC, hp1⟩ := Nat.exists_prime_gt_modEq_one C (by norm_num : (4:ℕ) ≠ 0)
  haveI := Fact.mk hp
  have hchar : ringChar (ZMod p) = p := ZMod.ringChar_zmod_n p
  have hp4 : p % 4 = 1 := hp1
  have hsq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  obtain ⟨j, hj⟩ := hsq
  have h2 : ringChar (ZMod p) ≠ 2 := by rw [hchar]; omega
  obtain ⟨z, hz⟩ := FiniteField.exists_nonsquare h2
  obtain ⟨y0, y, hy⟩ := hC (ZMod p) (by rw [hchar]; exact hpC) ⟨j, by rw [hj]; ring⟩ _
    (Fintype.equivFin (ZMod p)).symm (Equiv.injective _)
  have := hy (Fintype.equivFin (ZMod p) (z - y0^2))
  simp only [Equiv.symm_apply_apply] at this
  exact hz ⟨y _, by linear_combination -this⟩
