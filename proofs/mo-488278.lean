import OMAStatements.S_mo_488278
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_488278.main := by
  intro π G _ _ g g₁ g₂ ρ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext x; simp [OMA.S_mo_488278.conjAct]
  · ext x; simp [OMA.S_mo_488278.conjAct, mul_assoc]
  · rw [Subgroup.mem_centralizer_iff]
    constructor
    · rintro h y ⟨x, rfl⟩
      have hx := DFunLike.congr_fun h x
      simp only [OMA.S_mo_488278.conjAct, MonoidHom.coe_mk, OneHom.coe_mk] at hx
      rw [mul_inv_eq_iff_eq_mul] at hx
      exact hx.symm
    · intro h
      ext x
      simp only [OMA.S_mo_488278.conjAct, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [mul_inv_eq_iff_eq_mul]
      exact (h _ ⟨x, rfl⟩).symm
  · intro hz
    ext x
    simp only [OMA.S_mo_488278.conjAct, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [mul_inv_eq_iff_eq_mul]
    exact (Subgroup.mem_center_iff.mp hz (ρ x)).symm
  · ext x
    simp only [MonoidHom.mem_ker, OMA.S_mo_488278.conjAct, MonoidHom.coe_mk, OneHom.coe_mk]
    constructor
    · intro h
      rw [mul_inv_eq_one, mul_eq_left] at h
      exact h
    · intro h
      rw [h]; simp
