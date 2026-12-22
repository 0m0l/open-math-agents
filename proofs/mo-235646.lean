import OMAStatements.S_mo_235646
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_235646.main := by
  refine ⟨fun A B _ _ ψ => ⟨(MulEquiv.refl A).prodCongr ψ, fun x => rfl⟩, by decide, ?_, ?_⟩
  · rw [AddSubgroup.characteristic_iff_le_comap]
    intro ϕ x hx
    rw [AddMonoidHom.mem_ker] at hx
    obtain ⟨y, rfl⟩ : ∃ y, x = 2 • y := by
      revert x
      decide
    rw [AddSubgroup.mem_comap, AddMonoidHom.mem_ker]
    simp only [AddEquiv.coe_toAddMonoidHom, map_nsmul]
    generalize ϕ y = z
    revert z
    decide
  · rintro ⟨φ, hφ⟩
    have h1 := hφ (1, 0)
    have h2 : 2 • φ (1, 0) = 0 := by
      rw [← map_nsmul, show (2 • ((1, 0) : ZMod 2 × ZMod 4)) = 0 by decide, map_zero]
    generalize φ (1, 0) = z at h1 h2
    revert z
    decide
