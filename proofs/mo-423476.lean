import OMAStatements.S_mo_423476
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_423476.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G M _ L _ loc
    ext x
    simp [AddSubgroup.mem_iInf, AddMonoidHom.mem_ker, funext_iff]
  · intro G G' M _ _ L L' _ _ loc loc' φ φv hcomm
    rintro y ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, AddSubgroup.mem_iInf] at hx
    rw [AddSubgroup.mem_iInf]
    intro v
    rw [AddMonoidHom.mem_ker, hcomm, AddMonoidHom.mem_ker.mp (hx v), map_zero]
  · intro G M _ L _ loc
    refine ⟨fun v₀ hinj ↦ ?_, ⟨QuotientAddGroup.quotientKerEquivRange (AddMonoidHom.pi loc)⟩⟩
    rw [eq_bot_iff]
    intro x hx
    rw [AddSubgroup.mem_iInf] at hx
    exact hinj (by rw [AddMonoidHom.mem_ker.mp (hx v₀), map_zero])
