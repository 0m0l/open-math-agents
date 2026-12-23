import OMAStatements.S_mo_301936
import Mathlib.Tactic.Group

theorem OMA.solution : type_of% @OMA.S_mo_301936.main := by
  intro G H _ _ θ h
  dsimp only
  have hker : ((MulAut.conj h).toMonoidHom.comp θ).ker = θ.ker := by
    ext x
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply]
    constructor
    · intro hx
      have h1 : h * θ x = h := by
        calc
          h * θ x = (h * θ x * h⁻¹) * h := by group
          _ = 1 * h := by rw [hx]
          _ = h := one_mul h
      exact mul_left_cancel (a := h) (by simpa using h1)
    · intro hx
      rw [hx]
      group
  refine ⟨hker, ?_, ?_, ?_, ?_⟩
  · rw [← MonoidHom.ker_eq_bot_iff, ← MonoidHom.ker_eq_bot_iff, hker]
  · apply Abelianization.hom_ext
    ext x
    simp only [MonoidHom.comp_apply, Abelianization.map_of, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, map_mul, map_inv]
    rw [mul_comm (Abelianization.of h) (Abelianization.of (θ x))]
    group
  · intro K _ ρ x
    simp [MulAut.conj_apply, map_mul, map_inv]
  · intro g
    ext x
    simp [MulAut.conj_apply, map_mul, map_inv]
