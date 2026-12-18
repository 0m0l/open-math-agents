import OMAStatements.S_mo_129947
import Mathlib

-- Problem: mo-129947
-- Upstream: https://mathoverflow.net/questions/129947
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_129947.main := by
  intro N
  refine ⟨?_, inferInstance⟩
  ext A
  rw [SetLike.mem_coe, MonoidHom.mem_ker, Matrix.SpecialLinearGroup.ext_iff]
  change (∀ i j, ((A i j : ℤ) : ZMod N) = (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) i j) ↔ _
  simp [OMA.S_mo_129947.Gamma, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    Matrix.one_apply, sub_eq_zero]
