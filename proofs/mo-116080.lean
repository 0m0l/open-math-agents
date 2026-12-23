import OMAStatements.S_mo_116080
import Mathlib
-- Credit: @pankajarm

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_116080.main) := by
  intro h
  obtain ⟨A, B, C, D, hs, hr⟩ := h 2 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨-, -, -, -, hB0, hB1, hB2, -, hC0, -, hC2, -, -⟩ := hs
  obtain ⟨-, -, -, -, hBC, -⟩ := hr
  have := congrArg (fun T : Module.End ℂ OMA.S_mo_116080.V => T (OMA.S_mo_116080.e 0) 3) hBC
  simp only [Module.End.mul_apply, map_smul, hB0, hC0, hB1, hC2] at this
  simp [OMA.S_mo_116080.e] at this
  norm_num at this
