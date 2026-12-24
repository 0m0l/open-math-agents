import OMAStatements.S_mo_116786
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_116786.main := by
  intro X E _ _ _ _ _ _ g hg
  refine ⟨fun p => (1 - (p.1 : ℂ)) • g p.2, ?_, ?_, ?_⟩
  · exact (continuous_const.sub (Complex.continuous_ofReal.comp continuous_fst)).smul (hg.comp continuous_snd)
  · intro x; simp
  · intro x; simp
