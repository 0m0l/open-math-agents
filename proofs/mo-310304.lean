import OMAStatements.S_mo_310304
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_310304.main := by
  intro Ω _ μ K f hf h0
  exact ⟨fun u hu => hf.comp_memLp h0 hu, hf.lipschitzWith_compLp h0⟩
