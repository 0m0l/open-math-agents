import OMAStatements.S_mo_59075
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_59075.main := by
  intro z
  refine ⟨isClosed_singleton, fun hz => ?_⟩
  obtain ⟨I, t, hI, h⟩ := MeasureTheory.MeasurableSet.eq_preimage_restrict_countable hz
  obtain ⟨r, hr⟩ := Set.nonempty_compl.2 fun e => Cardinal.not_countable_real (e ▸ hI)
  have : Function.update z r ⟨1, by norm_num⟩ ∈ ({z} : Set _) := by
    rw [h, Set.mem_preimage, show I.domRestrict (Function.update z r _) = I.domRestrict z from funext fun i => Function.update_of_ne (ne_of_mem_of_not_mem i.2 hr) _ _, ← Set.mem_preimage, ← h]; rfl
  simpa [z] using congrFun this r
