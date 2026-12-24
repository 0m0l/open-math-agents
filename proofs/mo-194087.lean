import OMAStatements.S_mo_194087

theorem OMA.solution : type_of% @OMA.S_mo_194087.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro δ κ κ' hκ h I F hF hc
    exact h I F hF (fun J hJ => hc J (lt_of_lt_of_le hJ hκ))
  · intro δ' δ κ hδ h I F hF hc
    obtain ⟨U, hU, hu⟩ := h I F hF hc
    exact ⟨U, hU, fun J hJ => hu J (lt_of_lt_of_le hJ hδ)⟩
  · intro κ I F hF _
    refine ⟨Ultrafilter.of F, Ultrafilter.of_le F, ?_⟩
    intro J hJ S hS
    haveI : Finite J := Cardinal.mk_lt_aleph0_iff.mp hJ
    exact Filter.iInter_mem.mpr hS
