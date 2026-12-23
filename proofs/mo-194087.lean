import OMAStatements.S_mo_194087
import Mathlib

namespace OMA.MO194087

open OMA.S_mo_194087

open OMA.S_mo_194087

theorem main' : 
    (∀ δ κ κ' : Cardinal.{0}, κ ≤ κ' →
      IsDeltaStronglyCompact δ κ → IsDeltaStronglyCompact δ κ') ∧
    (∀ δ' δ κ : Cardinal.{0}, δ' ≤ δ →
      IsDeltaStronglyCompact δ κ → IsDeltaStronglyCompact δ' κ) ∧
    (∀ κ : Cardinal.{0}, IsDeltaStronglyCompact Cardinal.aleph0 κ)
    := by
  refine ⟨fun δ κ κ' hk h I F hF hc => h I F hF (fun J hJ => hc J (hJ.trans_le hk)), ?_, ?_⟩
  · intro δ' δ κ hd h I F hF hc
    obtain ⟨U, hU, hUc⟩ := h I F hF hc
    exact ⟨U, hU, fun J hJ => hUc J (hJ.trans_le hd)⟩
  · intro κ I F hF _
    refine ⟨Ultrafilter.of F, Ultrafilter.of_le F, ?_⟩
    intro J hJ S hS
    have hfin : Finite J := Cardinal.lt_aleph0_iff_finite.mp hJ
    exact Filter.iInter_mem.mpr hS

end OMA.MO194087

theorem OMA.solution : type_of% @OMA.S_mo_194087.main := by
  exact OMA.MO194087.main'
