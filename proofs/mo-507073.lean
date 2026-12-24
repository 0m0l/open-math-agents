import OMAStatements.S_mo_507073
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_507073.main := by
  intro G _ H
  have h3 : H.normalCore.Normal ∧ H.normalCore ≤ H ∧
      ∀ N : Subgroup G, N.Normal → N ≤ H → N ≤ H.normalCore :=
    ⟨Subgroup.normalCore_normal H, Subgroup.normalCore_le H,
      fun N hN hle => (Subgroup.normal_le_normalCore (hN := hN)).mpr hle⟩
  refine ⟨⟨H.normalCore, h3, ?_⟩, h3⟩
  rintro L ⟨hL, hLH, hmax⟩
  exact le_antisymm (h3.2.2 L hL hLH) (hmax _ h3.1 h3.2.1)
