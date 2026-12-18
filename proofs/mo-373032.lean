import OMAStatements.S_mo_373032
import Mathlib
open OMA.S_mo_373032

theorem OMA.solution : type_of% @OMA.S_mo_373032.main := by
  refine ⟨inferInstance, ⟨⟨0, ⟨{ toMulEquiv := MulEquiv.ofUnique, continuous_toFun := continuous_of_discreteTopology, continuous_invFun := continuous_of_discreteTopology }⟩⟩, fun S ⟨n, ⟨e⟩⟩ _ x hx => ?_⟩, fun X I _ U ho hc c cont coc x => ?_, fun ⟨h, _⟩ => ?_⟩
  · have : ConnectedSpace S := e.toHomeomorph.connectedSpace_iff.2 inferInstance
    exact congrArg Subtype.val (PreconnectedSpace.constant inferInstance continuous_id (x := ⟨x, hx⟩) (y := 1))
  · obtain ⟨k, hk⟩ := hc x
    exact ⟨U k, ho k, hk, fun _ _ _ => 1, fun i => c i k, fun _ _ => continuousOn_const, by simp, fun i => (cont i k).mono fun y h => ⟨h.2, h.1⟩, fun i j y hy hi hj => by simpa using coc i j k y hi hj hy⟩
  exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) (PreconnectedSpace.constant inferInstance continuous_id)
