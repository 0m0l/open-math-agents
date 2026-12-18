import OMAStatements.S_mo_369074
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_369074.main := by
  refine fun X _ _ _ => ⟨fun h F hF => ⟨ConnectedComponents F, _, inferInstance, ⟨_, ConnectedComponents.continuous_coe⟩, ConnectedComponents.surjective_coe, ConnectedComponents.surjective_coe.forall.2 fun x => ?_⟩, fun h s hs hc => ?_⟩
  · convert h _ (hF.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent) (isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn) using 2
    exact Set.ext fun _ => ConnectedComponents.coe_eq_coe'
  obtain ⟨D, t, td, f, hf, hpc⟩ := h s hs
  have := isConnected_iff_connectedSpace.1 hc
  have x : s := ⟨_, hc.nonempty.some_mem⟩
  have he y : f y = f x := (isPreconnected_range f.continuous).subsingleton ⟨y, rfl⟩ ⟨x, rfl⟩
  simpa [Set.preimage, he] using hpc (f x)
