import OMAStatements.S_mo_221415
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_221415.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · show @Continuous _ _ (TopologicalSpace.induced _ _) _ _
    exact continuous_induced_dom
  · intro τ hτ
    exact continuous_iff_le_induced.mp hτ
  · intro U
    exact isOpen_induced_iff
  · intro γ δ
    let _ : TopologicalSpace OMA.S_mo_221415.Curve := OMA.S_mo_221415.lengthTopology
    have hi : Topology.IsInducing OMA.S_mo_221415.arclength := ⟨rfl⟩
    rw [← hi.inseparable_iff, inseparable_iff_eq]

