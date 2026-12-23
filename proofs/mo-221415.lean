import OMAStatements.S_mo_221415
import Mathlib

open OMA.S_mo_221415
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_221415.main := by
  refine ⟨⟨continuous_induced_dom, ?_⟩, ?_, ?_⟩
  · intro τ hτ
    exact continuous_iff_le_induced.mp hτ
  · intro U
    exact isOpen_induced_iff
  · intro γ δ
    letI : TopologicalSpace Curve := lengthTopology
    have h : Topology.IsInducing arclength := ⟨rfl⟩
    exact h.inseparable_iff.symm.trans inseparable_iff_eq
