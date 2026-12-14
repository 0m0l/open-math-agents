import OMAStatements.S_mo_324789
import Mathlib

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_324789.main := by
  intro k V _ _ _ _
  refine ⟨?_, ?_⟩
  · refine ⟨dualTensorHomEquiv k V V, ?_⟩
    intro φ v w
    rfl
  · have h1 : Module.finrank k ((V ⊗[k] V) ⊗[k] (Module.Dual k V ⊗[k] Module.Dual k V)) =
        Module.finrank k (Module.End k (Module.End k V)) := by
      simp [Module.finrank_tensorProduct, Module.finrank_linearMap, Subspace.dual_finrank_eq]
    exact ⟨LinearEquiv.ofFinrankEq _ _ h1⟩
