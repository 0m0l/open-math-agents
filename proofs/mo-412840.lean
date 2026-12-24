import OMAStatements.S_mo_412840
import Mathlib

-- The constant map Bool → Unit is proper, but it does not preserve the union of the open cover
-- {false}, {true}: the whole of Unit pulls back into the union, while no open set of Unit pulls
-- back into a single {i}. Same counterexample as the merged proof.

open OMA.S_mo_412840

theorem OMA.solution : type_of% @OMA.S_mo_412840.main := fun h => by
  have := congrArg (() ∈ ·) ((h Bool Unit (fun _ => ()) continuous_const).1 continuous_const.isProperMap Bool ({·}) fun _ => isOpen_discrete _)
  simp at this
  exact this .univ (fun b _ => Set.mem_iUnion.2 ⟨b, rfl⟩) trivial
