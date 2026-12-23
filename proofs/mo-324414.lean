import OMAStatements.S_mo_324414
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_324414.main := by
  intro U B V W _ _ _ _ _ _ _ _ A S t T n tan _ read put br bp hd h0 hsum hs hr hp
  refine (closure_minimal (fun x hx => hx.2) (isClosed_eq T.continuous continuous_const)).antisymm fun v hv => hsum v ▸ ?_
  show _ ∈ (S ⊓ LinearMap.ker T.toLinearMap).topologicalClosure
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : tan j
  · exact map_mem_closure (put j).continuous (h0 _ (by simp [hr j hj, show T v = 0 from hv])) fun x ⟨hx, hz⟩ => ⟨hs j x hx, by simp [hp, hj, show t x = 0 from hz]⟩
  exact map_mem_closure (put j).continuous (hd (read j v)) fun x hx => ⟨hs j x hx, by simp [hp, hj]⟩
