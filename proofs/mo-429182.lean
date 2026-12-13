import OMAStatements.S_mo_429182
import Mathlib
open Set
theorem OMA.solution : type_of% @OMA.S_mo_429182.main := by
  intro n Ω Γ₀ u H₀ ho hg hc ⟨M, hM⟩
  have hb : MapsTo u Ω (Iic M) := fun x hx => show u x ≤ M from not_lt.1 fun hn => (((hc.mono subset_union_left).isOpen_inter_preimage ho isOpen_Ioi).eq_empty_of_measure_zero hM).subset ⟨hx, hn⟩
  convert H₀.zero_mem using 1
  ext x
  refine max_eq_right (sub_nonpos.2 (le_csSup ⟨M, ?_⟩ ⟨x, .inl x.2, rfl⟩))
  rintro _ ⟨y, hy | hy, rfl⟩
  · exact hb hy
  simpa [isClosed_Iic.closure_eq] using ((hc y (.inr hy)).mono subset_union_left).mem_closure (frontier_subset_closure (hg hy)) hb
