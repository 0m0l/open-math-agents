import OMAStatements.S_mo_463978
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_463978.main := by
  intro T u hT h
  rw [Filter.tendsto_atTop]
  intro R
  obtain ⟨δ, hδ, H⟩ := h R
  have hm : max 0 (T - δ) < T := max_lt hT (by linarith)
  filter_upwards [Ioo_mem_nhdsLT hm] with t ht
  have h0 := (le_max_left 0 (T - δ)).trans_lt ht.1
  have h1 := (le_max_right 0 (T - δ)).trans_lt ht.1
  by_contra hc
  have h2 := H t h0.le ht.2 (not_le.mp hc).le
  linarith
