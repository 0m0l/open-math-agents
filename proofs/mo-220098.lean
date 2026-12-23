import OMAStatements.S_mo_220098

-- If f X < 1 and f Y > f X: either f Y <= 1 contradicts maximality directly, or the intermediate
-- value theorem on the convex (hence preconnected) slice gives Z with f Z = 1, forcing f X = 1.
theorem OMA.solution : type_of% @OMA.S_mo_220098.main := by
  intro _ _ _ A b f c h _ X
  refine ⟨fun ⟨x, l, H⟩ => ⟨x, l, or_iff_not_imp_left.2 fun e Y y => not_lt.1 fun t => ?_⟩, fun ⟨x, l, e⟩ => ⟨x, l, fun Y y u => e.elim (· ▸ u) (· Y y)⟩⟩
  by_cases k : f Y ≤ 1
  · linarith [H Y y k]
  have ⟨Z, z, q⟩ := (c.1.inter ((convex_singleton b).linear_preimage A)).isPreconnected.intermediate_value x y (h.mono fun _ h => h.1) ⟨l, le_of_not_ge k⟩
  exact e (by linarith [H Z z q.le])
