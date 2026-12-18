import OMAStatements.S_mo_458692

-- Rewrite the sup of eigenspans as the span of the image of a union, identify the union with Iio j
-- by monotonicity, and transport finrank_span_eq_card along LinearEquiv.ofEq.
theorem OMA.solution : type_of% @OMA.S_mo_458692.main := by
  intro V _ _ l v j _ _ _ _ gap hc hm hv
  refine ((hc (j-1)).eventually_lt (hc j) gap).mono fun t ht => (LinearEquiv.ofEq _ _ ?_).finrank_eq.trans
    ((finrank_span_eq_card ((hv t).comp _ (@Fin.val_injective j))).trans (by simp))
  simp [OMA.S_mo_458692.eig, ← Submodule.span_iUnion, ← Set.image_iUnion, Set.range_comp]
  congr 2
  ext
  simp
  exact ⟨fun ⟨i, h⟩ => (hm t).reflect_lt (h ▸ (hm t (by omega)).trans_lt ht), fun h => ⟨⟨_, h⟩, rfl⟩⟩
