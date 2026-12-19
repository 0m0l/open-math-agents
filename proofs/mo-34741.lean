import OMAStatements.S_mo_34741

abbrev OMA.P34741 := {x : Fin 2 × Fin 2 // x ≠ (0, 0)}

theorem OMA.solution : type_of% @OMA.S_mo_34741.main := by
  intro h
  let u : OMA.P34741 := ⟨(1, 0), by decide⟩
  let v : OMA.P34741 := ⟨(0, 1), by decide⟩
  let t : OMA.P34741 := ⟨(1, 1), by decide⟩
  have H := h (LowerSet OMA.P34741) (LowerSet.Iic u) (LowerSet.Iic v)
  rw [himp_eq_top_iff] at H
  have hab : LowerSet.Iic u ⊓ LowerSet.Iic v = ⊥ := by
    ext ⟨⟨a, b⟩, hx⟩
    simp only [LowerSet.coe_inf, LowerSet.coe_Iic, Set.mem_inter_iff, Set.mem_Iic, LowerSet.coe_bot,
      Set.mem_empty_iff_false, iff_false, not_and, u, v, ← Subtype.coe_le_coe, Prod.mk_le_mk]
    revert a b hx; decide
  rw [hab, compl_bot, top_le_iff] at H
  have ht : t ∈ (LowerSet.Iic u)ᶜ ⊔ (LowerSet.Iic v)ᶜ := by
    rw [H]; exact LowerSet.mem_top
  have key : ∀ w : OMA.P34741, w ≤ t → t ∈ (LowerSet.Iic w)ᶜ → False := by
    intro w hw hc
    have h1 : LowerSet.Iic t ≤ (LowerSet.Iic w)ᶜ := LowerSet.Iic_le.2 hc
    rw [le_compl_iff_disjoint_right, disjoint_iff] at h1
    have h2 : w ∈ LowerSet.Iic t ⊓ LowerSet.Iic w := by
      rw [LowerSet.mem_inf_iff]; exact ⟨LowerSet.mem_Iic_iff.2 hw, LowerSet.mem_Iic_iff.2 le_rfl⟩
    rw [h1] at h2
    exact LowerSet.notMem_bot h2
  rw [LowerSet.mem_sup_iff] at ht
  rcases ht with ht | ht
  · exact key u (by decide) ht
  · exact key v (by decide) ht
