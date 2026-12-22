import OMAStatements.S_mo_358236

open Topology Set WithLowerSet

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358236.main) := fun h => by
  let X := WithLowerSet ℕ∞
  have o (s : Set X) : IsOpen s ↔ IsLowerSet s := IsLowerSet.isOpen_iff_isLowerSet
  have := h X ((t0Space_iff_exists_isOpen_xor_mem X).2 fun x y hne => by
      rcases lt_or_gt_of_ne (α := ℕ∞) hne with hl | hl
      · exact ⟨Iic x, (o _).2 (isLowerSet_Iic x), .inl ⟨mem_Iic.2 le_rfl, hl.not_ge⟩⟩
      · exact ⟨Iic y, (o _).2 (isLowerSet_Iic y), .inr ⟨mem_Iic.2 le_rfl, hl.not_ge⟩⟩)
    ⟨isCompact_iff_ultrafilter_le_nhds.2 fun f _ => ⟨toLowerSet ⊤, trivial, fun U hU => by
      obtain ⟨t, htU, ht, hx⟩ := mem_nhds_iff.1 hU
      exact Filter.mem_of_superset Filter.univ_mem fun y _ =>
        htU ((o t).1 ht (show ofLowerSet y ≤ ⊤ from le_top) hx)⟩⟩
    fun _ _ => inferInstance
  obtain ⟨i, hi⟩ := (TopologicalSpace.NoetherianSpace.isCompact {x : X | ofLowerSet x ≠ ⊤}).elim_directed_cover
    (fun n : ℕ => Iic (toLowerSet (n : ℕ∞))) (fun n => (o _).2 (isLowerSet_Iic _))
    (fun x hx => mem_iUnion.2 ⟨(ofLowerSet x).toNat, (ENat.natCast_toNat hx).ge⟩)
    (Monotone.directed_le fun a b hab => Iic_subset_Iic.2 (show ((a : ℕ∞)) ≤ b by exact_mod_cast hab))
  exact absurd (hi (show ofLowerSet (toLowerSet ((i + 1 : ℕ) : ℕ∞)) ≠ ⊤ from ENat.natCast_ne_top _))
    (show ¬ ((i + 1 : ℕ) : ℕ∞) ≤ i by exact_mod_cast (by omega : ¬ i + 1 ≤ i))
