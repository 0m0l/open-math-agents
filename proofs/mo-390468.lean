import OMAStatements.S_mo_390468

theorem OMA.solution : type_of% @OMA.S_mo_390468.main := by
  intro G H _ _ Z₁ Z₂ hZ₁ hZ₂ θ N iG iH
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    apply Subgroup.mem_center_iff.mpr
    rintro ⟨g, h⟩
    exact Prod.ext ((hZ₁ z.2).comm g).symm
      (((Subgroup.center H).inv_mem (hZ₂ (θ z).2)).comm h).symm
  · intro x y e
    change ((x, (1 : H)) : (G × H) ⧸ N) = (y, (1 : H)) at e
    obtain ⟨z, hz⟩ := QuotientGroup.eq_iff_div_mem.mp e
    have ht : θ z = 1 := by
      apply Subtype.ext
      simpa using (congrArg Prod.snd hz).symm
    have hz1 : z = 1 := θ.injective (ht.trans (map_one θ).symm)
    apply div_eq_one.mp
    simpa [hz1] using congrArg Prod.fst hz
  · intro x y e
    change (((1 : G), x) : (G × H) ⧸ N) = ((1 : G), y) at e
    obtain ⟨z, hz⟩ := QuotientGroup.eq_iff_div_mem.mp e
    have hz1 : z = 1 := by
      apply Subtype.ext
      simpa using (congrArg Prod.fst hz).symm
    apply div_eq_one.mp
    simpa [hz1] using congrArg Prod.snd hz
  · intro g h
    change QuotientGroup.mk' N (g, 1) * QuotientGroup.mk' N (1, h) =
      QuotientGroup.mk' N (1, h) * QuotientGroup.mk' N (g, 1)
    rw [← map_mul, ← map_mul]
    congr 1
    ext <;> simp
