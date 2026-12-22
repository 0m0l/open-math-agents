import OMAStatements.S_mo_202224

/-! Refines @DataCraftsmanAU's shortening of @ivillar's proof (#14374),
building on @nerotulip90's approach (#32035). -/
open IntermediateField NumberField.Embeddings

theorem OMA.solution : type_of% @OMA.S_mo_202224.main := by
  intro a h r
  let K := ℚ⟮a⟯
  let _ : NumberField K := { to_finiteDimensional := adjoin.finiteDimensional h.tower_top }
  let x := AdjoinSimple.gen ℚ a
  obtain ⟨n, hn, e⟩ := pow_eq_one_of_norm_eq_one K ℂ
    ((isIntegral_algebraMap_iff (x := x) (algebraMap K ℂ).injective).mp h)
    fun φ => r _ (minpoly_gen ℚ a ▸ minpoly.aeval_algHom ℚ φ.toRatAlgHom x)
  exact ⟨n, hn, by simpa [x] using congrArg (algebraMap K ℂ) e⟩
