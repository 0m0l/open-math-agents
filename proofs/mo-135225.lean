import OMAStatements.S_mo_135225

theorem OMA.solution : type_of% @OMA.S_mo_135225.main := by
  refine ⟨fun K T _ _ v χ π hπ => ⟨fun h => ⟨zpowersHom T (χ π), fun x => ?_, fun g hg => ?_⟩,
    fun ⟨f, hf, _⟩ u hu => by simp [hf, MonoidHom.mem_ker.1 hu]⟩,
    fun ι G _ U => ⟨by simp [one_mem],
      fun x hx y hy => (hx.union hy).subset fun i hi => not_and_or.1 fun hc => hi (mul_mem hc.1 hc.2),
      fun x hx => hx.subset fun i hi hc => hi (inv_mem hc)⟩,
    fun ι T G _ _ U χ h x hx => hx.subset fun i hi hc => hi (h i _ hc),
    fun G T _ _ U => ⟨fun u _ => rfl, fun a ha b hb u hu => by simp [ha u hu, hb u hu],
      fun a ha u hu => by simp [ha u hu]⟩⟩
  · have := h (x / π ^ (v x).toAdd) (by simp [MonoidHom.mem_ker, hπ, ← ofAdd_zsmul])
    simpa [div_eq_one] using this
  · apply MonoidHom.ext_mint
    simp [hg, hπ]
