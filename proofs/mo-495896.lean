import OMAStatements.S_mo_495896

theorem OMA.solution : type_of% @OMA.S_mo_495896.main := by
  intro A B A' B' _ _ _ _ f g α β hsq
  let γ : f.ker →* g.ker :=
    { toFun := fun x => ⟨α x.1, by
        rw [MonoidHom.mem_ker]
        have h := DFunLike.congr_fun hsq x.1
        simp only [MonoidHom.comp_apply] at h
        rw [← h, MonoidHom.mem_ker.1 x.2, map_one]⟩
      map_one' := Subtype.ext (map_one α)
      map_mul' := fun x y => Subtype.ext (map_mul α x.1 y.1) }
  have hinj : Function.Injective α → Function.Injective γ := fun hα x y hxy =>
    Subtype.ext (hα (congrArg Subtype.val hxy))
  have hsurj : Function.Surjective α → Function.Injective β → Function.Surjective γ := by
    intro hα hβ y
    obtain ⟨x, hx⟩ := hα y.1
    have hfx : f x = 1 := by
      apply hβ
      have h := DFunLike.congr_fun hsq x
      simp only [MonoidHom.comp_apply] at h
      rw [h, hx, MonoidHom.mem_ker.1 y.2, map_one]
    exact ⟨⟨x, hfx⟩, Subtype.ext hx⟩
  refine ⟨γ, ⟨fun _ => rfl, hinj, hsurj, fun hα hβ => ⟨hinj hα.1, hsurj hα.2 hβ.1⟩⟩, ?_⟩
  intro γ' hγ'
  ext x
  exact hγ'.1 x
