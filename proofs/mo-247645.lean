import OMAStatements.S_mo_247645

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open HomologicalComplex CochainComplex OMA.S_mo_247645

theorem OMA.solution : type_of% @OMA.S_mo_247645.main := by
  intro R _ Q M q hq hK hP
  let g := attach q
  let g' := attach (𝟙 M)
  let S := mappingCone.triangleRotateShortComplex g
  have hS : S.ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro n
    exact (mappingCone.triangleRotateShortComplexSplitting g n).shortExact
  have hm : Mono (endpoint q) := hS.mono_f
  let : Epi S.g := hS.epi_g
  let e : cokernel (endpoint q) ≅ Q⟦(1 : ℤ)⟧ :=
    (colimit.isColimit _).coconePointUniqueUpToIso hS.exact.gIsCokernel
  have hk : (cokernel (endpoint q)).IsKProjective := by
    have : (Q⟦(1 : ℤ)⟧).IsKProjective := (isKProjective_shift_iff Q 1).mpr hK
    exact isKProjective_of_iso e.symm
  have hp (n : ℤ) : Projective ((cokernel (endpoint q)).X n) := by
    have h : Projective ((Q⟦(1 : ℤ)⟧).X n) := hP (n + 1)
    exact Projective.of_iso ((HomologicalComplex.eval _ _ n).mapIso e).symm h
  have w : g ≫ 𝟙 (M ⊞ M) = q ≫ g' := by
    apply biprod.hom_ext <;> simp [g, g', attach, Preadditive.comp_neg]
  let d := mappingCone.triangleMap g g' q (𝟙 _) w
  have ha : endpoint q ≫ adjustment q = homotopyCofiber.inr _ := by
    change mappingCone.inr g ≫ mappingCone.map g g' q (𝟙 _) w = mappingCone.inr g'
    have h := d.comm₂
    change mappingCone.inr g ≫ mappingCone.map g g' q (𝟙 _) w =
      (𝟙 (M ⊞ M)) ≫ mappingCone.inr g' at h
    simpa only [Category.id_comp] using h
  have hf : endpoint q ≫ collapse q = biprod.desc (𝟙 M) (𝟙 M) := by
    rw [collapse, reassoc_of% ha]
    apply biprod.hom_ext'
    · simpa only [biprod.inl_desc, cylinder.ι₀, Category.assoc] using cylinder.ι₀_π M
    · simpa only [biprod.inr_desc, cylinder.ι₁, Category.assoc] using cylinder.ι₁_π M
  have hs : (biprod.inl ≫ endpoint q) ≫ collapse q = 𝟙 M := by
    rw [Category.assoc, hf]
    simp
  have he : Epi (collapse q) := ⟨fun a b h => by
    simpa only [← Category.assoc, hs, Category.id_comp] using
      congrArg (fun k => (biprod.inl ≫ endpoint q) ≫ k) h⟩
  let := HasDerivedCategory.standard (ModuleCat R)
  let D := (DerivedCategory.Q (C := ModuleCat R)).mapTriangle.map d
  have h₁ : IsIso D.hom₁ := by
    change IsIso (DerivedCategory.Q.map q)
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat R) q).mpr hq
  have h₂ : IsIso D.hom₂ := by
    change IsIso (DerivedCategory.Q.map (𝟙 (M ⊞ M)))
    infer_instance
  have h₃ := isIso₃_of_isIso₁₂ D
    (DerivedCategory.mappingCone_triangle_distinguished g)
    (DerivedCategory.mappingCone_triangle_distinguished g') h₁ h₂
  have hAdj : QuasiIso (adjustment q) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat R) (adjustment q)).mp h₃
  have hCyl : QuasiIso (cylinder.π M) := by
    exact (cylinder.homotopyEquiv M (fun n => ⟨n - 1, by
      change n - 1 + 1 = n
      omega⟩)).quasiIso_hom
  exact ⟨hm, ⟨e, hk, hp⟩, hf, he, inferInstanceAs (QuasiIso (adjustment q ≫ cylinder.π M))⟩
