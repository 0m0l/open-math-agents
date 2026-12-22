import OMAStatements.S_arxiv_2005_00874

open AlgebraicGeometry CategoryTheory TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2005_00874.main := by
  intro X Y _ _ _ _ f U V hU hV hUne e he
  let 𝒰 : X.OpenCover := X.openCoverOfIsOpenCover U hU
  let 𝒱 : Y.OpenCover := Y.openCoverOfIsOpenCover V hV
  have hg_compat : ∀ i j : 𝒱.I₀,
      Limits.pullback.fst (𝒱.f i) (𝒱.f j) ≫ (e i).inv ≫ (U i).ι =
        Limits.pullback.snd (𝒱.f i) (𝒱.f j) ≫ (e j).inv ≫ (U j).ι := by
    intro i j
    let i₀ : Bool := i
    let j₀ : Bool := j
    let W := Limits.pullback (𝒱.f i) (𝒱.f j)
    let wι : W ⟶ Y := Limits.pullback.fst (𝒱.f i) (𝒱.f j) ≫ 𝒱.f i
    have : IsOpenImmersion wι := inferInstance
    have : IsReduced W := isReduced_of_isOpenImmersion wι
    let U₁₂ : X.Opens := U i₀ ⊓ U j₀
    have hU₁₂_ne : (U₁₂ : Set X).Nonempty := by
      have h_inter := PreirreducibleSpace.isPreirreducible_univ (U i₀ : Set X) (U j₀ : Set X)
        (U i₀).2 (U j₀).2 (by simpa using hUne i₀) (by simpa using hUne j₀)
      simpa [U₁₂] using h_inter
    let h₁ : U₁₂.toScheme ⟶ 𝒱.X i := X.homOfLE inf_le_left ≫ (e i₀).hom
    let h₂ : U₁₂.toScheme ⟶ 𝒱.X j := X.homOfLE inf_le_right ≫ (e j₀).hom
    have h12 : h₁ ≫ 𝒱.f i = h₂ ≫ 𝒱.f j := by
      change (X.homOfLE inf_le_left ≫ (e i₀).hom) ≫ (V i₀).ι =
        (X.homOfLE inf_le_right ≫ (e j₀).hom) ≫ (V j₀).ι
      rw [Category.assoc, ← he i₀, Category.assoc, ← he j₀]
      simp
    let h : U₁₂.toScheme ⟶ W := Limits.pullback.lift h₁ h₂ h12
    have hh_open : IsOpenImmersion h := by
      have h1_open : IsOpenImmersion (X.homOfLE (inf_le_left : U₁₂ ≤ U i₀) ≫ (e i₀).hom) :=
        inferInstance
      have : IsOpenImmersion (h ≫ Limits.pullback.fst (𝒱.f i) (𝒱.f j)) := by
        rw [Limits.pullback.lift_fst]
        exact h1_open
      exact IsOpenImmersion.of_comp h (Limits.pullback.fst (𝒱.f i) (𝒱.f j))
    have : Nonempty U₁₂.toScheme := hU₁₂_ne.to_subtype
    have : Nonempty W := Nonempty.map h.base inferInstance
    have : PreirreducibleSpace W := ⟨by
      intro u v hu hv ⟨x, hxu⟩ ⟨y, hyv⟩
      obtain ⟨z, _, ⟨x', hx', hzx⟩, ⟨y', hy', hzy⟩⟩ :=
        PreirreducibleSpace.isPreirreducible_univ
          (wι.base '' u) (wι.base '' v)
          (wι.isOpenEmbedding.isOpen_iff_image_isOpen.mp hu)
          (wι.isOpenEmbedding.isOpen_iff_image_isOpen.mp hv)
          ⟨wι.base x, Set.mem_univ _, x, hxu.2, rfl⟩
          ⟨wι.base y, Set.mem_univ _, y, hyv.2, rfl⟩
      have h_eq : y' = x' := wι.isOpenEmbedding.injective (hzy.trans hzx.symm)
      exact ⟨x', Set.mem_univ _, hx', h_eq ▸ hy'⟩⟩
    have : IrreducibleSpace W := { toNonempty := inferInstance }
    have : IsDominant h := ⟨((Scheme.Hom.isOpenEmbedding h).isOpen_range).dense (Set.range_nonempty _)⟩
    refine ext_of_isDominant h ?_
    calc h ≫ Limits.pullback.fst (𝒱.f i) (𝒱.f j) ≫ (e i).inv ≫ (U i).ι
        = (h ≫ Limits.pullback.fst (𝒱.f i) (𝒱.f j)) ≫ (e i).inv ≫ (U i).ι := by
          simp only [Category.assoc]
      _ = h₁ ≫ (e i).inv ≫ (U i).ι := by rw [Limits.pullback.lift_fst]
      _ = U₁₂.ι := by
          dsimp [h₁]
          erw [Category.assoc, Iso.hom_inv_id_assoc]
          exact X.homOfLE_ι _
      _ = h₂ ≫ (e j).inv ≫ (U j).ι := by
          dsimp [h₂]
          erw [Category.assoc, Iso.hom_inv_id_assoc]
          exact (X.homOfLE_ι _).symm
      _ = (h ≫ Limits.pullback.snd (𝒱.f i) (𝒱.f j)) ≫ (e j).inv ≫ (U j).ι := by
          rw [Limits.pullback.lift_snd]
      _ = h ≫ Limits.pullback.snd (𝒱.f i) (𝒱.f j) ≫ (e j).inv ≫ (U j).ι := by
          simp only [Category.assoc]
  let g : Y ⟶ X := 𝒱.glueMorphisms (fun i => (e i).inv ≫ (U i).ι) hg_compat
  have hgf : g ≫ f = 𝟙 Y := by
    refine 𝒱.hom_ext _ _ fun i => ?_
    dsimp [g]
    rw [Scheme.Cover.ι_glueMorphisms_assoc]
    change (e i).inv ≫ (U i).ι ≫ f = (V i).ι ≫ 𝟙 Y
    rw [he i]
    simp
  have hfg : f ≫ g = 𝟙 X := by
    refine 𝒰.hom_ext _ _ fun i => ?_
    change ((U i).ι ≫ f) ≫ g = (U i).ι ≫ 𝟙 X
    have h_glue := Scheme.Cover.ι_glueMorphisms 𝒱 (fun j => (e j).inv ≫ (U j).ι) hg_compat i
    change (V i).ι ≫ g = (e i).inv ≫ (U i).ι at h_glue
    rw [he i, Category.assoc, h_glue]
    simp
  exact ⟨⟨g, hfg, hgf⟩⟩
