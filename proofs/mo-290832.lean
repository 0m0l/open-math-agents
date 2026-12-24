import OMAStatements.S_mo_290832

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_290832.main := by
  let X : TopCat.{0} := TopCat.of Bool
  let F : TopCat.Presheaf (Type) X :=
    { obj := fun U => PLift (U.unop ≠ ⊤)
      map := fun {U V} f =>
        TypeCat.ofHom (fun x => PLift.up (fun hv => x.down (top_le_iff.mp (hv ▸ f.unop.le))))
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let G : TopCat.Presheaf (Type) X :=
    { obj := fun _ => PUnit
      map := fun _ => 𝟙 PUnit
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  refine ⟨X, F, G, ?_, ?_⟩
  · let J := Opens.grothendieckTopology X
    let adj := sheafificationAdjunction J (Type)
    let L := presheafToSheaf J (Type)
    let f : F ⟶ G := { app := fun _ => TypeCat.ofHom (fun _ => PUnit.unit) }
    let S : Sheaf J (Type) := L.obj F
    let η : F ⟶ S.obj := adj.unit.app F
    let R : Sieve (⊤ : TopologicalSpace.Opens X) :=
      { arrows := fun U _ => U ≠ ⊤
        downward_closed := fun {U V} _ hU g hV =>
          hU (top_le_iff.mp (hV ▸ g.le)) }
    have hR : R ∈ J ⊤ := by
      intro x _
      refine ⟨⟨{x}, isOpen_discrete _⟩, homOfLE le_top, ?_, rfl⟩
      intro htop
      have hmem : (!x) ∈ (⟨{x}, isOpen_discrete _⟩ : TopologicalSpace.Opens X) := by
        rw [htop]; trivial
      change (!x) = x at hmem
      cases x <;> cases hmem
    let fam : Presieve.FamilyOfElements S.obj (R : Presieve (⊤ : TopologicalSpace.Opens X)) :=
      fun U _ hU => η.app (Opposite.op U) (PLift.up hU)
    have hfam : fam.Compatible := by
      intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
      have h1 := congrArg (fun k : F.obj (Opposite.op Y₁) ⟶ S.obj.obj (Opposite.op Z) =>
        k (PLift.up hf₁)) (η.naturality g₁.op)
      have h2 := congrArg (fun k : F.obj (Opposite.op Y₂) ⟶ S.obj.obj (Opposite.op Z) =>
        k (PLift.up hf₂)) (η.naturality g₂.op)
      dsimp [fam, F] at h1 h2 ⊢
      rw [← h1, ← h2]
    have hsheaf : Presieve.IsSheafFor S.obj (R : Presieve (⊤ : TopologicalSpace.Opens X)) :=
      (isSheaf_iff_isSheaf_of_type J S.obj).mp S.property R hR
    obtain ⟨s, hs, _⟩ := hsheaf fam hfam
    let g_pre : G ⟶ S.obj :=
      { app := fun U => TypeCat.ofHom (fun _ => S.obj.map (homOfLE (le_top : U.unop ≤ ⊤)).op s)
        naturality := fun {U V} i => by
          ext ⟨⟩
          dsimp [G]
          rw [← Functor.map_comp_apply]
          rfl }
    let inv : L.obj G ⟶ L.obj F := (adj.homEquiv G (L.obj F)).symm g_pre
    have hG_sheaf : Presheaf.IsSheaf J G := by
      rw [isSheaf_iff_isSheaf_of_type]
      intro U T _ x _
      exact ⟨PUnit.unit, fun _ _ _ => rfl, fun _ _ => rfl⟩
    let G_sh : Sheaf J (Type) := ⟨G, hG_sheaf⟩
    have hhom_inv : L.map f ≫ inv = 𝟙 (L.obj F) := by
      apply (adj.homEquiv F (L.obj F)).injective
      rw [adj.homEquiv_unit, adj.homEquiv_unit]
      ext U x
      have hU : U.unop ≠ ⊤ := x.down
      change (adj.unit.app F ≫ (L.map f ≫ inv).hom).app U x =
        (adj.unit.app F ≫ 𝟙 S.obj).app U x
      have h1 : (adj.unit.app F ≫ (L.map f ≫ inv).hom).app U x =
          (f ≫ (adj.unit.app G ≫ inv.hom)).app U x := by
        have hnat := congrArg (fun k => (k ≫ inv.hom).app U x) (adj.unit.naturality f)
        simpa using hnat.symm
      rw [h1]
      have h2 : adj.unit.app G ≫ inv.hom = g_pre := by
        have := (adj.homEquiv G (L.obj F)).apply_symm_apply g_pre
        simpa [adj.homEquiv_unit] using this
      rw [NatTrans.comp_app, types_comp_apply, h2]
      dsimp [f, g_pre]
      have := hs (homOfLE (le_top : U.unop ≤ ⊤)) hU
      have hx : x = PLift.up hU := rfl
      rw [hx]
      exact this
    have hinv_hom : inv ≫ L.map f = 𝟙 (L.obj G) := by
      have : IsIso (adj.counit.app G_sh) := inferInstance
      have hsub : ∀ a b : L.obj G ⟶ G_sh, a = b := by
        intro a b
        ext U x
      have h1 : (inv ≫ L.map f) ≫ adj.counit.app G_sh = 𝟙 (L.obj G) ≫ adj.counit.app G_sh :=
        hsub _ _
      exact (cancel_mono (adj.counit.app G_sh)).mp h1
    exact ⟨⟨L.map f, inv, hhom_inv, hinv_hom⟩⟩
  · exact ⟨fun e => (e.symm PUnit.unit).down rfl⟩
