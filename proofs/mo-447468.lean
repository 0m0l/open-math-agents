import OMAStatements.S_mo_447468
import Mathlib

open CategoryTheory CategoryTheory.Limits OMA.S_mo_447468

private lemma preservesCoproducts_of_compactGen
    {C D : Type} [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D]
    [HasColimitsOfSize.{0, 0} C] [HasColimitsOfSize.{0, 0} D]
    (L : C ⥤ D) (R : D ⥤ C) [L.Additive] [R.Additive] (adj : L ⊣ R)
    {ι : Type} (G : ι → C)
    (hGc : ∀ i : ι, IsCompactObj (G i)) (hGgen : IsGeneratingFamily G)
    (hLGc : ∀ i : ι, IsCompactObj (L.obj (G i)))
    (J : Type) : PreservesColimitsOfShape (Discrete.{0} J) R := by
  classical
  have hobj : ∀ (F : Discrete.{0} J ⥤ D), PreservesColimit F R := by
    intro F
    let X : J → D := fun j => F.obj ⟨j⟩
    have hnat_iso : Discrete.functor X ≅ F := Discrete.natIso fun ⟨j⟩ => Iso.refl _
    suffices PreservesColimit (Discrete.functor X) R by
      exact preservesColimit_of_iso_diagram R hnat_iso
    let can : ∐ (fun j => R.obj (X j)) ⟶ R.obj (∐ X) :=
      Sigma.desc fun j => R.map (Sigma.ι X j)
    have hcan_iso : IsIso can := by
      apply hGgen can
      intro i
      let e1 := compactMap (G i) (fun j => R.obj (X j))
      let e2 := compactMap (L.obj (G i)) X
      let eAdjDom : (Π₀ j : J, G i ⟶ R.obj (X j)) →+ (Π₀ j : J, L.obj (G i) ⟶ X j) :=
        DFinsupp.liftAddHom fun j =>
          { toFun := fun g => DFinsupp.single j ((adj.homEquiv (G i) (X j)).symm g)
            map_zero' := by
              have hz : (adj.homEquiv (G i) (X j)).symm 0 = 0 := by
                rw [Adjunction.homEquiv_counit]; simp
              rw [hz, DFinsupp.single_zero]
            map_add' := fun g₁ g₂ => by
              have ha : (adj.homEquiv (G i) (X j)).symm (g₁ + g₂) =
                  (adj.homEquiv (G i) (X j)).symm g₁ + (adj.homEquiv (G i) (X j)).symm g₂ := by
                rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit,
                  Adjunction.homEquiv_counit, Functor.map_add, Preadditive.add_comp]
              rw [ha, DFinsupp.single_add] }
      let eAdjDomInv : (Π₀ j : J, L.obj (G i) ⟶ X j) →+ (Π₀ j : J, G i ⟶ R.obj (X j)) :=
        DFinsupp.liftAddHom fun j =>
          { toFun := fun h => DFinsupp.single j (adj.homEquiv (G i) (X j) h)
            map_zero' := by
              have hz : adj.homEquiv (G i) (X j) 0 = 0 := by
                rw [Adjunction.homEquiv_unit]; simp
              rw [hz, DFinsupp.single_zero]
            map_add' := fun h₁ h₂ => by
              have ha : adj.homEquiv (G i) (X j) (h₁ + h₂) =
                  adj.homEquiv (G i) (X j) h₁ + adj.homEquiv (G i) (X j) h₂ := by
                rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
                  Adjunction.homEquiv_unit, Functor.map_add, Preadditive.comp_add]
              rw [ha, DFinsupp.single_add] }
      have hAdjDom_bij : Function.Bijective eAdjDom := by
        refine Function.bijective_iff_has_inverse.mpr ⟨eAdjDomInv, ?_, ?_⟩
        · intro s
          have heq : eAdjDomInv.comp eAdjDom = AddMonoidHom.id _ := by
            apply DFinsupp.addHom_ext
            intro j g
            simp [eAdjDom, eAdjDomInv]
          exact congrArg (fun φ => φ s) heq
        · intro s
          have heq : eAdjDom.comp eAdjDomInv = AddMonoidHom.id _ := by
            apply DFinsupp.addHom_ext
            intro j h
            simp [eAdjDom, eAdjDomInv]
          exact congrArg (fun φ => φ s) heq
      let eAdjCod : (L.obj (G i) ⟶ ∐ X) →+ (G i ⟶ R.obj (∐ X)) :=
        { toFun := adj.homEquiv (G i) (∐ X)
          map_zero' := by rw [Adjunction.homEquiv_unit]; simp
          map_add' := fun h₁ h₂ => by
            rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
              Adjunction.homEquiv_unit, Functor.map_add, Preadditive.comp_add] }
      have hAdjCod_bij : Function.Bijective eAdjCod :=
        (adj.homEquiv (G i) (∐ X)).bijective
      let postCan : (G i ⟶ ∐ (fun j => R.obj (X j))) →+ (G i ⟶ R.obj (∐ X)) :=
        { toFun := fun f => f ≫ can
          map_zero' := by simp
          map_add' := fun f₁ f₂ => Preadditive.add_comp _ _ _ _ _ _ }
      have hsq : postCan.comp e1 = (eAdjCod.comp e2).comp eAdjDom := by
        apply DFinsupp.addHom_ext
        intro j g
        simp only [AddMonoidHom.comp_apply, postCan, e1, e2, eAdjDom, eAdjCod, compactMap,
          AddMonoidHom.coe_mk, ZeroHom.coe_mk, DFinsupp.liftAddHom_apply_single,
          Category.assoc, can, Sigma.ι_desc]
        rw [adj.homEquiv_naturality_right]
        simp
      have hcomp_bij : Function.Bijective (postCan ∘ e1) := by
        have hfun : (postCan ∘ e1) = (eAdjCod ∘ e2 ∘ eAdjDom) := by
          funext s
          exact congrArg (fun φ => φ s) hsq
        rw [hfun]
        exact hAdjCod_bij.comp ((hLGc i J X).comp hAdjDom_bij)
      exact (Function.Bijective.of_comp_iff postCan (hGc i J (fun j => R.obj (X j)))).mp hcomp_bij
    have : IsIso can := hcan_iso
    let cIso : Cocone (Discrete.functor (fun j => R.obj (X j))) :=
      Cofan.mk (R.obj (∐ X)) (fun j => R.map (Sigma.ι X j))
    let hcR : IsColimit cIso :=
      IsColimit.ofIsoColimit (coproductIsCoproduct (fun j => R.obj (X j)))
        (Cocone.ext (asIso can) (fun ⟨j⟩ => by simp [can, cIso]))
    let liftCocone (s : Cocone (Discrete.functor X ⋙ R)) :
        Cocone (Discrete.functor (fun j => R.obj (X j))) :=
      { pt := s.pt
        ι := { app := fun ⟨j⟩ => s.ι.app ⟨j⟩
               naturality := fun ⟨j₁⟩ ⟨j₂⟩ f => by
                 have h := Discrete.eq_of_hom f; subst h
                 have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf; simp } }
    have hMapColim : IsColimit (R.mapCocone (Cofan.mk (∐ X) (Sigma.ι X))) :=
      { desc := fun s => hcR.desc (liftCocone s)
        fac := fun s ⟨j⟩ => hcR.fac (liftCocone s) ⟨j⟩
        uniq := fun s m hm => hcR.uniq (liftCocone s) m fun ⟨j⟩ => hm ⟨j⟩ }
    exact preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct X) hMapColim
  exact { preservesColimit := hobj _ }

theorem OMA.solution : type_of% @OMA.S_mo_447468.main := by
  intro C D _ _ _ _ _ _ L R _ _ adj ι G
  refine ⟨?_, ?_, ?_⟩
  · exact fun hGc hGgen hLGc J =>
      preservesCoproducts_of_compactGen L R adj G hGc hGgen hLGc J
  · intro hcop hfin
    have : ∀ J : Type, PreservesColimitsOfShape (Discrete.{0} J) R := hcop
    have : PreservesFiniteColimits R := hfin
    have : PreservesColimitsOfShape WalkingParallelPair R :=
      hfin.preservesFiniteColimits WalkingParallelPair
    exact preservesColimits_of_preservesCoequalizers_and_coproducts R
  · intro hGc hGgen hLGc hstab
    have : ∀ J : Type, PreservesColimitsOfShape (Discrete.{0} J) R :=
      preservesCoproducts_of_compactGen L R adj G hGc hGgen hLGc
    have hlim : PreservesLimitsOfSize.{0, 0} R := adj.rightAdjoint_preservesLimits
    have hflim : PreservesFiniteLimits R :=
      { preservesFiniteLimits := fun J _ _ =>
          hlim.preservesLimitsOfShape (J := J) }
    have hfin : PreservesFiniteColimits R := hstab hflim
    have : PreservesColimitsOfShape WalkingParallelPair R :=
      hfin.preservesFiniteColimits WalkingParallelPair
    exact preservesColimits_of_preservesCoequalizers_and_coproducts R
