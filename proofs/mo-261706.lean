import OMAStatements.S_mo_261706

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_261706

universe u v

private lemma hom_ext {U R : Type u} [CommRing R] {α : CechCocycle2 U R}
    {M N : CocycleTwistedMod U R α} {f g : M ⟶ N}
    (h : ∀ u : U, f.app u = g.app u) : f = g := by
  cases f; cases g
  congr
  funext u
  exact h u

private lemma untwistEval_reflectsIsomorphisms (U R : Type u) [CommRing R] (α : CechCocycle2 U R) :
    (untwistEval U R α).ReflectsIsomorphisms := by
  refine ⟨fun {M N} f hf => ?_⟩
  have hpi : ∀ u : U, IsIso (f.app u) := fun u =>
    (Pi.eval (fun _ : U => ModuleCat.{u} R) u).map_isIso ((untwistEval U R α).map f)
  let g : N ⟶ M :=
    { app := fun u => inv (f.app u)
      comm := fun u v => by
        rw [IsIso.inv_comp_eq, ← Category.assoc, f.comm u v, Category.assoc,
          IsIso.hom_inv_id, Category.comp_id] }
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply hom_ext; intro u; exact IsIso.hom_inv_id (f.app u)
  · apply hom_ext; intro u; exact IsIso.inv_hom_id (f.app u)

private noncomputable def twistedCoprodObj {U R : Type u} [CommRing R] {α : CechCocycle2 U R}
    {I : Type u} (F : Discrete I ⥤ CocycleTwistedMod U R α) :
    CocycleTwistedMod U R α where
  fiber u := ∐ fun i : I => (F.obj ⟨i⟩).fiber u
  trans u v :=
    { hom := Sigma.desc fun i => ((F.obj ⟨i⟩).trans u v).hom ≫ Sigma.ι (fun j => (F.obj ⟨j⟩).fiber v) i
      inv := Sigma.desc fun i => ((F.obj ⟨i⟩).trans u v).inv ≫ Sigma.ι (fun j => (F.obj ⟨j⟩).fiber u) i
      hom_inv_id := by
        apply Sigma.hom_ext; intro i
        rw [← Category.assoc, Sigma.ι_desc, Category.assoc, Sigma.ι_desc, Iso.hom_inv_id_assoc,
          Category.comp_id]
      inv_hom_id := by
        apply Sigma.hom_ext; intro i
        rw [← Category.assoc, Sigma.ι_desc, Category.assoc, Sigma.ι_desc, Iso.inv_hom_id_assoc,
          Category.comp_id] }
  trans_refl u := by
    apply Iso.ext
    apply Sigma.hom_ext; intro i
    simp [(F.obj ⟨i⟩).trans_refl u]
  trans_cocycle u v w := by
    apply Sigma.hom_ext; intro i
    rw [Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc, ← Category.assoc,
      (F.obj ⟨i⟩).trans_cocycle u v w]
    change (((α.val u v w : R) • ((F.obj ⟨i⟩).trans u w).hom) ≫
      Sigma.ι (fun j => (F.obj ⟨j⟩).fiber w) i) =
      Sigma.ι (fun j => (F.obj ⟨j⟩).fiber u) i ≫
        ((α.val u v w : R) • Sigma.desc fun j =>
          ((F.obj ⟨j⟩).trans u w).hom ≫ Sigma.ι (fun k => (F.obj ⟨k⟩).fiber w) j)
    rw [Linear.smul_comp, Linear.comp_smul, Sigma.ι_desc]

private noncomputable def twistedCoprodCocone {U R : Type u} [CommRing R] {α : CechCocycle2 U R}
    {I : Type u} (F : Discrete I ⥤ CocycleTwistedMod U R α) :
    Cocone F where
  pt := twistedCoprodObj F
  ι :=
    { app := fun j =>
        { app := fun u => Sigma.ι (fun k => (F.obj ⟨k⟩).fiber u) j.as
          comm := fun u v => by
            dsimp only [Functor.const_obj_obj, twistedCoprodObj]
            rw [Sigma.ι_desc] }
      naturality := fun j1 j2 h => by
        cases j1 with | mk i1 =>
        cases j2 with | mk i2 =>
        have hij : i1 = i2 := Discrete.eq_of_hom h
        subst hij
        have h' : h = 𝟙 (Discrete.mk i1) := Subsingleton.elim _ _
        subst h'
        simp }

private noncomputable def isColimitTwistedCoprod {U R : Type u} [CommRing R]
    {α : CechCocycle2 U R} {I : Type u} (F : Discrete I ⥤ CocycleTwistedMod U R α) :
    IsColimit (twistedCoprodCocone F) where
  desc s :=
    { app := fun u => Sigma.desc fun i => (s.ι.app ⟨i⟩).app u
      comm := fun u v => by
        dsimp only [twistedCoprodCocone, twistedCoprodObj]
        apply Sigma.hom_ext; intro i
        rw [Sigma.ι_desc_assoc, Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc]
        exact (s.ι.app ⟨i⟩).comm u v }
  fac s j := by
    cases j with | mk i =>
    apply hom_ext; intro u
    change Sigma.ι (fun k => (F.obj ⟨k⟩).fiber u) i ≫
      Sigma.desc (fun k => ((s.ι.app ⟨k⟩).app u : (F.obj ⟨k⟩).fiber u ⟶ s.pt.fiber u)) =
      (s.ι.app ⟨i⟩).app u
    exact Sigma.ι_desc _ i
  uniq s m hm := by
    apply hom_ext; intro u
    apply Sigma.hom_ext; intro i
    rw [Sigma.ι_desc]
    exact congrArg (fun k => k.app u) (hm ⟨i⟩)

private theorem hasColimitsOfShape_twisted (U R : Type u) [CommRing R]
    (α : CechCocycle2 U R) (I : Type u) :
    HasColimitsOfShape (Discrete I) (CocycleTwistedMod U R α) where
  has_colimit F := ⟨⟨twistedCoprodCocone F, isColimitTwistedCoprod F⟩⟩

private lemma untwistEval_preservesColimitsOfShape (U R : Type u) [CommRing R]
    (α : CechCocycle2 U R) (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (untwistEval U R α) := by
  have := hasColimitsOfShape_twisted U R α I
  refine ⟨fun {F} => preservesColimit_of_preserves_colimit_cocone (isColimitTwistedCoprod F) ?_⟩
  refine
    { desc := fun s u => Sigma.desc fun i => s.ι.app ⟨i⟩ u
      fac := fun s j => by
        cases j with | mk i =>
        funext u
        exact Sigma.ι_desc (fun k => (s.ι.app ⟨k⟩ u : (F.obj ⟨k⟩).fiber u ⟶ s.pt u)) i
      uniq := fun s m hm => by
        funext u
        apply Sigma.hom_ext; intro i
        exact (congrFun (hm ⟨i⟩) u).trans
          (Sigma.ι_desc (fun k => (s.ι.app ⟨k⟩ u : (F.obj ⟨k⟩).fiber u ⟶ s.pt u)) i).symm }

private lemma preservesColimitsOfShape_of_adj {C D J : Type*} [Category C] [Category D]
    [Category J] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) :
    PreservesColimitsOfShape J L := by
  refine ⟨fun {F} => ⟨fun {c} hc => ⟨?_⟩⟩⟩
  let toCocone : ∀ (s : Cocone (F ⋙ L)), Cocone F := fun s =>
    { pt := R.obj s.pt
      ι :=
        { app := fun j => adj.homEquiv (F.obj j) s.pt (s.ι.app j)
          naturality := fun j1 j2 f => by
            dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
            rw [Category.comp_id, ← adj.homEquiv_naturality_left]
            exact congrArg (adj.homEquiv (F.obj j1) s.pt) (s.w f) } }
  refine
    { desc := fun s => (adj.homEquiv c.pt s.pt).symm (hc.desc (toCocone s))
      fac := fun s j => by
        apply (adj.homEquiv (F.obj j) s.pt).injective
        dsimp only [Functor.mapCocone_ι_app]
        rw [adj.homEquiv_naturality_left, Equiv.apply_symm_apply]
        exact hc.fac (toCocone s) j
      uniq := fun s m hm => by
        apply (adj.homEquiv c.pt s.pt).injective
        rw [Equiv.apply_symm_apply]
        apply hc.uniq (toCocone s)
        intro j
        dsimp only [Functor.mapCocone_ι_app] at hm
        rw [← adj.homEquiv_naturality_left, hm j] }

private lemma restrictScalars_preservesColimitsOfShape {R S : Type u} [Ring R] [Ring S]
    (f : R →+* S) (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (ModuleCat.restrictScalars.{u} f) :=
  preservesColimitsOfShape_of_adj (ModuleCat.restrictCoextendScalarsAdj.{u} f)

private noncomputable def piCoprodCocone {U R : Type u} [CommRing R] {I : Type u}
    (F : Discrete I ⥤ (U → ModuleCat.{u} R)) :
    Cocone F where
  pt u := ∐ fun i : I => F.obj ⟨i⟩ u
  ι :=
    { app := fun j u => Sigma.ι (fun k => F.obj ⟨k⟩ u) j.as
      naturality := fun j1 j2 h => by
        cases j1 with | mk i1 =>
        cases j2 with | mk i2 =>
        have hij : i1 = i2 := Discrete.eq_of_hom h
        subst hij
        have h' : h = 𝟙 (Discrete.mk i1) := Subsingleton.elim _ _
        subst h'
        simp }

private noncomputable def isColimitPiCoprod {U R : Type u} [CommRing R] {I : Type u}
    (F : Discrete I ⥤ (U → ModuleCat.{u} R)) :
    IsColimit (piCoprodCocone F) where
  desc s u := Sigma.desc fun i => s.ι.app ⟨i⟩ u
  fac s j := by
    cases j with | mk i =>
    funext u
    exact Sigma.ι_desc (fun k => (s.ι.app ⟨k⟩ u : F.obj ⟨k⟩ u ⟶ s.pt u)) i
  uniq s m hm := by
    funext u
    apply Sigma.hom_ext; intro i
    exact (congrFun (hm ⟨i⟩) u).trans
      (Sigma.ι_desc (fun k => (s.ι.app ⟨k⟩ u : F.obj ⟨k⟩ u ⟶ s.pt u)) i).symm

private lemma untwistedCoverPushforward_preservesColimitsOfShape (U : Type u)
    {R S : Type u} [CommRing R] [CommRing S] (ρ : R →+* S) (I : Type u) :
    PreservesColimitsOfShape (Discrete I) (untwistedCoverPushforward U ρ) := by
  have : PreservesColimitsOfShape (Discrete I) (ModuleCat.restrictScalars.{u} ρ) :=
    restrictScalars_preservesColimitsOfShape ρ I
  refine ⟨fun {F} => preservesColimit_of_preserves_colimit_cocone (isColimitPiCoprod F) ?_⟩
  have hcol : ∀ u : U,
      IsColimit ((ModuleCat.restrictScalars.{u} ρ).mapCocone
        (Cofan.mk (∐ fun i : I => F.obj ⟨i⟩ u) (Sigma.ι fun i : I => F.obj ⟨i⟩ u))) :=
    fun u => isColimitOfPreserves (ModuleCat.restrictScalars.{u} ρ)
      (coproductIsCoproduct fun i : I => F.obj ⟨i⟩ u)
  let mkCocone : ∀ (s : Cocone (F ⋙ untwistedCoverPushforward U ρ)) (u : U),
      Cocone ((Discrete.functor fun b : I => F.obj ⟨b⟩ u) ⋙ ModuleCat.restrictScalars.{u} ρ) :=
    fun s u =>
      { pt := s.pt u
        ι :=
          { app := fun j => s.ι.app j u
            naturality := fun j1 j2 h => by
              cases j1 with | mk i1 =>
              cases j2 with | mk i2 =>
              have hij : i1 = i2 := Discrete.eq_of_hom h
              subst hij
              have h' : h = 𝟙 (Discrete.mk i1) := Subsingleton.elim _ _
              subst h'
              simp
              change 𝟙 _ ≫ (s.ι.app ⟨i1⟩ u : (ModuleCat.restrictScalars.{u} ρ).obj (F.obj ⟨i1⟩ u) ⟶ s.pt u) =
                (s.ι.app ⟨i1⟩ u : (ModuleCat.restrictScalars.{u} ρ).obj (F.obj ⟨i1⟩ u) ⟶ s.pt u) ≫ 𝟙 _
              rw [Category.id_comp, Category.comp_id] } }
  refine
    { desc := fun s u => (hcol u).desc (mkCocone s u)
      fac := fun s j => by
        cases j with | mk i =>
        funext u
        exact (hcol u).fac (mkCocone s u) ⟨i⟩
      uniq := fun s m hm => by
        funext u
        exact (hcol u).uniq (mkCocone s u) (m u) (fun j => by
          cases j with | mk i => exact congrFun (hm ⟨i⟩) u) }

private noncomputable def restrictScalarsSquareIso {R S A B : Type u}
    [Ring R] [Ring S] [Ring A] [Ring B]
    (φ : R →+* S) (ηR : R →+* A) (ηS : S →+* B) (ψ : A →+* B)
    (hsq : ψ.comp ηR = ηS.comp φ) :
    ModuleCat.restrictScalars.{u} ψ ⋙ ModuleCat.restrictScalars.{u} ηR ≅
      ModuleCat.restrictScalars.{u} ηS ⋙ ModuleCat.restrictScalars.{u} φ :=
  NatIso.ofComponents
    (fun M =>
      { hom := ModuleCat.ofHom
          (X := (ModuleCat.restrictScalars.{u} ηR).obj ((ModuleCat.restrictScalars.{u} ψ).obj M))
          (Y := (ModuleCat.restrictScalars.{u} φ).obj ((ModuleCat.restrictScalars.{u} ηS).obj M))
          { toFun := fun x => x
            map_add' := fun _ _ => rfl
            map_smul' := fun r x => by
              have hr : ψ (ηR r) = ηS (φ r) := RingHom.congr_fun hsq r
              let x' : M := x
              exact congrArg (fun b : B => b • x') hr }
        inv := ModuleCat.ofHom
          (X := (ModuleCat.restrictScalars.{u} φ).obj ((ModuleCat.restrictScalars.{u} ηS).obj M))
          (Y := (ModuleCat.restrictScalars.{u} ηR).obj ((ModuleCat.restrictScalars.{u} ψ).obj M))
          { toFun := fun x => x
            map_add' := fun _ _ => rfl
            map_smul' := fun r x => by
              have hr : ηS (φ r) = ψ (ηR r) := (RingHom.congr_fun hsq r).symm
              let x' : M := x
              exact congrArg (fun b : B => b • x') hr }
        hom_inv_id := rfl
        inv_hom_id := rfl })
    (fun _ => rfl)

end OMA.S_mo_261706

open OMA.S_mo_261706 in
theorem OMA.solution : type_of% @OMA.S_mo_261706.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro DXα DYβ DXU DU _ _ _ _ I _ _ Rf RfU uY uX _ _ _ _ ⟨e⟩
    have href : ReflectsColimitsOfShape (Discrete I) uY :=
      reflectsColimitsOfShape_of_reflectsIsomorphisms
    have hcomp : PreservesColimitsOfShape (Discrete I) (Rf ⋙ uY) :=
      preservesColimitsOfShape_of_natIso e.symm
    have hRf : PreservesColimitsOfShape (Discrete I) Rf :=
      preservesColimitsOfShape_of_reflects_of_preserves Rf uY
    refine ⟨href, hRf, fun F => ?_⟩
    have hc : IsColimit (Rf.mapCocone (Cofan.mk (∐ F) (Sigma.ι F))) :=
      isColimitOfPreserves Rf (coproductIsCoproduct F)
    let targetCocone : Cocone (Discrete.functor F ⋙ Rf) :=
      { pt := ∐ fun i => Rf.obj (F i)
        ι :=
          { app := fun j => Sigma.ι (fun i => Rf.obj (F i)) j.as
            naturality := fun j1 j2 h => by
              cases j1 with | mk i1 =>
              cases j2 with | mk i2 =>
              have hij : i1 = i2 := Discrete.eq_of_hom h
              subst hij
              have h' : h = 𝟙 (Discrete.mk i1) := Subsingleton.elim _ _
              subst h'
              simp } }
    refine ⟨⟨hc.desc targetCocone, ?_, ?_⟩⟩
    · apply Sigma.hom_ext; intro i
      rw [← Category.assoc, Sigma.ι_desc, Category.comp_id]
      exact hc.fac targetCocone ⟨i⟩
    · apply hc.hom_ext; intro j
      cases j with | mk i =>
      rw [← Category.assoc, hc.fac targetCocone ⟨i⟩, Sigma.ι_desc]
      exact (Category.comp_id (Rf.map (Sigma.ι F i))).symm
  · intro R S A B _ _ _ _ φ ηR ηS ψ I hsq
    refine ⟨inferInstance, restrictScalars_preservesColimitsOfShape ηR I,
      ⟨restrictScalarsSquareIso φ ηR ηS ψ hsq⟩, restrictScalars_preservesColimitsOfShape ψ I⟩
  · intro U R S _ _ ρ α I
    have href : (untwistEval U R α).ReflectsIsomorphisms :=
      untwistEval_reflectsIsomorphisms U R α
    have hcol : HasColimitsOfShape (Discrete I) (CocycleTwistedMod U R α) :=
      hasColimitsOfShape_twisted U R α I
    have hcolS : HasColimitsOfShape (Discrete I) (CocycleTwistedMod U S (α.map ρ)) :=
      hasColimitsOfShape_twisted U S (α.map ρ) I
    have hpres : PreservesColimitsOfShape (Discrete I) (untwistEval U R α) :=
      untwistEval_preservesColimitsOfShape U R α I
    have hpresS : PreservesColimitsOfShape (Discrete I) (untwistEval U S (α.map ρ)) :=
      untwistEval_preservesColimitsOfShape U S (α.map ρ) I
    have hpresU : PreservesColimitsOfShape (Discrete I) (untwistedCoverPushforward U ρ) :=
      untwistedCoverPushforward_preservesColimitsOfShape U ρ I
    have hbc : twistedPushforward ρ α ⋙ untwistEval U R α ≅
        untwistEval U S (α.map ρ) ⋙ untwistedCoverPushforward U ρ :=
      Iso.refl _
    have hrefCol : ReflectsColimitsOfShape (Discrete I) (untwistEval U R α) :=
      reflectsColimitsOfShape_of_reflectsIsomorphisms
    have hcomp : PreservesColimitsOfShape (Discrete I)
        (twistedPushforward ρ α ⋙ untwistEval U R α) :=
      preservesColimitsOfShape_of_natIso hbc.symm
    have hpush : PreservesColimitsOfShape (Discrete I) (twistedPushforward ρ α) :=
      preservesColimitsOfShape_of_reflects_of_preserves
        (twistedPushforward ρ α) (untwistEval U R α)
    exact ⟨href, ⟨hcol⟩, hpres, ⟨hbc⟩, hpush⟩
