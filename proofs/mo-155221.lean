import OMAStatements.S_mo_155221
import Mathlib

section

open CategoryTheory AlgebraicGeometry Limits Opposite

universe w u

namespace OMA.Bridge155221

open OMA.S_mo_155221

abbrev fppfOver (X : Scheme.{u}) : GrothendieckTopology (Over X) :=
  Scheme.fppfTopology.{u}.over X

abbrev AbSh (X : Scheme.{u}) :=
  Sheaf (fppfOver X) AddCommGrpCat.{w}

section Audit

variable {X Z : Scheme.{u}} (i : Z ⟶ X)

theorem mem_fppfOver_iff {T : Over X} (S : Sieve T) :
    S ∈ fppfOver X T ↔ Sieve.overEquiv T S ∈ Scheme.fppfTopology.{u} T.left :=
  Iff.rfl

instance fppfPrecoverage_hasIsos : Scheme.fppfPrecoverage.{u}.HasIsos where
  mem_coverings_of_isIso f _ := f.singleton_mem_fppfPrecoverage

theorem mem_fppfTopology_iff {T : Scheme.{u}} (S : Sieve T) :
    S ∈ Scheme.fppfTopology.{u} T ↔ ∃ R ∈ Scheme.fppfPrecoverage.{u} T, R ≤ S.arrows :=
  Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition

theorem ofArrows_mem_fppfPrecoverage_iff {T : Scheme.{u}} {ι : Type*} {Y : ι → Scheme.{u}}
    (f : ∀ j, Y j ⟶ T) :
    Presieve.ofArrows Y f ∈ Scheme.fppfPrecoverage.{u} T ↔
      (∀ x : T, ∃ j, x ∈ Set.range (f j)) ∧
        ∀ j, Flat (f j) ∧ LocallyOfFinitePresentation (f j) :=
  Scheme.ofArrows_mem_precoverage_iff _

end Audit

section Ulift

noncomputable abbrev uliftSh (X : Scheme.{u}) : AbSh.{u, u} X ⥤ AbSh.{u + 1, u} X :=
  sheafCompose (fppfOver X) AddCommGrpCat.uliftFunctor.{u + 1, u}

end Ulift

section SmallRefinement

def SmallRefinement (T : Scheme.{u}) : Prop :=
  ∃ (ι : Type u) (I : ι → Type u) (Y : ∀ c, I c → Scheme.{u}) (f : ∀ c j, Y c j ⟶ T),
    (∀ c, Sieve.ofArrows (Y c) (f c) ∈ Scheme.fppfTopology.{u} T) ∧
      ∀ S ∈ Scheme.fppfTopology.{u} T, ∃ c, ∀ j, S (f c j)

abbrev flatLFP : MorphismProperty Scheme.{u} := @Flat ⊓ @LocallyOfFinitePresentation

abbrev AffFppf (T : Scheme.{u}) := flatLFP.{u}.CostructuredArrow ⊤ Scheme.Spec T

instance flatLFP_respectsIso : flatLFP.{u}.RespectsIso :=
  MorphismProperty.RespectsIso.mk _
    (fun _ f hf =>
      have : Flat f := hf.1
      have : LocallyOfFinitePresentation f := hf.2
      ⟨inferInstance, inferInstance⟩)
    (fun _ f hf =>
      have : Flat f := hf.1
      have : LocallyOfFinitePresentation f := hf.2
      ⟨inferInstance, inferInstance⟩)

instance essentiallySmall_affFppf (T : Scheme.{u}) : EssentiallySmall.{u} (AffFppf T) :=
  essentiallySmall_costructuredArrow_Spec flatLFP fun _ _ g hg =>
    have : LocallyOfFinitePresentation g := hg.2
    inferInstance

theorem smallRefinement_flatLFP (T : Scheme.{u}) :
    ∃ (ι : Type u) (I : ι → Type u) (Y : ∀ c, I c → Scheme.{u}) (f : ∀ c j, Y c j ⟶ T),
      (∀ c j, Flat (f c j) ∧ LocallyOfFinitePresentation (f c j)) ∧
        (∀ c, Sieve.ofArrows (Y c) (f c) ∈ Scheme.fppfTopology.{u} T) ∧
          ∀ S ∈ Scheme.fppfTopology.{u} T, ∃ c, ∀ j, S (f c j) := by
  let ob : SmallModel.{u} (AffFppf T) → AffFppf T := (equivSmallModel.{u} (AffFppf T)).inverse.obj
  refine ⟨{c : Set (SmallModel.{u} (AffFppf T)) //
      Sieve.ofArrows (fun m : c => Scheme.Spec.obj (ob m).left) (fun m => (ob m).hom) ∈
        Scheme.fppfTopology.{u} T},
    fun c => c.1, fun _ m => Scheme.Spec.obj (ob m).left, fun _ m => (ob m).hom,
    fun _ m => ⟨(ob m).prop.1, (ob m).prop.2⟩, fun c => c.2, fun S hS => ?_⟩
  obtain ⟨R, hR, hRS⟩ := (mem_fppfTopology_iff S).1 hS
  refine ⟨⟨{m | S (ob m).hom}, ?_⟩, fun m => m.2⟩
  refine Precoverage.generate_mem_toGrothendieck
    ((ofArrows_mem_fppfPrecoverage_iff _).2 ⟨fun t => ?_, fun m => ⟨(ob m).prop.1, (ob m).prop.2⟩⟩)
  obtain ⟨Y', g, hg, y, rfl⟩ :=
    (Presieve.mem_comap_jointlySurjectivePrecoverage_iff (F := Scheme.forget)).1 hR.1 t
  have hPg : flatLFP g := hR.2 hg
  have : Flat g := hPg.1
  have : LocallyOfFinitePresentation g := hPg.2
  obtain ⟨_, ⟨V, hV₀, rfl⟩, hyV, -⟩ :=
    Y'.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  have hV : IsAffineOpen V := hV₀
  let A : AffFppf T :=
    MorphismProperty.CostructuredArrow.mk ⊤ (A := op Γ(Y', V)) (hV.fromSpec ≫ g)
      ⟨inferInstance, inferInstance⟩
  let e := (equivSmallModel.{u} (AffFppf T)).unitIso.app A
  have hw : Scheme.Spec.map e.inv.left ≫ A.hom =
      (ob ((equivSmallModel.{u} (AffFppf T)).functor.obj A)).hom := by
    simpa using e.inv.w
  have hiso : Scheme.Spec.map e.hom.left ≫ Scheme.Spec.map e.inv.left = 𝟙 _ := by
    rw [← Functor.map_comp, ← MorphismProperty.Comma.comp_left, e.hom_inv_id]
    simp
  refine ⟨⟨(equivSmallModel.{u} (AffFppf T)).functor.obj A, ?_⟩, ?_⟩
  · show S (ob _).hom
    rw [← hw]
    exact S.downward_closed (S.downward_closed (hRS _ _ hg) hV.fromSpec) _
  · obtain ⟨y', rfl⟩ : (y : Y') ∈ Set.range hV.fromSpec := by
      rw [hV.range_fromSpec]
      exact hyV
    refine ⟨Scheme.Spec.map e.hom.left y', ?_⟩
    calc (ob ((equivSmallModel.{u} (AffFppf T)).functor.obj A)).hom
          (Scheme.Spec.map e.hom.left y')
        = (Scheme.Spec.map e.hom.left ≫ Scheme.Spec.map e.inv.left ≫ A.hom) y' := by
          rw [← hw]
          exact (Scheme.Hom.comp_apply _ _ _).symm
      _ = A.hom y' := by rw [reassoc_of% hiso]
      _ = g (hV.fromSpec y') := Scheme.Hom.comp_apply _ _ _

theorem smallRefinement (T : Scheme.{u}) : SmallRefinement T :=
  let ⟨ι, I, Y, f, _, h₁, h₂⟩ := smallRefinement_flatLFP T
  ⟨ι, I, Y, f, h₁, h₂⟩

end SmallRefinement

section Sheafify

variable {X : Scheme.{u}}

theorem small_sections_of_isLocallySurjective (P : (Over X)ᵒᵖ ⥤ AddCommGrpCat.{u})
    {Q : AbSh.{u + 1, u} X} (π : P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u} ⟶ Q.obj)
    [Presheaf.IsLocallySurjective (fppfOver X) π] (T : Over X) :
    Small.{u} (Q.obj.obj (op T)) := by
  obtain ⟨ι, I, Y, f, hcov, hall⟩ := smallRefinement T.left
  let Pt := Σ c : ι, ∀ j : I c, P.obj (op (Over.mk (f c j ≫ T.hom)))
  let R : Pt → Q.obj.obj (op T) → Prop := fun p x =>
    ∀ j : I p.1, π.app (op (Over.mk (f p.1 j ≫ T.hom))) (ULift.up (p.2 j)) =
      Q.obj.map (Over.homMk (f p.1 j) : Over.mk (f p.1 j ≫ T.hom) ⟶ T).op x
  have hex : ∀ x, ∃ p, R p x := fun x => by
    obtain ⟨c, hc⟩ := hall _ (Presheaf.imageSieve_mem (fppfOver X) π (U := op T) x)
    choose t ht using fun j => (Sieve.overEquiv_iff _ _).1 (hc j)
    exact ⟨⟨c, fun j => (t j).down⟩, ht⟩
  have huniq : ∀ p x y, R p x → R p y → x = y := fun p x y hx hy => by
    have hS : (Sieve.overEquiv T).symm (Sieve.ofArrows (Y p.1) (f p.1)) ∈ fppfOver X T :=
      GrothendieckTopology.overEquiv_symm_mem_over _ _ _ (hcov p.1)
    refine ((((isSheaf_iff_isSheaf_of_type _ _).1
      ((sheafCompose (fppfOver X) (forget AddCommGrpCat.{u + 1})).obj Q).property).isSeparated
        _ hS).ext ?_)
    intro T'' k hk
    obtain ⟨j, a, hk⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 ((Sieve.overEquiv_symm_iff _ _).1 hk)
    have ha : a ≫ (Over.mk (f p.1 j ≫ T.hom)).hom = T''.hom := by
      rw [← Over.w k, hk, Category.assoc]
      rfl
    have hk' : k = Over.homMk a ha ≫
        (Over.homMk (f p.1 j) : Over.mk (f p.1 j ≫ T.hom) ⟶ T) := by
      ext
      simpa using hk
    have key := congrArg (Q.obj.map (Over.homMk a ha : T'' ⟶ Over.mk (f p.1 j ≫ T.hom)).op)
      ((hx j).symm.trans (hy j))
    show Q.obj.map k.op x = Q.obj.map k.op y
    rw [hk', op_comp, Functor.map_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply]
    exact key
  let g : {p : Pt // ∃ x, R p x} → Q.obj.obj (op T) := fun p => p.2.choose
  have hg : Function.Surjective g := fun x => by
    obtain ⟨p, hp⟩ := hex x
    exact ⟨⟨p, x, hp⟩, huniq p _ _ (Exists.choose_spec (⟨x, hp⟩ : ∃ x, R p x)) hp⟩
  exact small_of_surjective hg

theorem exists_iso_uliftSh_of_small (Q : AbSh.{u + 1, u} X)
    (hQ : ∀ T : Over X, Small.{u} (Q.obj.obj (op T))) :
    ∃ Q₀ : AbSh.{u, u} X, Nonempty ((uliftSh X).obj Q₀ ≅ Q) := by
  have hG : ∀ T : (Over X)ᵒᵖ, AddCommGrpCat.uliftFunctor.{u + 1, u}.essImage (Q.obj.obj T) :=
    fun T => by
      have := hQ T.unop
      exact ⟨AddCommGrpCat.of (Shrink.{u} (Q.obj.obj T)),
        ⟨(AddEquiv.ulift.trans Shrink.addEquiv).toAddCommGrpIso⟩⟩
  have hF₀ : Presheaf.IsSheaf (fppfOver X)
      (Functor.essImage.liftFunctor Q.obj AddCommGrpCat.uliftFunctor.{u + 1, u} hG) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ AddCommGrpCat.uliftFunctor.{u + 1, u}
      ((Presheaf.isSheaf_of_iso_iff (Functor.essImage.liftFunctorCompIso _ _ hG)).2 Q.property)
  exact ⟨⟨_, hF₀⟩, ⟨ObjectProperty.isoMk _ (Functor.essImage.liftFunctorCompIso _ _ hG)⟩⟩

theorem essImage_uliftSh_sheafify (P : (Over X)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (uliftSh X).essImage ((presheafToSheaf (fppfOver X) AddCommGrpCat.{u + 1}).obj
      (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})) :=
  exists_iso_uliftSh_of_small _ (small_sections_of_isLocallySurjective P
    (toSheafify (fppfOver X) (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})))

variable (X) in

noncomputable def sheafifyU : ((Over X)ᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ AbSh.{u, u} X :=
  Functor.essImage.liftFunctor
    ((Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{u + 1, u} ⋙
      presheafToSheaf (fppfOver X) AddCommGrpCat.{u + 1})
    (uliftSh X) essImage_uliftSh_sheafify

variable (X) in

noncomputable def sheafifyUAdj :
    sheafifyU X ⊣ sheafToPresheaf (fppfOver X) AddCommGrpCat.{u} :=
  (sheafificationAdjunction (fppfOver X) AddCommGrpCat.{u + 1}).restrictFullyFaithful
    (AddCommGrpCat.uliftFunctorFullyFaithful.whiskeringRight _)
    (fullyFaithfulSheafCompose (fppfOver X) AddCommGrpCat.uliftFunctorFullyFaithful)
    (Functor.essImage.liftFunctorCompIso _ _ _).symm
    (Iso.refl _)

instance preservesFiniteLimits_sheafifyU : PreservesFiniteLimits (sheafifyU X) := by
  have h₁ : PreservesFiniteLimits
      ((Functor.whiskeringRight (Over X)ᵒᵖ _ _).obj AddCommGrpCat.uliftFunctor.{u + 1, u}) :=
    ⟨fun J _ _ => inferInstance⟩
  have h₂ : PreservesFiniteLimits (sheafifyU X ⋙ uliftSh X) :=
    preservesFiniteLimits_of_natIso (Functor.essImage.liftFunctorCompIso _ _ _).symm
  have hr : ReflectsLimitsOfSize.{0, 0} (uliftSh X) := fullyFaithful_reflectsLimits _
  exact ⟨fun J _ _ =>
    have : ReflectsLimitsOfShape J (uliftSh X) := hr.reflectsLimitsOfShape
    preservesLimitsOfShape_of_reflects_of_preserves (sheafifyU X) (uliftSh X)⟩

instance hasSheafify_fppfOver (X : Scheme.{u}) : HasSheafify (fppfOver X) AddCommGrpCat.{u} :=
  HasSheafify.mk' _ _ (sheafifyUAdj X)

end Sheafify

section FreeGroup

theorem eqOn_support_of_mapDomain_eq {A B : Type*} (f g : A → B) (r : B → A)
    (hf : Function.LeftInverse r f) (hg : Function.LeftInverse r g) (c : A →₀ ℤ)
    (h : c.mapDomain f = c.mapDomain g) : ∀ a ∈ c.support, f a = g a := by
  classical
  intro a ha
  have h1 : (c.mapDomain f) (f a) = c a := Finsupp.mapDomain_apply hf.injective c a
  have h2 : (c.mapDomain g) (f a) ≠ 0 := by
    rw [← h, h1]
    exact Finsupp.mem_support_iff.mp ha
  have h3 : f a ∈ (c.mapDomain g).support := Finsupp.mem_support_iff.mpr h2
  obtain ⟨a', -, ha'⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h3)
  have haa : a' = a := by
    have := congrArg r ha'
    rwa [hg a', hf a] at this
  subst haa
  exact ha'.symm

end FreeGroup

section FppfFree

variable {X : Scheme.{u}}

theorem exists_locallyBijective_to_sheaf (P : (Over X)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    ∃ (Q₀ : AbSh.{u, u} X) (θ : P ⟶ Q₀.obj) (μ : Q₀.obj ⟶ sheafify (fppfOver X) P),
      Presheaf.IsLocallyInjective (fppfOver X) θ ∧ Presheaf.IsLocallySurjective (fppfOver X) θ ∧
        θ ≫ μ = toSheafify (fppfOver X) P := by
  obtain ⟨Q₀, ⟨e⟩⟩ := essImage_uliftSh_sheafify P
  have hFF : ((Functor.whiskeringRight (Over X)ᵒᵖ AddCommGrpCat.{u} AddCommGrpCat.{u + 1}).obj
      AddCommGrpCat.uliftFunctor.{u + 1, u}).FullyFaithful :=
    AddCommGrpCat.uliftFunctorFullyFaithful.whiskeringRight _
  let θ' : P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u} ⟶
      Q₀.obj ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u} :=
    toSheafify (fppfOver X) (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}) ≫ e.inv.hom
  have hθ : Functor.whiskerRight (hFF.preimage θ') AddCommGrpCat.uliftFunctor.{u + 1, u} = θ' :=
    hFF.map_preimage θ'
  have hsheaf : Presheaf.IsSheaf (fppfOver X)
      (sheafify (fppfOver X) P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}) :=
    ((uliftSh X).obj ((presheafToSheaf (fppfOver X) AddCommGrpCat.{u}).obj P)).property
  let μ' : Q₀.obj ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u} ⟶
      sheafify (fppfOver X) P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u} :=
    e.hom.hom ≫ sheafifyLift (fppfOver X)
      (Functor.whiskerRight (toSheafify (fppfOver X) P) AddCommGrpCat.uliftFunctor.{u + 1, u})
      hsheaf
  refine ⟨Q₀, hFF.preimage θ', hFF.preimage μ', ⟨fun {U} x y hxy => ?_⟩, ⟨fun {U} q => ?_⟩, ?_⟩
  · 
    have h2 : θ'.app U (ULift.up x) = θ'.app U (ULift.up y) := by
      rw [← hθ]
      exact congrArg ULift.up hxy
    have key : ∀ z, e.hom.hom.app U (θ'.app U z) =
        (toSheafify (fppfOver X) (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).app U z := fun z =>
      congrArg (fun f => f.hom.app U
        ((toSheafify (fppfOver X) (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})).app U z))
        e.inv_hom_id
    have h3 := (key (ULift.up x)).symm.trans
      ((congrArg (e.hom.hom.app U) h2).trans (key (ULift.up y)))
    refine (fppfOver X).superset_covering ?_ (Presheaf.equalizerSieve_mem (fppfOver X) _ _ _ h3)
    intro V f hf
    exact congrArg ULift.down hf
  · 
    refine (fppfOver X).superset_covering ?_ (Presheaf.imageSieve_mem (fppfOver X)
      (toSheafify (fppfOver X) (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}))
      (e.hom.hom.app (op U) (ULift.up q)))
    rintro V f ⟨t', ht'⟩
    refine ⟨t'.down, ?_⟩
    have a2 := NatTrans.naturality_apply e.inv.hom f.op (e.hom.hom.app (op U) (ULift.up q))
    have a3 : e.inv.hom.app (op U) (e.hom.hom.app (op U) (ULift.up q)) = ULift.up q :=
      congrArg (fun g => g.hom.app (op U) (ULift.up q)) e.hom_inv_id
    have h1 : θ'.app (op V) t' =
        (Q₀.obj ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}).map f.op (ULift.up q) :=
      (congrArg (e.inv.hom.app (op V)) ht').trans (a2.trans (congrArg _ a3))
    have h2 : (Functor.whiskerRight (hFF.preimage θ')
        AddCommGrpCat.uliftFunctor.{u + 1, u}).app (op V) t' = θ'.app (op V) t' :=
      congrArg (fun g => g.app (op V) t') hθ
    exact congrArg ULift.down (h2.trans h1)
  · 
    apply hFF.map_injective
    rw [Functor.map_comp, hFF.map_preimage, hFF.map_preimage]
    have hid : e.inv.hom ≫ e.hom.hom = 𝟙 _ := congrArg (fun g => g.hom) e.inv_hom_id
    show (toSheafify (fppfOver X) (P ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}) ≫ e.inv.hom) ≫
      (e.hom.hom ≫ sheafifyLift (fppfOver X) _ hsheaf) = _
    rw [Category.assoc, ← Category.assoc e.inv.hom, hid, Category.id_comp]
    exact toSheafify_sheafifyLift _ _ _

instance isLocallyInjective_toSheafify_fppfOver (P : (Over X)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Presheaf.IsLocallyInjective (fppfOver X) (toSheafify (fppfOver X) P) := by
  obtain ⟨Q₀, θ, -, hθ, -, -⟩ := exists_locallyBijective_to_sheaf P
  refine ⟨fun {U} x y hxy => Presheaf.equalizerSieve_mem (fppfOver X) θ x y ?_⟩
  have hfac : ∀ z, (sheafifyLift (fppfOver X) θ Q₀.property).app U
      ((toSheafify (fppfOver X) P).app U z) = θ.app U z := fun z =>
    congrArg (fun f => f.app U z) (toSheafify_sheafifyLift (fppfOver X) θ Q₀.property)
  rw [← hfac x, ← hfac y, hxy]

instance isLocallySurjective_toSheafify_fppfOver (P : (Over X)ᵒᵖ ⥤ AddCommGrpCat.{u}) :
    Presheaf.IsLocallySurjective (fppfOver X) (toSheafify (fppfOver X) P) := by
  obtain ⟨Q₀, θ, μ, -, hθ, hfac⟩ := exists_locallyBijective_to_sheaf P
  have hlm : sheafifyLift (fppfOver X) θ Q₀.property ≫ μ = 𝟙 _ :=
    sheafify_hom_ext (fppfOver X) _ _
      ((presheafToSheaf (fppfOver X) AddCommGrpCat.{u}).obj P).property (by
      rw [← Category.assoc, toSheafify_sheafifyLift, hfac, Category.comp_id])
  refine ⟨fun {U} s' => (fppfOver X).superset_covering ?_ (Presheaf.imageSieve_mem (fppfOver X) θ
    ((sheafifyLift (fppfOver X) θ Q₀.property).app (op U) s'))⟩
  rintro V f ⟨t, ht⟩
  refine ⟨t, ?_⟩
  have e1 : (toSheafify (fppfOver X) P).app (op V) t = μ.app (op V) (θ.app (op V) t) :=
    (congrArg (fun g => g.app (op V) t) hfac).symm
  have e2 := NatTrans.naturality_apply (sheafifyLift (fppfOver X) θ Q₀.property) f.op s'
  have e3 : μ.app (op V) ((sheafifyLift (fppfOver X) θ Q₀.property).app (op V)
      ((sheafify (fppfOver X) P).map f.op s')) = (sheafify (fppfOver X) P).map f.op s' :=
    congrArg (fun g => g.app (op V) ((sheafify (fppfOver X) P).map f.op s')) hlm
  exact e1.trans ((congrArg (μ.app (op V)) (ht.trans e2.symm)).trans e3)

theorem isSeparated_yoneda_fppfOver (C : Over X) :
    Presieve.IsSeparated (fppfOver X) (yoneda.obj C) :=
  (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := fppfOver X)
    (yoneda.obj C)).isSeparated

abbrev freePresheaf (C : Over X) : (Over X)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  yoneda.obj C ⋙ AddCommGrpCat.free

noncomputable abbrev freeSheaf (C : Over X) : AbSh.{u, u} X :=
  (presheafToSheaf (fppfOver X) AddCommGrpCat.{u}).obj (freePresheaf C)

noncomputable def pointSection (C : Over X) {W : Over X} (g : W ⟶ C) :
    (freeSheaf C).obj.obj (op W) :=
  (toSheafify (fppfOver X) (freePresheaf C)).app (op W) (FreeAbelianGroup.of g)

theorem map_pointSection (C : Over X) {W W' : Over X} (f : W' ⟶ W) (g : W ⟶ C) :
    (freeSheaf C).obj.map f.op (pointSection C g) = pointSection C (f ≫ g) :=
  (NatTrans.naturality_apply (toSheafify (fppfOver X) (freePresheaf C)) f.op
    (FreeAbelianGroup.of g)).symm

end FppfFree

section SupportDescent

theorem toFinsupp_map {A B : Type*} (f : A → B) (x : FreeAbelianGroup A) :
    FreeAbelianGroup.toFinsupp (FreeAbelianGroup.map f x) =
      (FreeAbelianGroup.toFinsupp x).mapDomain f := by
  have h : (FreeAbelianGroup.toFinsupp (X := B)).comp (FreeAbelianGroup.map f) =
      (Finsupp.mapDomain.addMonoidHom f).comp FreeAbelianGroup.toFinsupp := by
    ext a : 1
    simp [FreeAbelianGroup.map_of_apply]
  exact DFunLike.congr_fun h x

theorem freeAbelianGroup_map_injective {A B : Type*} {f : A → B} (hf : Function.Injective f) :
    Function.Injective (FreeAbelianGroup.map f) := by
  intro x y hxy
  have h := congrArg FreeAbelianGroup.toFinsupp hxy
  rw [toFinsupp_map, toFinsupp_map] at h
  exact Function.LeftInverse.injective Finsupp.toFreeAbelianGroup_toFinsupp
    (Finsupp.mapDomain_injective hf h)

theorem exists_map_eq_of_map_eq {A B C : Type*} (e : A → B) (f g : B → C) (r : C → B)
    (hf : Function.LeftInverse r f) (hg : Function.LeftInverse r g)
    (heq : ∀ b, f b = g b → ∃ a, e a = b) (x : FreeAbelianGroup B)
    (h : FreeAbelianGroup.map f x = FreeAbelianGroup.map g x) :
    ∃ t : FreeAbelianGroup A, FreeAbelianGroup.map e t = x := by
  classical
  have hsupp : ∀ b ∈ (FreeAbelianGroup.toFinsupp x).support, f b = g b :=
    eqOn_support_of_mapDomain_eq f g r hf hg _ (by rw [← toFinsupp_map, ← toFinsupp_map, h])
  have hmem : Finsupp.toFreeAbelianGroup (FreeAbelianGroup.toFinsupp x) ∈
      (FreeAbelianGroup.map e).range := by
    rw [Finsupp.toFreeAbelianGroup, Finsupp.liftAddHom_apply]
    refine AddSubgroup.sum_mem _ fun b hb => ?_
    obtain ⟨a, rfl⟩ := heq b (hsupp b hb)
    exact AddSubgroup.zsmul_mem _
      (AddMonoidHom.mem_range.2 ⟨FreeAbelianGroup.of a, FreeAbelianGroup.map_of_apply a⟩) _
  rw [Finsupp.toFreeAbelianGroup_toFinsupp] at hmem
  exact AddMonoidHom.mem_range.1 hmem

end SupportDescent

section StrictlyLocal

universe w' v₁ u₁

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] (J : GrothendieckTopology 𝒞)

def SingleCover {W' W : 𝒞} (π : W' ⟶ W) : Prop :=
  Sieve.generate (Presieve.singleton π) ∈ J W

def IsLocalForCovers (W : 𝒞) : Prop :=
  ∀ S ∈ J W, ∃ (W' : 𝒞) (π : W' ⟶ W), S π ∧ SingleCover J π

def IsStrictlyLocal (W : 𝒞) : Prop :=
  ∀ S ∈ J W, ∃ (W' W'' : 𝒞) (π : W' ⟶ W) (p₁ p₂ : W'' ⟶ W'),
    S π ∧ SingleCover J π ∧ IsPullback p₁ p₂ π π ∧ IsLocalForCovers J W''

variable {J} in

theorem IsStrictlyLocal.isLocalForCovers {W : 𝒞} (h : IsStrictlyLocal J W) :
    IsLocalForCovers J W := fun S hS =>
  let ⟨W', _, π, _, _, h₁, h₂, _, _⟩ := h S hS
  ⟨W', π, h₁, h₂⟩

def IsSheafForSingleCovers (h : 𝒞ᵒᵖ ⥤ Type w') : Prop :=
  ∀ ⦃W' W : 𝒞⦄ (π : W' ⟶ W), SingleCover J π → Presieve.IsSheafFor h (Presieve.singleton π)

def IsSeparatedForSingleCovers (h : 𝒞ᵒᵖ ⥤ Type w') : Prop :=
  ∀ ⦃W' W : 𝒞⦄ (π : W' ⟶ W), SingleCover J π → Function.Injective (h.map π.op)

variable {J} in

theorem IsSheafForSingleCovers.isSeparated {h : 𝒞ᵒᵖ ⥤ Type w'}
    (hh : IsSheafForSingleCovers J h) : IsSeparatedForSingleCovers J h := fun _ _ π hπ =>
  Presieve.isSeparatedFor_singleton.1 (hh π hπ).isSeparatedFor

theorem isSheafForSingleCovers_of_isSheaf {h : 𝒞ᵒᵖ ⥤ Type w'} (hh : Presieve.IsSheaf J h) :
    IsSheafForSingleCovers J h := fun _ _ _ hπ =>
  (Presieve.isSheafFor_iff_generate _).2 (hh _ hπ)

theorem isSeparatedForSingleCovers_of_isSeparated {h : 𝒞ᵒᵖ ⥤ Type w'}
    (hh : Presieve.IsSeparated J h) : IsSeparatedForSingleCovers J h := fun _ _ _ hπ =>
  Presieve.isSeparatedFor_singleton.1 (Presieve.isSeparatedFor_iff_generate.2 (hh _ hπ))

theorem sheaf_map_injective_of_singleCover (F : Sheaf J AddCommGrpCat.{w'}) {W' W : 𝒞}
    (π : W' ⟶ W) (hπ : SingleCover J π) : Function.Injective (F.obj.map π.op) := by
  intro s₁ s₂ h
  refine ((((isSheaf_iff_isSheaf_of_type _ _).1
    ((sheafCompose J (forget AddCommGrpCat.{w'})).obj F).property).isSeparated _ hπ).ext ?_)
  intro Y k hk
  obtain ⟨Y', a, b, hb, rfl⟩ := hk
  cases hb
  show F.obj.map (a ≫ π).op s₁ = F.obj.map (a ≫ π).op s₂
  rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h]

theorem free_unit_injective_of_isLocalForCovers {h : 𝒞ᵒᵖ ⥤ Type w'}
    (hsep : IsSeparatedForSingleCovers J h) {Q : 𝒞ᵒᵖ ⥤ AddCommGrpCat.{w'}}
    (θ : h ⋙ AddCommGrpCat.free ⟶ Q) [Presheaf.IsLocallyInjective J θ] {W : 𝒞}
    (hW : IsLocalForCovers J W) : Function.Injective (θ.app (op W)) := by
  intro x y hxy
  obtain ⟨W', π, hπ, hcov⟩ := hW _ (Presheaf.equalizerSieve_mem J θ x y hxy)
  exact freeAbelianGroup_map_injective (hsep π hcov) hπ

theorem free_unit_surjective_of_isStrictlyLocal {h : 𝒞ᵒᵖ ⥤ Type w'}
    (hh : IsSheafForSingleCovers J h) {Q : 𝒞ᵒᵖ ⥤ AddCommGrpCat.{w'}}
    (hQ : ∀ ⦃W' W : 𝒞⦄ (π : W' ⟶ W), SingleCover J π → Function.Injective (Q.map π.op))
    (θ : h ⋙ AddCommGrpCat.free ⟶ Q) [Presheaf.IsLocallyInjective J θ]
    [Presheaf.IsLocallySurjective J θ] {W : 𝒞} (hW : IsStrictlyLocal J W) :
    Function.Surjective (θ.app (op W)) := by
  intro s
  obtain ⟨W', W'', π, p₁, p₂, hπ, hcov, hpb, hW''⟩ :=
    hW _ (Presheaf.imageSieve_mem J θ (U := op W) s)
  obtain ⟨s', hs'⟩ : ∃ s' : FreeAbelianGroup (h.obj (op W')),
      θ.app (op W') s' = Q.map π.op s := hπ
  have hnat : ∀ {A B : 𝒞} (q : A ⟶ B) (z : FreeAbelianGroup (h.obj (op B))),
      θ.app (op A) (FreeAbelianGroup.map (h.map q.op) z) = Q.map q.op (θ.app (op B) z) :=
    fun q z => NatTrans.naturality_apply θ q.op z
  have hcomp : ∀ q : W'' ⟶ W', Q.map q.op (Q.map π.op s) = Q.map (q ≫ π).op s := fun q => by
    rw [op_comp, Q.map_comp]
    rfl
  have h12 : FreeAbelianGroup.map (h.map p₁.op) s' = FreeAbelianGroup.map (h.map p₂.op) s' := by
    refine free_unit_injective_of_isLocalForCovers J hh.isSeparated θ hW'' ?_
    show θ.app (op W'') (FreeAbelianGroup.map (h.map p₁.op) s') =
      θ.app (op W'') (FreeAbelianGroup.map (h.map p₂.op) s')
    rw [hnat, hnat, hs', hcomp p₁, hcomp p₂, hpb.w]
  have hΔ₁ : hpb.lift (𝟙 W') (𝟙 W') rfl ≫ p₁ = 𝟙 W' := hpb.lift_fst _ _ _
  have hΔ₂ : hpb.lift (𝟙 W') (𝟙 W') rfl ≫ p₂ = 𝟙 W' := hpb.lift_snd _ _ _
  have hr : ∀ p : W'' ⟶ W', hpb.lift (𝟙 W') (𝟙 W') rfl ≫ p = 𝟙 W' →
      Function.LeftInverse (h.map (hpb.lift (𝟙 W') (𝟙 W') rfl).op) (h.map p.op) :=
    fun p hp b => by
      rw [← Functor.map_comp_apply, ← op_comp, hp, op_id, Functor.map_id_apply]
  have hdesc : ∀ b : h.obj (op W'), h.map p₁.op b = h.map p₂.op b →
      ∃ a, h.map π.op a = b := by
    intro b hb
    obtain ⟨a, ha, -⟩ := Presieve.isSheafFor_singleton.1 (hh π hcov) b (fun {Z} q₁ q₂ hq => by
      have e₁ : hpb.lift q₁ q₂ hq ≫ p₁ = q₁ := hpb.lift_fst _ _ _
      have e₂ : hpb.lift q₁ q₂ hq ≫ p₂ = q₂ := hpb.lift_snd _ _ _
      calc h.map q₁.op b = h.map (hpb.lift q₁ q₂ hq).op (h.map p₁.op b) := by
            rw [← Functor.map_comp_apply, ← op_comp, e₁]
        _ = h.map (hpb.lift q₁ q₂ hq).op (h.map p₂.op b) := by rw [hb]
        _ = h.map q₂.op b := by rw [← Functor.map_comp_apply, ← op_comp, e₂])
    exact ⟨a, ha⟩
  obtain ⟨t, ht⟩ := exists_map_eq_of_map_eq (h.map π.op) (h.map p₁.op) (h.map p₂.op)
    (h.map (hpb.lift (𝟙 W') (𝟙 W') rfl).op) (hr p₁ hΔ₁) (hr p₂ hΔ₂) hdesc s' h12
  refine ⟨t, hQ π hcov ?_⟩
  rw [← hnat π t, ht, hs']

theorem isLocallySurjective_whiskerRight_free {h h₀ : 𝒞ᵒᵖ ⥤ Type w'} (ρ : h ⟶ h₀)
    (hρ : ∀ (W : 𝒞) (g : h₀.obj (op W)), ∃ S ∈ J W, ∀ ⦃W' : 𝒞⦄ (f : W' ⟶ W), S f →
      ∃ c : h.obj (op W'), ρ.app (op W') c = h₀.map f.op g) :
    Presheaf.IsLocallySurjective J (Functor.whiskerRight ρ AddCommGrpCat.free) where
  imageSieve_mem {W} s := by
    have key : ∀ s : FreeAbelianGroup (h₀.obj (op W)),
        Presheaf.imageSieve (Functor.whiskerRight ρ AddCommGrpCat.free) (U := W) s ∈ J W := by
      intro s
      induction s using FreeAbelianGroup.induction_on with
      | zero =>
        exact J.superset_covering
          (fun W' f _ => ⟨0, (map_zero _).trans (map_zero _).symm⟩) (J.top_mem W)
      | of g =>
        obtain ⟨S, hS, hS'⟩ := hρ W g
        refine J.superset_covering (fun W' f hf => ?_) hS
        obtain ⟨c, hc⟩ := hS' f hf
        refine ⟨FreeAbelianGroup.of c, ?_⟩
        show FreeAbelianGroup.map (ρ.app (op W')) (FreeAbelianGroup.of c) =
          FreeAbelianGroup.map (h₀.map f.op) (FreeAbelianGroup.of g)
        rw [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.map_of_apply, hc]
      | neg g ih =>
        refine J.superset_covering (fun W' f hf => ?_) ih
        obtain ⟨t, ht⟩ := hf
        exact ⟨-t, (map_neg _ _).trans ((congrArg Neg.neg ht).trans (map_neg _ _).symm)⟩
      | add x y hx hy =>
        refine J.superset_covering (fun W' f hf => ?_) (J.intersection_covering hx hy)
        obtain ⟨⟨tx, htx⟩, ⟨ty, hty⟩⟩ := hf
        exact ⟨tx + ty, (map_add _ _ _).trans
          ((congrArg₂ (· + ·) htx hty).trans (map_add _ _ _).symm)⟩
    exact key s

end StrictlyLocal

section FppfExtraction

variable {X Z : Scheme.{u}}

theorem singleCover_of_fppf {T V : Over X} (π : V ⟶ T) [Flat π.left] [Surjective π.left]
    [LocallyOfFinitePresentation π.left] : SingleCover (fppfOver X) π := by
  have hR : (Sieve.overEquiv T).symm (Sieve.generate (Presieve.singleton π.left)) ∈
      fppfOver X T :=
    GrothendieckTopology.overEquiv_symm_mem_over _ _ _
      (Precoverage.generate_mem_toGrothendieck π.left.singleton_mem_fppfPrecoverage)
  refine (fppfOver X).superset_covering ?_ hR
  intro T'' k hk
  obtain ⟨Y, a, b, hb, hab⟩ := (Sieve.overEquiv_symm_iff _ _).1 hk
  cases hb
  have ha : a ≫ V.hom = T''.hom := by
    rw [← Over.w k, ← hab, Category.assoc, Over.w π]
  have hk' : k = Over.homMk a ha ≫ π := by
    ext
    simpa using hab.symm
  rw [hk']
  exact ⟨V, Over.homMk a ha, π, ⟨⟩, rfl⟩

theorem isLocalForCovers_spec_of_isLocalRing (R : Type u) [CommRing R] [IsLocalRing R]
    (a : Spec (CommRingCat.of R) ⟶ X) : IsLocalForCovers (fppfOver X) (Over.mk a) := by
  intro S hS
  obtain ⟨R₀, hR₀, hRS⟩ := (mem_fppfTopology_iff _).1 ((mem_fppfOver_iff S).1 hS)
  obtain ⟨Y', g, hg, y, hy⟩ :=
    (Presieve.mem_comap_jointlySurjectivePrecoverage_iff (F := Scheme.forget)).1 hR₀.1
      (IsLocalRing.closedPoint R)
  have hPg : flatLFP g := hR₀.2 hg
  have hflat : Flat g := hPg.1
  have hlfp : LocallyOfFinitePresentation g := hPg.2
  have hsurj : Surjective g := by
    have hopen : IsOpen (Set.range g) := g.isOpenMap.isOpen_range
    have htop : (⟨Set.range g, hopen⟩ : TopologicalSpace.Opens (PrimeSpectrum R)) = ⊤ :=
      (IsLocalRing.closedPoint_mem_iff _).1 ⟨y, hy⟩
    refine ⟨fun x => ?_⟩
    have hx : x ∈ (⟨Set.range g, hopen⟩ : TopologicalSpace.Opens (PrimeSpectrum R)) :=
      htop ▸ trivial
    exact hx
  let π : Over.mk (g ≫ a) ⟶ Over.mk a := Over.homMk g
  have : Flat π.left := hflat
  have : Surjective π.left := hsurj
  have : LocallyOfFinitePresentation π.left := hlfp
  exact ⟨_, π, (Sieve.overEquiv_iff _ _).1 (hRS _ _ hg), singleCover_of_fppf π⟩

theorem freeSheaf_unit_bijective_of_isStrictlyLocal (C : Over X) {W : Over X}
    (hW : IsStrictlyLocal (fppfOver X) W) :
    Function.Bijective ((toSheafify (fppfOver X) (freePresheaf C)).app (op W)) :=
  ⟨free_unit_injective_of_isLocalForCovers (fppfOver X)
      (isSeparatedForSingleCovers_of_isSeparated _ (isSeparated_yoneda_fppfOver C)) _
      hW.isLocalForCovers,
    free_unit_surjective_of_isStrictlyLocal (fppfOver X)
      (isSheafForSingleCovers_of_isSheaf _
        (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := fppfOver X)
          (yoneda.obj C)))
      (fun _ _ p hp => sheaf_map_injective_of_singleCover (fppfOver X) (freeSheaf C) p hp) _ hW⟩

end FppfExtraction

end OMA.Bridge155221

end

section

open TensorProduct IsLocalRing
open scoped TensorProduct

namespace T6.ArtinTensor

variable {k R E : Type*} [Field k] [CommRing R] [CommRing E]
  [Algebra k R] [Algebra R E] [Algebra k E] [IsScalarTower k R E]

variable (R) (ρ : E →ₐ[k] k)

noncomputable def residue : E ⊗[R] E →+* k :=
  ρ.toRingHom.comp (Algebra.TensorProduct.lmul' R).toRingHom

private noncomputable abbrev scalar : k →+* E ⊗[R] E :=
  (algebraMap E _).comp (algebraMap k E)

noncomputable def residueAlg : E ⊗[R] E →ₐ[k] k where
  __ := residue R ρ
  commutes' a := by
    change ρ (Algebra.TensorProduct.lmul' R ((algebraMap k E a) ⊗ₜ[R] 1)) = _
    simp

omit [Algebra k R] [IsScalarTower k R E] in
theorem residue_surjective : Function.Surjective (residue R ρ) := by
  intro a
  refine ⟨(algebraMap k E a) ⊗ₜ[R] 1, ?_⟩
  simp [residue]

variable [IsArtinianRing E] [IsLocalRing E]

private lemma factor_restriction {K : Type*} [Field K] (f : E →+* K) (x : E) :
    f x = f (algebraMap k E (ρ x)) := by
  have hr : Function.Surjective ρ := fun a => ⟨algebraMap k E a, by simp⟩
  have hker : RingHom.ker ρ.toRingHom = RingHom.ker f := by
    have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
    rw [IsLocalRing.ker_eq_maximalIdeal _ hr]
    exact (IsLocalRing.eq_maximalIdeal (IsArtinianRing.isMaximal_of_isPrime (RingHom.ker f))).symm
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply RingHom.mem_ker.mp
  rw [← hker]
  simp [RingHom.mem_ker]

theorem fieldMap_factors {K : Type*} [Field K] (f : E ⊗[R] E →+* K) :
    f = (f.comp (scalar (k := k) (E := E) R)).comp (residue R ρ) := by
  apply Algebra.TensorProduct.ringHom_ext
  · apply RingHom.ext
    intro x
    change f (x ⊗ₜ[R] 1) = f ((algebraMap k E (residue R ρ (x ⊗ₜ[R] 1))) ⊗ₜ[R] 1)
    simpa [residue] using factor_restriction ρ (f.comp (algebraMap E _)) x
  · apply RingHom.ext
    intro x
    change f (1 ⊗ₜ[R] x) = f ((algebraMap k E (residue R ρ (1 ⊗ₜ[R] x))) ⊗ₜ[R] 1)
    simp only [residue, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Algebra.TensorProduct.lmul'_apply_tmul, one_mul]
    have hr := factor_restriction ρ
      (f.comp (Algebra.TensorProduct.includeRight : E →ₐ[R] E ⊗[R] E).toRingHom) x
    change f (1 ⊗ₜ[R] x) = f (1 ⊗ₜ[R] algebraMap k E (ρ x)) at hr
    rw [hr]
    congr 1
    rw [IsScalarTower.algebraMap_apply k R E]
    exact (Algebra.TensorProduct.tmul_one_eq_one_tmul (R := R) _).symm

include ρ in
theorem cech_isLocalRing : IsLocalRing (E ⊗[R] E) := by
  have hs := residue_surjective R ρ
  have hm := RingHom.ker_isMaximal_of_surjective (residue R ρ) hs
  apply IsLocalRing.of_unique_max_ideal
  refine ⟨RingHom.ker (residue R ρ), hm, ?_⟩
  intro P hP
  let _ := hP
  let _ := Ideal.Quotient.field P
  apply (hm.eq_of_le hP.ne_top ?_).symm
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [RingHom.mem_ker] at hx
  exact (DFunLike.congr_fun (fieldMap_factors R ρ (Ideal.Quotient.mk P)) x).trans
    (by simp [RingHom.comp_apply, hx])

omit [IsLocalRing E] in
theorem cech_isArtinianRing [Module.Finite R E] : IsArtinianRing (E ⊗[R] E) :=
  IsArtinianRing.of_finite E _

noncomputable def residueFieldEquiv [IsLocalRing (E ⊗[R] E)] :
    ResidueField (E ⊗[R] E) ≃+* k :=
  (Ideal.quotEquivOfEq (IsLocalRing.ker_eq_maximalIdeal (residue R ρ)
    (residue_surjective R ρ)).symm).trans
    ((residue R ρ).quotientKerEquivOfSurjective (residue_surjective R ρ))

end T6.ArtinTensor

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.Bridge155221
open scoped TensorProduct

namespace T6.ArtinSite

universe u
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {Z : Scheme.{u}} (a : Spec (CommRingCat.of R) ⟶ Z)

noncomputable abbrev specMap (E : Type u) [CommRing E] [Algebra R E] :=
  Spec.map (CommRingCat.ofHom (algebraMap R E))

noncomputable abbrev overMap (E : Type u) [CommRing E] [Algebra R E] :
    Over.mk (specMap (R := R) E ≫ a) ⟶ Over.mk a :=
  Over.homMk (specMap (R := R) E)

structure SplitRefinement (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R] where
  E : Type u
  [ring : CommRing E]
  [alg : Algebra R E]
  [coeff : Algebra k E]
  [tower : IsScalarTower k R E]
  [finite : Module.Finite R E]
  [flat : Module.Flat R E]
  [localRing : IsLocalRing E]
  residue : E →ₐ[k] k

instance (D : SplitRefinement k R) : CommRing D.E := D.ring
instance (D : SplitRefinement k R) : Algebra R D.E := D.alg
instance (D : SplitRefinement k R) : Algebra k D.E := D.coeff
instance (D : SplitRefinement k R) : IsScalarTower k R D.E := D.tower
instance (D : SplitRefinement k R) : Module.Finite R D.E := D.finite
instance (D : SplitRefinement k R) : Module.Flat R D.E := D.flat
instance (D : SplitRefinement k R) : IsLocalRing D.E := D.localRing

variable [IsLocalRing R] [IsArtinianRing R]

theorem singleCover (D : SplitRefinement k R) :
    SingleCover (fppfOver Z) (overMap a D.E) := by
  let : Module.Free R D.E := Module.free_of_flat_of_isLocalRing
  have hfs : Flat (specMap (R := R) D.E) ∧ Surjective (specMap (R := R) D.E) := by
    apply (flat_and_surjective_SpecMap_iff _).2
    exact RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  have : Flat (overMap a D.E).left := hfs.1
  have : Surjective (overMap a D.E).left := hfs.2
  have : LocallyOfFinitePresentation (overMap a D.E).left := by
    apply (LocallyOfFinitePresentation.SpecMap_iff _).2
    exact RingHom.finitePresentation_algebraMap.mpr
      (Algebra.FinitePresentation.of_finiteType.mp (inferInstance : Algebra.FiniteType R D.E))
  exact singleCover_of_fppf _

theorem isStrictlyLocal_of_refinements
    (refineS : ∀ S ∈ fppfOver Z (Over.mk a),
      ∃ D : SplitRefinement k R, S (overMap a D.E)) :
    IsStrictlyLocal (fppfOver Z) (Over.mk a) := by
  intro S hS
  obtain ⟨D, hD⟩ := refineS S hS
  let π := specMap (R := R) D.E
  let e := (pullbackSpecIso R D.E D.E).symm
  let p := e.hom ≫ pullback.fst π π
  let q := e.hom ≫ pullback.snd π π
  have h : p ≫ π = q ≫ π := by
    unfold p q
    rw [Category.assoc, Category.assoc, pullback.condition]
  let b := p ≫ (π ≫ a)
  let p' : Over.mk b ⟶ Over.mk (π ≫ a) := Over.homMk p
  let q' : Over.mk b ⟶ Over.mk (π ≫ a) := Over.homMk q (by
    change q ≫ π ≫ a = p ≫ π ≫ a
    rw [← Category.assoc, ← h, Category.assoc])
  have hp : IsPullback p q π π := IsPullback.of_iso_pullback ⟨h⟩ e rfl rfl
  have hp' : IsPullback p' q' (overMap a D.E) (overMap a D.E) :=
    IsPullback.of_map_of_faithful (Over.forget Z) hp
  let : IsArtinianRing D.E := IsArtinianRing.of_finite R _
  let : IsLocalRing (D.E ⊗[R] D.E) := ArtinTensor.cech_isLocalRing R D.residue
  exact ⟨_, _, _, p', q', hD, singleCover a D, hp',
    isLocalForCovers_spec_of_isLocalRing (D.E ⊗[R] D.E) b⟩

theorem isStrictlyLocal_of_iso {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {U V : C} (e : U ≅ V) (hu : IsStrictlyLocal J U) : IsStrictlyLocal J V := by
  intro S hS
  obtain ⟨U', U'', π, p, q, hπ, hc, hp, hl⟩ :=
    hu (S.pullback e.hom) (J.pullback_stable e.hom hS)
  refine ⟨U', U'', π ≫ e.hom, p, q, hπ, ?_, ?_, hl⟩
  · apply (GrothendieckTopology.pullback_mem_iff_of_isIso (i := e.hom)).mp
    apply J.superset_covering _ hc
    apply (Sieve.generate_le_iff _ _).mpr
    intro T f hf
    cases hf
    exact Sieve.le_generate _ _ _ (Presieve.singleton_self (π ≫ e.hom))
  · exact hp.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e
      (by simp) (by simp) (by simp) (by simp)

end T6.ArtinSite

end

section

open IsLocalRing

namespace T6.ArtinSite

universe u
variable {k R : Type u} [Field k] [IsAlgClosed k] [CommRing R] [Algebra k R]
  [IsArtinianRing R] [IsLocalRing R]

omit [IsAlgClosed k] in
 
theorem isIntegral_of_splitResidue (ρ : R →ₐ[k] k) : Algebra.IsIntegral k R := by
  constructor
  intro r
  let c := algebraMap k R (ρ r)
  have hr : Function.Surjective ρ := fun a => ⟨algebraMap k R a, by simp⟩
  have hnil : IsNilpotent (r - c) := by
    apply Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.mpr
    rw [← IsLocalRing.ker_eq_maximalIdeal ρ.toRingHom hr]
    exact RingHom.mem_ker.mpr (by simp [c])
  obtain ⟨n, hn⟩ := hnil
  have hx : IsIntegral k (r - c) := by
    apply IsIntegral.of_pow (n := n + 1) (Nat.succ_pos _)
    rw [pow_succ, hn, zero_mul]
    exact isIntegral_zero
  simpa [c] using hx.add (isIntegral_algebraMap (R := k) (A := R) (x := ρ r))

theorem exists_splitRefinement_of_finiteFlat (ρ : R →ₐ[k] k)
    (D : Type u) [CommRing D] [Nontrivial D] [Algebra R D]
    [Module.Finite R D] [Module.Flat R D] :
    ∃ E : SplitRefinement k R, Nonempty (D →ₐ[R] E.E) := by
  classical
  obtain ⟨P, hP⟩ := Ideal.exists_maximal D
  let : P.IsMaximal := hP
  let E := Localization.AtPrime P
  let : IsArtinianRing D := IsArtinianRing.of_finite R D
  let f : D →ₐ[R] E := IsScalarTower.toAlgHom R D E
  have hf : Function.Surjective f :=
    IsArtinianRing.localization_surjective P.primeCompl E
  let : Module.Finite R E := Module.Finite.of_surjective f.toLinearMap hf
  let : Module.Flat R E := Module.Flat.trans R D E
  let : Algebra k E := Algebra.compHom E (algebraMap k R)
  let : IsScalarTower k R E := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra.IsIntegral k R := isIntegral_of_splitResidue ρ
  let : Algebra.IsIntegral k E := Algebra.IsIntegral.trans R
  let K := E ⧸ maximalIdeal E
  let : Field K := Ideal.Quotient.field _
  let : Algebra.IsIntegral k K := Algebra.IsIntegral.trans E
  let χ : E →ₐ[k] k := (IsAlgClosed.lift : K →ₐ[k] k).comp (Ideal.Quotient.mkₐ k _)
  exact ⟨{ E := E, residue := χ }, ⟨f⟩⟩

end T6.ArtinSite

end

section

open TensorProduct
open scoped nonZeroDivisors

namespace T6

universe u

theorem exists_free_rational_slice {k : Type u} [Field k] [Infinite k] {n : ℕ}
    (D : Type u) [CommRing D] [Algebra (MvPolynomial (Fin n) k) D]
    [Module.Finite (MvPolynomial (Fin n) k) D] :
    ∃ (h : MvPolynomial (Fin n) k) (v : Fin n → k),
      MvPolynomial.eval v h ≠ 0 ∧
      Module.Free (Localization.Away h) ((Localization.Away h) ⊗[MvPolynomial (Fin n) k] D) := by
  let P := MvPolynomial (Fin n) k
  let _ : Module.FinitePresentation P D := Module.finitePresentation_of_finite P D
  let _ : Module.Free (FractionRing P) ((FractionRing P) ⊗[P] D) :=
    Module.Free.of_divisionRing (FractionRing P) _
  obtain ⟨h, hh, hfree, _⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    P⁰ (TensorProduct.mk P (FractionRing P) D 1) (FractionRing P)
  have hne : h ≠ 0 := nonZeroDivisors.ne_zero hh
  have heval : ∃ v : Fin n → k, MvPolynomial.eval v h ≠ 0 := by
    by_contra! hzero
    apply hne
    exact MvPolynomial.funext fun v => by simpa using hzero v
  obtain ⟨v, hv⟩ := heval
  exact ⟨h, v, hv, Module.Free.of_equiv (LocalizedModule.equivTensorProduct (.powers h) D)⟩

theorem normalize_special_fiber (k D : Type u) [Field k] [Infinite k] [CommRing D]
    [Nontrivial D] [Algebra k D] [Algebra.FiniteType k D] :
    ∃ (n : ℕ) (g : MvPolynomial (Fin n) k →ₐ[k] D),
      Function.Injective g ∧ g.Finite ∧
      let _ := g.toRingHom.toAlgebra
      ∃ (h : MvPolynomial (Fin n) k) (v : Fin n → k),
        MvPolynomial.eval v h ≠ 0 ∧ Module.Free (Localization.Away h)
          ((Localization.Away h) ⊗[MvPolynomial (Fin n) k] D) := by
  obtain ⟨n, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg k D
  refine ⟨n, g, hg, hfin, ?_⟩
  let _ := g.toRingHom.toAlgebra
  let _ : Module.Finite (MvPolynomial (Fin n) k) D := hfin
  exact exists_free_rational_slice D

end T6

end

section

open CategoryTheory AlgebraicGeometry OMA.Bridge155221

namespace T6.ArtinSite

universe u
variable {R : Type u} [CommRing R] {Z : Scheme.{u}}
variable (a : Spec (CommRingCat.of R) ⟶ Z)

theorem exists_affine_refinement [Nontrivial R]
    (S : Sieve (Over.mk a)) (hS : S ∈ fppfOver Z (Over.mk a)) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B),
      Nontrivial B ∧ Module.Flat R B ∧ Algebra.FinitePresentation R B ∧ S (overMap a B) := by
  obtain ⟨P, hP, hPS⟩ := (mem_fppfTopology_iff _).1 ((mem_fppfOver_iff S).1 hS)
  obtain ⟨r⟩ : Nonempty (PrimeSpectrum R) := inferInstance
  obtain ⟨Y, g, hg, y, -⟩ :=
    (Presieve.mem_comap_jointlySurjectivePrecoverage_iff (F := Scheme.forget)).1 hP.1 r
  have hPg : flatLFP g := hP.2 hg
  have : Flat g := hPg.1
  have : LocallyOfFinitePresentation g := hPg.2
  obtain ⟨_, ⟨V, hV₀, rfl⟩, hyV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  have hV : IsAffineOpen V := hV₀
  obtain ⟨y', -⟩ : y ∈ Set.range hV.fromSpec := by rwa [hV.range_fromSpec]
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (R := CommRingCat.of R) (S := Γ(Y, V))
    (hV.fromSpec ≫ g)
  let B := ↥Γ(Y, V)
  let : Algebra R B := ψ.hom.toAlgebra
  have hf : Flat (Spec.map ψ) := hψ ▸ inferInstance
  have hp : LocallyOfFinitePresentation (Spec.map ψ) := hψ ▸ inferInstance
  refine ⟨B, inferInstance, inferInstance, PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨y'⟩,
    RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp hf),
    RingHom.finitePresentation_algebraMap.mp ((LocallyOfFinitePresentation.SpecMap_iff ψ).mp hp),
    ?_⟩
  apply (Sieve.overEquiv_iff S (Spec.map ψ)).mp
  rw [hψ]
  exact (Sieve.overEquiv _ S).downward_closed (hPS _ _ hg) _

theorem overMap_mem_of_algHom (S : Sieve (Over.mk a))
    {B E : Type u} [CommRing B] [CommRing E] [Algebra R B] [Algebra R E]
    (φ : B →ₐ[R] E) (hB : S (overMap a B)) : S (overMap a E) := by
  apply (Sieve.overEquiv_iff S (specMap (R := R) E)).mp
  have hh : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ specMap (R := R) B =
      specMap (R := R) E := by
    rw [← Spec.map_comp, Spec.map_injective.eq_iff]
    exact CommRingCat.hom_ext (RingHom.ext φ.commutes)
  rw [← hh]
  exact (Sieve.overEquiv _ S).downward_closed ((Sieve.overEquiv_iff S _).mpr hB) _

variable {k : Type u} [Field k] [Algebra k R]

theorem split_refinements_of_algebra [Nontrivial R]
    (liftB : ∀ (B : Type u) [CommRing B] [Algebra R B] [Nontrivial B] [Module.Flat R B]
      [Algebra.FinitePresentation R B], ∃ D : SplitRefinement k R, Nonempty (B →ₐ[R] D.E)) :
    ∀ S ∈ fppfOver Z (Over.mk a), ∃ D : SplitRefinement k R, S (overMap a D.E) := by
  intro S hS
  obtain ⟨B, _, _, _, _, _, hB⟩ := exists_affine_refinement a S hS
  obtain ⟨D, ⟨φ⟩⟩ := liftB B
  exact ⟨D, overMap_mem_of_algHom a S φ hB⟩

end T6.ArtinSite

end

section

open CategoryTheory AlgebraicGeometry Limits

namespace T6

universe u

abbrev bigFppfAb (X : Scheme.{u}) :=
  Sheaf (Scheme.fppfTopology.{u}.over X) AddCommGrpCat.{u}

noncomputable abbrev bigFppfPushforward {X Z : Scheme.{u}} (i : Z ⟶ X) :
    bigFppfAb Z ⥤ bigFppfAb X :=
  (Over.pullback i).sheafPushforwardContinuous _ _ _

theorem refute_exactness_of_not_epi_map
    {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    {F G : bigFppfAb Z} (ε : F ⟶ G) [Epi ε]
    (h : ¬ Epi ((bigFppfPushforward i).map ε)) :
    ¬ (∀ {X' Z' : Scheme.{u}} (j : Z' ⟶ X') [IsClosedImmersion j],
      exactFunctor _ _ (bigFppfPushforward j)) := by
  intro hExact
  let _ : PreservesFiniteColimits (bigFppfPushforward i) :=
    ((exactFunctor_iff _).1 (hExact i)).2
  exact h (preserves_epi_of_preservesColimit (bigFppfPushforward i) ε)

theorem epi_of_locally_surjective {Z : Scheme.{u}} {F G : bigFppfAb Z}
    (ε : F ⟶ G) [Sheaf.IsLocallySurjective ε] : Epi ε :=
  Sheaf.epi_of_isLocallySurjective ε

theorem refute_exactness_of_regular_epi_factor
    {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    {F G : bigFppfAb Z} (ε : F ⟶ G) (r : RegularEpi ε)
    {H : bigFppfAb X} (k : (bigFppfPushforward i).obj F ⟶ H)
    (m : H ⟶ (bigFppfPushforward i).obj G) [Mono m] (hm : ¬ IsIso m)
    (fac : k ≫ m = (bigFppfPushforward i).map ε) :
    ¬ (∀ {X' Z' : Scheme.{u}} (j : Z' ⟶ X') [IsClosedImmersion j],
      exactFunctor _ _ (bigFppfPushforward j)) := by
  intro hExact
  let P := bigFppfPushforward i
  let _ : PreservesFiniteColimits P := ((exactFunctor_iff _).1 (hExact i)).2
  let mapped : RegularEpi (P.map ε) := {
    W := P.obj r.W
    left := P.map r.left
    right := P.map r.right
    w := by simp only [← P.map_comp, r.w]
    isColimit := isColimitCoforkMapOfIsColimit P r.w r.isColimit }
  have := isRegularEpi_of_regularEpi mapped
  have : StrongEpi (k ≫ m) := by rw [fac]; exact inferInstanceAs (StrongEpi (P.map ε))
  have := strongEpi_of_strongEpi k m
  exact hm (isIso_of_mono_of_strongEpi m)

end T6

end

section

open CategoryTheory Opposite

namespace T6.LocalImage

universe w v u
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {F G : Sheaf J AddCommGrpCat.{w}} (φ : F ⟶ G)

def subgroup (U : Cᵒᵖ) : AddSubgroup (G.obj.obj U) where
  carrier := {x | Presheaf.imageSieve φ.hom x ∈ J U.unop}
  zero_mem' := by
    change Presheaf.imageSieve φ.hom 0 ∈ J U.unop
    simpa only [map_zero] using
      ((Presheaf.imageSieve_app φ.hom (0 : F.obj.obj U)) ▸ J.top_mem U.unop :
        Presheaf.imageSieve φ.hom (φ.hom.app U 0) ∈ J U.unop)
  add_mem' := by
    intro x y hx hy
    apply J.superset_covering _ (J.intersection_covering hx hy)
    intro E f hf
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hf
    exact ⟨a + b, by simp only [map_add, ha, hb]⟩
  neg_mem' := by
    intro x hx
    apply J.superset_covering _ hx
    intro E f hf
    obtain ⟨a, ha⟩ := hf
    exact ⟨-a, by simp only [map_neg, ha]⟩

def presheaf : Cᵒᵖ ⥤ AddCommGrpCat.{w} where
  obj U := AddCommGrpCat.of (subgroup φ U)
  map {U V} f := AddCommGrpCat.ofHom <|
    (((G.obj.map f).hom.comp (subgroup φ U).subtype)).codRestrict (subgroup φ V) (by
      intro x
      change Presheaf.imageSieve φ.hom (G.obj.map f x.1) ∈ J V.unop
      rw [← Presheaf.pullback_imageSieve]
      exact J.pullback_stable f.unop x.2)
  map_id _ := by ext x; simp
  map_comp _ _ := by ext x; simp

def sheaf : Sheaf J AddCommGrpCat.{w} where
  obj := presheaf φ
  property := by
    apply Presheaf.isSheaf_of_isSheaf_comp J _ (forget AddCommGrpCat)
    rw [isSheaf_iff_isSheaf_of_type]
    apply (Subfunctor.range (Functor.whiskerRight φ.hom (forget AddCommGrpCat))).sheafify_isSheaf
    rw [← isSheaf_iff_isSheaf_of_type]
    exact Presheaf.isSheaf_comp_of_isSheaf J _ _ G.property

def inclusion : sheaf φ ⟶ G where
  hom := { app := fun U => AddCommGrpCat.ofHom (subgroup φ U).subtype }

instance : Mono (inclusion φ) := by
  have : ∀ U, Mono ((inclusion φ).hom.app U) := fun U =>
    ConcreteCategory.mono_of_injective _ Subtype.val_injective
  have : Mono (inclusion φ).hom := NatTrans.mono_of_mono_app _
  exact (sheafToPresheaf J _).mono_of_mono_map this

def factor : F ⟶ sheaf φ where
  hom := { app := fun U => AddCommGrpCat.ofHom <|
              (φ.hom.app U).hom.codRestrict (subgroup φ U) (by
                intro x
                change Presheaf.imageSieve φ.hom _ ∈ J U.unop
                rw [Presheaf.imageSieve_app]
                exact J.top_mem _)
           naturality := by
             intro U V f
             ext x
             exact Subtype.ext (NatTrans.naturality_apply φ.hom f x) }

theorem factor_inclusion : factor φ ≫ inclusion φ = φ := by
  ext U x
  rfl

theorem not_isIso_inclusion {U : Cᵒᵖ} (x : G.obj.obj U)
    (hx : Presheaf.imageSieve φ.hom x ∉ J U.unop) : ¬ IsIso (inclusion φ) := by
  intro h
  let _ := h
  have happ : IsIso ((inclusion φ).hom.app U) := by
    change IsIso (((sheafToPresheaf J _ ⋙ (evaluation _ _).obj U)).map (inclusion φ))
    infer_instance
  have hinv := (ConcreteCategory.bijective_of_isIso ((inclusion φ).hom.app U)).surjective x
  obtain ⟨y, rfl⟩ := hinv
  exact hx y.2

end T6.LocalImage

end

section

open CategoryTheory AlgebraicGeometry Limits

namespace T6

universe u

variable {X : Scheme.{u}} {F G : bigFppfAb X} (ε : F ⟶ G)

private noncomputable abbrev liftGroups (X : Scheme.{u}) :=
  sheafCompose (Scheme.fppfTopology.over X) AddCommGrpCat.uliftFunctor.{u+1,u}

private theorem locallySurjective_lift [Sheaf.IsLocallySurjective ε] :
    Sheaf.IsLocallySurjective ((liftGroups X).map ε) where
  imageSieve_mem {U} s := by
    apply (Scheme.fppfTopology.over X).superset_covering _ (Presheaf.imageSieve_mem _ ε.hom s.down)
    intro V f hf
    obtain ⟨t, ht⟩ := hf
    exact ⟨ULift.up t, congrArg ULift.up ht⟩

noncomputable def regularEpi_of_locally_surjective [Sheaf.IsLocallySurjective ε] :
    RegularEpi ε where
  W := pullback ε ε
  left := pullback.fst ε ε
  right := pullback.snd ε ε
  w := pullback.condition
  isColimit := by
    let L := liftGroups X
    let hff : L.FullyFaithful :=
      fullyFaithfulSheafCompose _ AddCommGrpCat.uliftFunctorFullyFaithful
    let _ : L.Full := hff.full
    let _ : L.Faithful := hff.faithful
    let refAll : ReflectsColimitsOfSize.{0,0} L := fullyFaithful_reflectsColimits L
    let refPairs : ReflectsColimitsOfShape WalkingParallelPair L := refAll.reflectsColimitsOfShape
    let _ : ReflectsColimit (parallelPair (pullback.fst ε ε) (pullback.snd ε ε)) L :=
      refPairs.reflectsColimit
    have : Sheaf.IsLocallySurjective (L.map ε) := locallySurjective_lift ε
    have : Epi (L.map ε) := Sheaf.epi_of_isLocallySurjective _
    have := IsRegularEpiCategory.regularEpiOfEpi (L.map ε)
    have : EffectiveEpi (L.map ε) := (isRegularEpi_iff_effectiveEpi _).mp inferInstance
    let _ : PreservesLimit (cospan ε ε) (L ⋙ sheafToPresheaf _ _) := by
      change PreservesLimit (cospan ε ε)
        (sheafToPresheaf _ _ ⋙ (Functor.whiskeringRight _ _ _).obj
          AddCommGrpCat.uliftFunctor.{u+1,u})
      infer_instance
    let _ : PreservesLimit (cospan ε ε) L :=
      preservesLimit_of_reflects_of_preserves L (sheafToPresheaf _ _)
    apply isColimitOfIsColimitCoforkMap L (pullback.condition (f := ε) (g := ε))
    exact isColimitCoforkOfEffectiveEpi (L.map ε) _ (isLimitOfHasPullbackOfPreservesLimit L ε ε)

end T6

end

section

open CategoryTheory AlgebraicGeometry Opposite

namespace T6

universe u

theorem refute_of_noncovering_section {X Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] {F G : bigFppfAb Z} (ε : F ⟶ G) (r : RegularEpi ε)
    {U : (Over X)ᵒᵖ} (s : ((bigFppfPushforward i).obj G).obj.obj U)
    (hs : Presheaf.imageSieve ((bigFppfPushforward i).map ε).hom s ∉
      (Scheme.fppfTopology.over X) U.unop) :
    ¬ (∀ {X' Z' : Scheme.{u}} (j : Z' ⟶ X') [IsClosedImmersion j],
      exactFunctor _ _ (bigFppfPushforward j)) := by
  let ψ := (bigFppfPushforward i).map ε
  exact refute_exactness_of_regular_epi_factor i ε r
    (LocalImage.factor ψ) (LocalImage.inclusion ψ)
    (LocalImage.not_isIso_inclusion ψ s hs) (LocalImage.factor_inclusion ψ)

theorem not_covering_of_test_arrows {C : Type*} [Category C] {J : GrothendieckTopology C}
    {F G : Sheaf J AddCommGrpCat.{u}} (φ : F ⟶ G) {U : C} (s : G.obj.obj (op U))
    (test : ∀ R : Sieve U, R ∈ J U → ∃ (E : C) (f : E ⟶ U),
      R f ∧ Subsingleton (F.obj.obj (op E)) ∧ G.obj.map f.op s ≠ 0) :
    Presheaf.imageSieve φ.hom s ∉ J U := by
  intro h
  obtain ⟨E, f, ⟨a, ha⟩, htriv, hnonzero⟩ := test _ h
  let _ := htriv
  exact hnonzero (by rw [← ha, Subsingleton.elim a 0, map_zero])

theorem refute_of_test_arrows {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    {F G : bigFppfAb Z} (ε : F ⟶ G) [Sheaf.IsLocallySurjective ε]
    {U : Over X} (s : ((bigFppfPushforward i).obj G).obj.obj (op U))
    (test : ∀ R : Sieve U, R ∈ Scheme.fppfTopology.over X U →
      ∃ (E : Over X) (f : E ⟶ U), R f ∧
        Subsingleton (((bigFppfPushforward i).obj F).obj.obj (op E)) ∧
        ((bigFppfPushforward i).obj G).obj.map f.op s ≠ 0) :
    ¬ (∀ {X' Z' : Scheme.{u}} (j : Z' ⟶ X') [IsClosedImmersion j],
      exactFunctor _ _ (bigFppfPushforward j)) :=
  refute_of_noncovering_section i ε (regularEpi_of_locally_surjective ε) s
    (not_covering_of_test_arrows _ s test)

end T6

end

section

open CategoryTheory AlgebraicGeometry Opposite OMA.Bridge155221

namespace T6

universe u
variable {X Z : Scheme.{u}}

noncomputable def augmentation {V W : Over Z} (π : V ⟶ W) : freeSheaf V ⟶ freeSheaf W :=
  (presheafToSheaf (fppfOver Z) AddCommGrpCat.{u}).map
    (Functor.whiskerRight (yoneda.map π) AddCommGrpCat.free)

theorem augmentation_locally_surjective {V W : Over Z} (π : V ⟶ W)
    (hπ : SingleCover (fppfOver Z) π) : Sheaf.IsLocallySurjective (augmentation π) := by
  let ρ := Functor.whiskerRight (yoneda.map π) AddCommGrpCat.free
  let _ : Presheaf.IsLocallySurjective (fppfOver Z) ρ :=
    isLocallySurjective_whiskerRight_free (fppfOver Z) (yoneda.map π) fun U g => by
      refine ⟨(Sieve.generate (Presieve.singleton π)).pullback g,
        (fppfOver Z).pullback_stable g hπ, ?_⟩
      intro U' f hf
      obtain ⟨_, a, b, hb, h⟩ := hf
      cases hb
      exact ⟨a, h⟩
  have fac : toSheafify (fppfOver Z) (freePresheaf V) ≫ (augmentation π).hom =
      ρ ≫ toSheafify (fppfOver Z) (freePresheaf W) :=
    (toSheafify_naturality (fppfOver Z) ρ).symm
  exact Presheaf.isLocallySurjective_of_isLocallySurjective_fac (fppfOver Z) fac

theorem pointSection_ne_zero {U W : Over Z} (g : U ⟶ W)
    (hU : IsStrictlyLocal (fppfOver Z) U) : pointSection W g ≠ 0 := by
  have inj := (freeSheaf_unit_bijective_of_isStrictlyLocal W hU).injective
  intro h
  have h' : (FreeAbelianGroup.of g : FreeAbelianGroup (U ⟶ W)) = 0 := by
    apply inj
    exact h.trans ((toSheafify (fppfOver Z) (freePresheaf W)).app (op U)).hom.map_zero.symm
  have e := congrArg FreeAbelianGroup.toFinsupp h'
  simp at e

theorem sections_trivial {U V : Over Z}
    (hU : IsStrictlyLocal (fppfOver Z) U) (hne : IsEmpty (U ⟶ V)) :
    Subsingleton ((freeSheaf V).obj.obj (op U)) := by
  let _ := hne
  let _ : Subsingleton ((freePresheaf V).obj (op U)) :=
    inferInstanceAs (Subsingleton (FreeAbelianGroup (U ⟶ V)))
  exact (freeSheaf_unit_bijective_of_isStrictlyLocal V hU).surjective.subsingleton

theorem disproof_of_cover_and_tests (i : Z ⟶ X) [IsClosedImmersion i] (T : Over X)
    {V W : Over Z} (π : V ⟶ W) (hπ : SingleCover (fppfOver Z) π)
    (g : (Over.pullback i).obj T ⟶ W)
    (test : ∀ R : Sieve T, R ∈ fppfOver X T → ∃ (E : Over X) (f : E ⟶ T),
      R f ∧ IsStrictlyLocal (fppfOver Z) ((Over.pullback i).obj E) ∧
      IsEmpty ((Over.pullback i).obj E ⟶ V)) :
    ¬ (type_of% @OMA.S_mo_155221.main.{u}) := by
  let _ := augmentation_locally_surjective π hπ
  apply refute_of_test_arrows i (augmentation π) (pointSection W g)
  intro R hR
  obtain ⟨E, f, hf, he, hempty⟩ := test R hR
  refine ⟨E, f, hf, sections_trivial he hempty, ?_⟩
  change (freeSheaf W).obj.map ((Over.pullback i).map f).op (pointSection W g) ≠ 0
  rw [map_pointSection]
  exact pointSection_ne_zero _ he

end T6

end

section

namespace T6

section Noyau

variable {B : Type*} [CommRing B] {S T x1 x2 x3 r11 r12 r13 r22 r23 r33 : B}

theorem assoc_112
    (hS : S ^ 3 = 0)
    (h11 : x1 ^ 2 = S * x2 + S ^ 2 * T * x3 + S ^ 2 * T ^ 2 * r11)
    (h12 : x1 * x2 = S * x3 + S ^ 2 * T ^ 2 * r12)
    (h13 : x1 * x3 = S * T + S ^ 2 * T ^ 2 * r13)
    (h22 : x2 ^ 2 = S * T + S ^ 2 * T * x1 + S ^ 2 * T ^ 2 * r22)
    (h23 : x2 * x3 = T * x1 + S ^ 2 * T ^ 2 * r23) :
    S ^ 2 * T ^ 2 * ((1 - r12) * x1 + r11 * x2) = 0 := by
  linear_combination (-x2) * h11
    + (x1) * h12
    + (S) * h13
    + (-S) * h22
    + (-(S ^ 2 * T)) * h23
    + (-(S * T ^ 3 * r23) + T ^ 2 * r13 - T ^ 2 * r22 - T * x1) * hS

theorem assoc_113
    (hS : S ^ 3 = 0)
    (h11 : x1 ^ 2 = S * x2 + S ^ 2 * T * x3 + S ^ 2 * T ^ 2 * r11)
    (h13 : x1 * x3 = S * T + S ^ 2 * T ^ 2 * r13)
    (h23 : x2 * x3 = T * x1 + S ^ 2 * T ^ 2 * r23)
    (h33 : x3 ^ 2 = T * x2 + S ^ 2 * T ^ 2 * r33) :
    S ^ 2 * T ^ 2 * (-r13 * x1 + x2 + r11 * x3) = 0 := by
  linear_combination (-x3) * h11
    + (x1) * h13
    + (-S) * h23
    + (-(S ^ 2 * T)) * h33
    + (-(S * T ^ 3 * r33) - T ^ 2 * r23) * hS

theorem assoc_122
    (hS : S ^ 3 = 0)
    (h11 : x1 ^ 2 = S * x2 + S ^ 2 * T * x3 + S ^ 2 * T ^ 2 * r11)
    (h12 : x1 * x2 = S * x3 + S ^ 2 * T ^ 2 * r12)
    (h22 : x2 ^ 2 = S * T + S ^ 2 * T * x1 + S ^ 2 * T ^ 2 * r22)
    (h23 : x2 * x3 = T * x1 + S ^ 2 * T ^ 2 * r23) :
    S ^ 2 * T ^ 2 * (-r22 * x1 + r12 * x2) = 0 := by
  linear_combination (S ^ 2 * T) * h11
    + (-x2) * h12
    + (x1) * h22
    + (-S) * h23
    + (S * T ^ 3 * r11 + S * T ^ 2 * x3 - T ^ 2 * r23 + T * x2) * hS

theorem assoc_123
    (hS : S ^ 3 = 0)
    (hT : T ^ 3 = 0)
    (h11 : x1 ^ 2 = S * x2 + S ^ 2 * T * x3 + S ^ 2 * T ^ 2 * r11)
    (h12 : x1 * x2 = S * x3 + S ^ 2 * T ^ 2 * r12)
    (h23 : x2 * x3 = T * x1 + S ^ 2 * T ^ 2 * r23)
    (h33 : x3 ^ 2 = T * x2 + S ^ 2 * T ^ 2 * r33) :
    S ^ 2 * T ^ 2 * (-r23 * x1 + (r12 - 1) * x3) = 0 := by
  linear_combination (T) * h11
    + (-x3) * h12
    + (x1) * h23
    + (-S) * h33
    + (-(T ^ 2 * r33)) * hS
    + (S ^ 2 * r11) * hT

theorem assoc_132
    (hT : T ^ 3 = 0)
    (h11 : x1 ^ 2 = S * x2 + S ^ 2 * T * x3 + S ^ 2 * T ^ 2 * r11)
    (h13 : x1 * x3 = S * T + S ^ 2 * T ^ 2 * r13)
    (h23 : x2 * x3 = T * x1 + S ^ 2 * T ^ 2 * r23) :
    S ^ 2 * T ^ 2 * (-r23 * x1 + r13 * x2 - x3) = 0 := by
  linear_combination (T) * h11
    + (-x2) * h13
    + (x1) * h23
    + (S ^ 2 * r11) * hT

theorem assoc_133
    (hT : T ^ 3 = 0)
    (h12 : x1 * x2 = S * x3 + S ^ 2 * T ^ 2 * r12)
    (h13 : x1 * x3 = S * T + S ^ 2 * T ^ 2 * r13)
    (h33 : x3 ^ 2 = T * x2 + S ^ 2 * T ^ 2 * r33) :
    S ^ 2 * T ^ 2 * (-r33 * x1 + r13 * x3) = 0 := by
  linear_combination (T) * h12
    + (-x3) * h13
    + (x1) * h33
    + (S ^ 2 * r12) * hT

theorem assoc_213
    (hS : S ^ 3 = 0)
    (h12 : x1 * x2 = S * x3 + S ^ 2 * T ^ 2 * r12)
    (h13 : x1 * x3 = S * T + S ^ 2 * T ^ 2 * r13)
    (h33 : x3 ^ 2 = T * x2 + S ^ 2 * T ^ 2 * r33) :
    S ^ 2 * T ^ 2 * (-r13 * x2 + r12 * x3) = 0 := by
  linear_combination (-x3) * h12
    + (x2) * h13
    + (-S) * h33
    + (-(T ^ 2 * r33)) * hS

theorem assoc_223
    (hS : S ^ 3 = 0)
    (hT : T ^ 3 = 0)
    (h12 : x1 * x2 = S * x3 + S ^ 2 * T ^ 2 * r12)
    (h13 : x1 * x3 = S * T + S ^ 2 * T ^ 2 * r13)
    (h22 : x2 ^ 2 = S * T + S ^ 2 * T * x1 + S ^ 2 * T ^ 2 * r22)
    (h23 : x2 * x3 = T * x1 + S ^ 2 * T ^ 2 * r23) :
    S ^ 2 * T ^ 2 * (-r23 * x2 + r22 * x3) = 0 := by
  linear_combination (T) * h12
    + (-(S ^ 2 * T)) * h13
    + (-x3) * h22
    + (x2) * h23
    + (-(S * T ^ 3 * r13) - T ^ 2) * hS
    + (S ^ 2 * r12) * hT

theorem assoc_233
    (hT : T ^ 3 = 0)
    (h13 : x1 * x3 = S * T + S ^ 2 * T ^ 2 * r13)
    (h22 : x2 ^ 2 = S * T + S ^ 2 * T * x1 + S ^ 2 * T ^ 2 * r22)
    (h23 : x2 * x3 = T * x1 + S ^ 2 * T ^ 2 * r23)
    (h33 : x3 ^ 2 = T * x2 + S ^ 2 * T ^ 2 * r33) :
    S ^ 2 * T ^ 2 * (-x1 - r33 * x2 + r23 * x3) = 0 := by
  linear_combination (-T) * h13
    + (T) * h22
    + (-x3) * h23
    + (x2) * h33
    + (-(S ^ 2 * r13) + S ^ 2 * r22) * hT

theorem sigma_mul_x2
    (a113 : S ^ 2 * T ^ 2 * (-r13 * x1 + x2 + r11 * x3) = 0)
    (a122 : S ^ 2 * T ^ 2 * (-r22 * x1 + r12 * x2) = 0)
    (a132 : S ^ 2 * T ^ 2 * (-r23 * x1 + r13 * x2 - x3) = 0)
    (a213 : S ^ 2 * T ^ 2 * (-r13 * x2 + r12 * x3) = 0)
    (a223 : S ^ 2 * T ^ 2 * (-r23 * x2 + r22 * x3) = 0)
    (a233 : S ^ 2 * T ^ 2 * (-x1 - r33 * x2 + r23 * x3) = 0) :
    S ^ 2 * T ^ 2 * x2 = 0 := by
  linear_combination (-r12 - r22 * r33 + r23 ^ 2 + 1) * a113
    + (1) * a122
    + (r11 + r12 * r33 - r13 * r23) * a132
    + (r11 - r13 * r23 - r22 * r33 ^ 2 + r23 ^ 2 * r33 + r33) * a213
    + (r11 * r33 + r12 * r33 ^ 2 - r13 * r23 * r33 + r23) * a223
    + (-(r11 * r23) + r12 * r13 - r12 * r23 * r33 + r13 * r22 * r33 - r13 - r22) * a233

theorem sigma_mul_x3
    (a112 : S ^ 2 * T ^ 2 * ((1 - r12) * x1 + r11 * x2) = 0)
    (a113 : S ^ 2 * T ^ 2 * (-r13 * x1 + x2 + r11 * x3) = 0)
    (a122 : S ^ 2 * T ^ 2 * (-r22 * x1 + r12 * x2) = 0)
    (a132 : S ^ 2 * T ^ 2 * (-r23 * x1 + r13 * x2 - x3) = 0)
    (a213 : S ^ 2 * T ^ 2 * (-r13 * x2 + r12 * x3) = 0)
    (a223 : S ^ 2 * T ^ 2 * (-r23 * x2 + r22 * x3) = 0)
    (a233 : S ^ 2 * T ^ 2 * (-x1 - r33 * x2 + r23 * x3) = 0) :
    S ^ 2 * T ^ 2 * x3 = 0 := by
  linear_combination (-r23) * a112
    + (r12 * r22 + r22 ^ 2 * r33 - r22 * r23 ^ 2) * a113
    + (r13 - r22) * a122
    + (-(r11 * r22) - r12 * r22 * r33 - r12 + r13 * r22 * r23 - 1) * a132
    + (-(r11 * r22) + r13 * r22 * r23 + r22 ^ 2 * r33 ^ 2 - r22 * r23 ^ 2 * r33 + r22 * r33
        - 2 * r23 ^ 2 - 1) * a213
    + (-(r11 * r22 * r33) - r11 - r12 * r22 * r33 ^ 2 - 2 * r12 * r33 + r13 * r22 * r23 * r33
        + 2 * r13 * r23 - r22 * r23) * a223
    + (r11 * r22 * r23 - r12 * r13 * r22 + r12 * r22 * r23 * r33 + 2 * r12 * r23
        - r13 * r22 ^ 2 * r33 - r13 * r22 + r22 ^ 2) * a233

theorem sigma_mul_x1
    (a233 : S ^ 2 * T ^ 2 * (-x1 - r33 * x2 + r23 * x3) = 0)
    (e2 : S ^ 2 * T ^ 2 * x2 = 0) (e3 : S ^ 2 * T ^ 2 * x3 = 0) :
    S ^ 2 * T ^ 2 * x1 = 0 := by
  linear_combination (-1) * a233 - r33 * e2 + r23 * e3

theorem sigma_mul_x
    (hS : S ^ 3 = 0) (hT : T ^ 3 = 0)
    (h11 : x1 ^ 2 = S * x2 + S ^ 2 * T * x3 + S ^ 2 * T ^ 2 * r11)
    (h12 : x1 * x2 = S * x3 + S ^ 2 * T ^ 2 * r12)
    (h13 : x1 * x3 = S * T + S ^ 2 * T ^ 2 * r13)
    (h22 : x2 ^ 2 = S * T + S ^ 2 * T * x1 + S ^ 2 * T ^ 2 * r22)
    (h23 : x2 * x3 = T * x1 + S ^ 2 * T ^ 2 * r23)
    (h33 : x3 ^ 2 = T * x2 + S ^ 2 * T ^ 2 * r33) :
    S ^ 2 * T ^ 2 * x1 = 0 ∧ S ^ 2 * T ^ 2 * x2 = 0 ∧ S ^ 2 * T ^ 2 * x3 = 0 := by
  have a112 := assoc_112 hS h11 h12 h13 h22 h23
  have a113 := assoc_113 hS h11 h13 h23 h33
  have a122 := assoc_122 hS h11 h12 h22 h23
  have a132 := assoc_132 hT h11 h13 h23
  have a213 := assoc_213 hS h12 h13 h33
  have a223 := assoc_223 hS hT h12 h13 h22 h23
  have a233 := assoc_233 hT h13 h22 h23 h33
  have e2 := sigma_mul_x2 a113 a122 a132 a213 a223 a233
  have e3 := sigma_mul_x3 a112 a113 a122 a132 a213 a223 a233
  exact ⟨sigma_mul_x1 a233 e2 e3, e2, e3⟩

variable {ξ1 ξ2 ξ3 ζ1 ζ2 ζ3 : B}

theorem small_1 (hT : T ^ 3 = 0)
    (hx1 : ξ1 * S + ζ1 * T = x1) (hx2 : ξ2 * S + ζ2 * T = x2)
    (h11 : x1 ^ 2 = S * x2 + S ^ 2 * T * x3 + S ^ 2 * T ^ 2 * r11) :
    S ^ 2 * T ^ 2 * (ξ1 ^ 2 - ξ2) = 0 := by
  subst hx1 hx2
  linear_combination (T ^ 2) * h11
    + (S ^ 2 * T * r11 + S ^ 2 * x3 - 2 * S * ξ1 * ζ1 + S * ζ2 - T * ζ1 ^ 2) * hT

theorem small_2 (hT : T ^ 3 = 0)
    (hx1 : ξ1 * S + ζ1 * T = x1) (hx2 : ξ2 * S + ζ2 * T = x2) (hx3 : ξ3 * S + ζ3 * T = x3)
    (h12 : x1 * x2 = S * x3 + S ^ 2 * T ^ 2 * r12) :
    S ^ 2 * T ^ 2 * (ξ1 * ξ2 - ξ3) = 0 := by
  subst hx1 hx2 hx3
  linear_combination (T ^ 2) * h12
    + (S ^ 2 * T * r12 - S * ξ1 * ζ2 - S * ξ2 * ζ1 + S * ζ3 - T * ζ1 * ζ2) * hT

theorem small_3 (hT : T ^ 3 = 0)
    (hx1 : ξ1 * S + ζ1 * T = x1) (hx3 : ξ3 * S + ζ3 * T = x3)
    (h13 : x1 * x3 = S * T + S ^ 2 * T ^ 2 * r13) :
    S ^ 2 * T ^ 2 * (ξ1 * ξ3) = 0 := by
  subst hx1 hx3
  linear_combination (T ^ 2) * h13
    + (S ^ 2 * T * r13 - S * ξ1 * ζ3 - S * ξ3 * ζ1 + S - T * ζ1 * ζ3) * hT

theorem small_4 (hS : S ^ 3 = 0) (hT : T ^ 3 = 0)
    (hx1 : ξ1 * S + ζ1 * T = x1) (hx3 : ξ3 * S + ζ3 * T = x3)
    (h13 : x1 * x3 = S * T + S ^ 2 * T ^ 2 * r13) :
    S ^ 2 * T ^ 2 * (ξ1 * ζ3 + ζ1 * ξ3 - 1) = 0 := by
  subst hx1 hx3
  linear_combination (S * T) * h13
    + (T ^ 3 * r13 - T * ξ1 * ξ3) * hS
    + (-(S * ζ1 * ζ3)) * hT

theorem one_mem_of_small (J : Ideal B) {a b2 b3 c1 c3 : B}
    (m1 : a ^ 2 - b2 ∈ J) (m2 : a * b2 - b3 ∈ J) (m3 : a * b3 ∈ J)
    (m4 : a * c3 + c1 * b3 - 1 ∈ J) : (1 : B) ∈ J := by
  have h4 : a ^ 4 ∈ J := by
    have : a ^ 4 = a ^ 2 * (a ^ 2 - b2) + a * (a * b2 - b3) + a * b3 := by ring
    rw [this]
    exact J.add_mem (J.add_mem (J.mul_mem_left _ m1) (J.mul_mem_left _ m2)) m3
  have hw : a * (c3 + c1 * a ^ 2) - 1 ∈ J := by
    have : a * (c3 + c1 * a ^ 2) - 1
        = (a * c3 + c1 * b3 - 1) + c1 * a * (a ^ 2 - b2) + c1 * (a * b2 - b3) := by ring
    rw [this]
    exact J.add_mem (J.add_mem m4 (J.mul_mem_left _ m1)) (J.mul_mem_left _ m2)
  have : (1 : B) = (c3 + c1 * a ^ 2) ^ 4 * a ^ 4
      - (1 + a * (c3 + c1 * a ^ 2) + (a * (c3 + c1 * a ^ 2)) ^ 2 + (a * (c3 + c1 * a ^ 2)) ^ 3)
        * (a * (c3 + c1 * a ^ 2) - 1) := by ring
  rw [this]
  exact J.sub_mem (J.mul_mem_left _ h4) (J.mul_mem_left _ hw)

theorem one_eq_zero_of_one_mem (hS : S ^ 3 = 0) (hT : T ^ 3 = 0)
    (h : (1 : B) ∈ Ideal.span {S, T}) : (1 : B) = 0 := by
  obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp h
  linear_combination
    (-(1 + (u * S + v * T) + (u * S + v * T) ^ 2 + (u * S + v * T) ^ 3 + (u * S + v * T) ^ 4)) * huv
    + (10 * u ^ 3 * v ^ 2 * T ^ 2 + 5 * u ^ 4 * v * S * T + u ^ 5 * S ^ 2) * hS
    + (v ^ 5 * T ^ 2 + 5 * u * S * v ^ 4 * T + 10 * u ^ 2 * S ^ 2 * v ^ 3) * hT

def IsPoint (S T x1 x2 x3 : B) : Prop :=
  ∃ r11 r12 r13 r22 r23 r33 : B,
    x1 ^ 2 = S * x2 + S ^ 2 * T * x3 + S ^ 2 * T ^ 2 * r11 ∧
    x1 * x2 = S * x3 + S ^ 2 * T ^ 2 * r12 ∧
    x1 * x3 = S * T + S ^ 2 * T ^ 2 * r13 ∧
    x2 ^ 2 = S * T + S ^ 2 * T * x1 + S ^ 2 * T ^ 2 * r22 ∧
    x2 * x3 = T * x1 + S ^ 2 * T ^ 2 * r23 ∧
    x3 ^ 2 = T * x2 + S ^ 2 * T ^ 2 * r33

theorem noyau (hS : S ^ 3 = 0) (hT : T ^ 3 = 0)
    (hF : ∀ b : B, S ^ 2 * T ^ 2 * b = 0 → b ∈ Ideal.span {S, T})
    (hx : IsPoint S T x1 x2 x3) : (1 : B) = 0 := by
  obtain ⟨r11, r12, r13, r22, r23, r33, h11, h12, h13, h22, h23, h33⟩ := hx
  
  obtain ⟨e1, e2, e3⟩ := sigma_mul_x hS hT h11 h12 h13 h22 h23 h33
  
  obtain ⟨ξ1, ζ1, hx1⟩ := Ideal.mem_span_pair.mp (hF x1 e1)
  obtain ⟨ξ2, ζ2, hx2⟩ := Ideal.mem_span_pair.mp (hF x2 e2)
  obtain ⟨ξ3, ζ3, hx3⟩ := Ideal.mem_span_pair.mp (hF x3 e3)
  
  have m1 := hF _ (small_1 hT hx1 hx2 h11)
  have m2 := hF _ (small_2 hT hx1 hx2 hx3 h12)
  have m3 := hF _ (small_3 hT hx1 hx3 h13)
  have m4 := hF _ (small_4 hS hT hx1 hx3 h13)
  
  exact one_eq_zero_of_one_mem hS hT (one_mem_of_small _ m1 m2 m3 m4)

end Noyau

section Platitude

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]

theorem mem_map_of_flat {f : A} {M : Ideal A} (hann : ∀ a : A, f * a = 0 → a ∈ M) {b : B}
    (hb : algebraMap A B f * b = 0) : b ∈ M.map (algebraMap A B) := by
  have h0 : ∑ i : Fin 1, (fun _ : Fin 1 => f) i • (fun _ : Fin 1 => b) i = 0 := by
    rw [Fin.sum_univ_one, Algebra.smul_def]
    exact hb
  obtain ⟨n, a, y, hby, hfa⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := fun _ : Fin 1 => f) (x := fun _ : Fin 1 => b) h0
  have hb' : b = ∑ j, a 0 j • y j := hby 0
  rw [hb']
  refine Ideal.sum_mem _ fun j _ => ?_
  rw [Algebra.smul_def]
  have hj : f * a 0 j = 0 := by
    have h := hfa j
    rw [Fin.sum_univ_one] at h
    exact h
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hann _ hj))

theorem subsingleton_of_flat {s t : A} (hs : s ^ 3 = 0) (ht : t ^ 3 = 0)
    (hann : ∀ a : A, s ^ 2 * t ^ 2 * a = 0 → a ∈ Ideal.span {s, t})
    {x1 x2 x3 : B} (hx : IsPoint (algebraMap A B s) (algebraMap A B t) x1 x2 x3) :
    Subsingleton B := by
  refine subsingleton_of_zero_eq_one (noyau ?_ ?_ ?_ hx).symm
  · rw [← map_pow, hs, map_zero]
  · rw [← map_pow, ht, map_zero]
  · intro b hb
    have h := mem_map_of_flat hann (b := b) (by simpa only [map_mul, map_pow] using hb)
    simpa only [Ideal.map_span, Set.image_pair] using h

end Platitude

noncomputable section Anneau

open MvPolynomial

variable (k : Type*) [CommRing k]

def J : Ideal (MvPolynomial (Fin 2) k) := Ideal.span {X 0 ^ 3, X 1 ^ 3}

abbrev A : Type _ := MvPolynomial (Fin 2) k ⧸ J k

instance instCommRingA : CommRing (A k) := Ideal.Quotient.commRing (J k)

def s : A k := Ideal.Quotient.mk (J k) (X 0)

def t : A k := Ideal.Quotient.mk (J k) (X 1)

theorem s_pow_three : s k ^ 3 = 0 := by
  rw [s, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

theorem t_pow_three : t k ^ 3 = 0 := by
  rw [t, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

variable {k}

theorem coeff_eq_zero_of_mem_J {p : MvPolynomial (Fin 2) k} (hp : p ∈ J k) (m : Fin 2 →₀ ℕ)
    (h0 : m 0 < 3) (h1 : m 1 < 3) : coeff m p = 0 := by
  have hJ : J k = Ideal.span ((fun e => monomial e (1 : k)) ''
      {Finsupp.single 0 3, Finsupp.single 1 3}) := by
    simp [J, Set.image_pair, X_pow_eq_monomial]
  rw [hJ, mem_ideal_span_monomial_image] at hp
  by_contra hne
  obtain ⟨e, he, hle⟩ := hp m (mem_support_iff.mpr hne)
  rcases he with rfl | rfl
  · have := hle 0
    simp at this
    omega
  · have := hle 1
    simp at this
    omega

theorem mk_mem_span_of_coeff_zero {p : MvPolynomial (Fin 2) k} (h : coeff 0 p = 0) :
    Ideal.Quotient.mk (J k) p ∈ Ideal.span {s k, t k} := by
  have hp : p ∈ Ideal.span (X '' ({0, 1} : Set (Fin 2)) : Set (MvPolynomial (Fin 2) k)) := by
    rw [mem_ideal_span_X_image]
    intro m hm
    by_contra hcon
    have hm0 : m = 0 := by
      ext i
      fin_cases i
      · by_contra h0
        exact hcon ⟨0, by simp, h0⟩
      · by_contra h1
        exact hcon ⟨1, by simp, h1⟩
    rw [mem_support_iff, hm0] at hm
    exact hm h
  have h2 := Ideal.mem_map_of_mem (Ideal.Quotient.mk (J k)) hp
  rw [Ideal.map_span, Set.image_pair, Set.image_pair] at h2
  exact h2

theorem ann_sigma (a : A k) (h : s k ^ 2 * t k ^ 2 * a = 0) : a ∈ Ideal.span {s k, t k} := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  apply mk_mem_span_of_coeff_zero
  have hmem : monomial (Finsupp.single 0 2 + Finsupp.single 1 2) (1 : k) * p ∈ J k := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← h, s, t, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
      X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
  have hc := coeff_eq_zero_of_mem_J hmem (Finsupp.single 0 2 + Finsupp.single 1 2)
    (by simp) (by simp)
  rwa [coeff_monomial_mul', if_pos le_rfl, one_mul, tsub_self] at hc

end Anneau

noncomputable section Final

open MvPolynomial

variable (k : Type*) [CommRing k]

def sig : A k := s k ^ 2 * t k ^ 2

def I : Ideal (A k) := Ideal.span {sig k}

theorem sig_ne_zero [Nontrivial k] : sig k ≠ 0 := by
  intro h
  have hmem : monomial (Finsupp.single 0 2 + Finsupp.single 1 2) (1 : k) ∈ J k := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← h, sig, s, t, ← map_pow, ← map_pow, ← map_mul,
      X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
  have hc := coeff_eq_zero_of_mem_J hmem (Finsupp.single 0 2 + Finsupp.single 1 2)
    (by simp) (by simp)
  rw [coeff_monomial, if_pos rfl] at hc
  exact one_ne_zero hc

def relIdeal : Ideal (MvPolynomial (Fin 3) (A k)) :=
  Ideal.span
    {C (sig k),
     X 0 ^ 2 - (C (s k) * X 1 + C (s k ^ 2 * t k) * X 2),
     X 0 * X 1 - C (s k) * X 2,
     X 0 * X 2 - C (s k * t k),
     X 1 ^ 2 - (C (s k * t k) + C (s k ^ 2 * t k) * X 0),
     X 1 * X 2 - C (t k) * X 0,
     X 2 ^ 2 - C (t k) * X 1}

abbrev Calg : Type _ := MvPolynomial (Fin 3) (A k) ⧸ relIdeal k

variable {k}
variable {B : Type*} [CommRing B] [Algebra (A k) B]

theorem isPoint_of_algHom
    (φ : Calg k →ₐ[A k] B ⧸ (I k).map (algebraMap (A k) B)) :
    ∃ x1 x2 x3 : B, IsPoint (algebraMap (A k) B (s k)) (algebraMap (A k) B (t k)) x1 x2 x3 := by
  set IB : Ideal B := (I k).map (algebraMap (A k) B) with hIBdef
  have hIB : IB = Ideal.span {algebraMap (A k) B (s k) ^ 2 * algebraMap (A k) B (t k) ^ 2} := by
    rw [hIBdef, I, Ideal.map_span, Set.image_singleton, sig, map_mul, map_pow, map_pow]
  
  choose x hx using fun i : Fin 3 =>
    Ideal.Quotient.mk_surjective (I := IB) (φ (Ideal.Quotient.mk (relIdeal k) (X i)))
  
  have hπ : ∀ p : MvPolynomial (Fin 3) (A k),
      Ideal.Quotient.mk IB (aeval x p) = φ (Ideal.Quotient.mk (relIdeal k) p) := by
    intro p
    have hcomp : (Ideal.Quotient.mkₐ (A k) IB).comp (aeval x)
        = φ.comp (Ideal.Quotient.mkₐ (A k) (relIdeal k)) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [hx i]
    exact DFunLike.congr_fun hcomp p
  
  have hmem : ∀ p ∈ relIdeal k, aeval x p ∈ IB := by
    intro p hp
    rw [← Ideal.Quotient.eq_zero_iff_mem, hπ, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  have key : ∀ p ∈ relIdeal k, ∃ r : B, aeval x p
      = algebraMap (A k) B (s k) ^ 2 * algebraMap (A k) B (t k) ^ 2 * r := by
    intro p hp
    have h := hmem p hp
    rw [hIB] at h
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp h
    exact ⟨r, by rw [← hr, mul_comm]⟩
  obtain ⟨r11, h11⟩ := key (X 0 ^ 2 - (C (s k) * X 1 + C (s k ^ 2 * t k) * X 2))
    (Ideal.subset_span (by simp))
  obtain ⟨r12, h12⟩ := key (X 0 * X 1 - C (s k) * X 2) (Ideal.subset_span (by simp))
  obtain ⟨r13, h13⟩ := key (X 0 * X 2 - C (s k * t k)) (Ideal.subset_span (by simp))
  obtain ⟨r22, h22⟩ := key (X 1 ^ 2 - (C (s k * t k) + C (s k ^ 2 * t k) * X 0))
    (Ideal.subset_span (by simp))
  obtain ⟨r23, h23⟩ := key (X 1 * X 2 - C (t k) * X 0) (Ideal.subset_span (by simp))
  obtain ⟨r33, h33⟩ := key (X 2 ^ 2 - C (t k) * X 1) (Ideal.subset_span (by simp))
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C] at h11 h12 h13 h22 h23 h33
  refine ⟨x 0, x 1, x 2, r11, r12, r13, r22, r23, r33, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h11
  · linear_combination h12
  · linear_combination h13
  · linear_combination h22
  · linear_combination h23
  · linear_combination h33

variable [Module.Flat (A k) B]

theorem subsingleton_of_isPoint {x1 x2 x3 : B}
    (hx : IsPoint (algebraMap (A k) B (s k)) (algebraMap (A k) B (t k)) x1 x2 x3) :
    Subsingleton B :=
  subsingleton_of_flat (s_pow_three k) (t_pow_three k) ann_sigma hx

theorem not_dominated (φ : Calg k →ₐ[A k] B ⧸ (I k).map (algebraMap (A k) B)) :
    Subsingleton B := by
  obtain ⟨x1, x2, x3, hx⟩ := isPoint_of_algHom φ
  exact subsingleton_of_isPoint hx

theorem isEmpty_of_nontrivial [Nontrivial B] :
    IsEmpty (Calg k →ₐ[A k] B ⧸ (I k).map (algebraMap (A k) B)) :=
  ⟨fun φ => not_subsingleton B (not_dominated φ)⟩

end Final

noncomputable section Structure

open MvPolynomial

variable (k : Type*) [CommRing k]

abbrev Abar : Type _ := A k ⧸ I k

instance instCommRingAbar : CommRing (Abar k) := Ideal.Quotient.commRing (I k)

def sb : Abar k := Ideal.Quotient.mk (I k) (s k)

def tb : Abar k := Ideal.Quotient.mk (I k) (t k)

theorem mk_sig : Ideal.Quotient.mk (I k) (sig k) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

theorem sb_pow_three : sb k ^ 3 = 0 := by
  rw [sb, ← map_pow, s_pow_three, map_zero]

theorem sb_sq_mul_tb_sq : sb k ^ 2 * tb k ^ 2 = 0 := by
  rw [sb, tb, ← map_pow, ← map_pow, ← map_mul]
  exact mk_sig k

structure Model where
  c0 : Abar k
  c1 : Abar k
  c2 : Abar k
  c3 : Abar k

namespace Model

theorem eq_of_coords {x y : Model k}
    (h₀ : x.c0 = y.c0) (h₁ : x.c1 = y.c1)
    (h₂ : x.c2 = y.c2) (h₃ : x.c3 = y.c3) : x = y := by
  cases x
  cases y
  congr 1

variable {k}

instance : Zero (Model k) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (Model k) := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add (Model k) := ⟨fun a b => ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩⟩
instance : Neg (Model k) := ⟨fun a => ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩⟩

instance : Mul (Model k) := ⟨fun a b =>
  ⟨a.c0 * b.c0 + sb k * tb k * (a.c1 * b.c3 + a.c3 * b.c1) + sb k * tb k * (a.c2 * b.c2),
   a.c0 * b.c1 + a.c1 * b.c0 + sb k ^ 2 * tb k * (a.c2 * b.c2) + tb k * (a.c2 * b.c3 + a.c3 * b.c2),
   a.c0 * b.c2 + a.c2 * b.c0 + sb k * (a.c1 * b.c1) + tb k * (a.c3 * b.c3),
   a.c0 * b.c3 + a.c3 * b.c0 + sb k ^ 2 * tb k * (a.c1 * b.c1)
     + sb k * (a.c1 * b.c2 + a.c2 * b.c1)⟩⟩

@[simp] theorem zero_c0 : (0 : Model k).c0 = 0 := rfl
@[simp] theorem zero_c1 : (0 : Model k).c1 = 0 := rfl
@[simp] theorem zero_c2 : (0 : Model k).c2 = 0 := rfl
@[simp] theorem zero_c3 : (0 : Model k).c3 = 0 := rfl
@[simp] theorem one_c0 : (1 : Model k).c0 = 1 := rfl
@[simp] theorem one_c1 : (1 : Model k).c1 = 0 := rfl
@[simp] theorem one_c2 : (1 : Model k).c2 = 0 := rfl
@[simp] theorem one_c3 : (1 : Model k).c3 = 0 := rfl
@[simp] theorem add_c0 (a b : Model k) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] theorem add_c1 (a b : Model k) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] theorem add_c2 (a b : Model k) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] theorem add_c3 (a b : Model k) : (a + b).c3 = a.c3 + b.c3 := rfl
@[simp] theorem neg_c0 (a : Model k) : (-a).c0 = -a.c0 := rfl
@[simp] theorem neg_c1 (a : Model k) : (-a).c1 = -a.c1 := rfl
@[simp] theorem neg_c2 (a : Model k) : (-a).c2 = -a.c2 := rfl
@[simp] theorem neg_c3 (a : Model k) : (-a).c3 = -a.c3 := rfl
@[simp] theorem mul_c0 (a b : Model k) : (a * b).c0
    = a.c0 * b.c0 + sb k * tb k * (a.c1 * b.c3 + a.c3 * b.c1) + sb k * tb k * (a.c2 * b.c2) := rfl
@[simp] theorem mul_c1 (a b : Model k) : (a * b).c1
    = a.c0 * b.c1 + a.c1 * b.c0 + sb k ^ 2 * tb k * (a.c2 * b.c2)
      + tb k * (a.c2 * b.c3 + a.c3 * b.c2) := rfl
@[simp] theorem mul_c2 (a b : Model k) : (a * b).c2
    = a.c0 * b.c2 + a.c2 * b.c0 + sb k * (a.c1 * b.c1) + tb k * (a.c3 * b.c3) := rfl
@[simp] theorem mul_c3 (a b : Model k) : (a * b).c3
    = a.c0 * b.c3 + a.c3 * b.c0 + sb k ^ 2 * tb k * (a.c1 * b.c1)
      + sb k * (a.c1 * b.c2 + a.c2 * b.c1) := rfl

instance : CommRing (Model k) :=
  CommRing.ofMinimalAxioms
    (by intro a b c; apply Model.eq_of_coords <;> simp [add_assoc])
    (by intro a; apply Model.eq_of_coords <;> simp)
    (by intro a; apply Model.eq_of_coords <;> simp)
    (by
      intro a b c
      apply Model.eq_of_coords
      · simp only [mul_c0, mul_c1, mul_c2, mul_c3]
        linear_combination
          (a.c2 * b.c2 * c.c3 * tb k ^ 2 - a.c3 * b.c2 * c.c2 * tb k ^ 2) * sb_pow_three k
      · simp only [mul_c0, mul_c1, mul_c2, mul_c3]
        linear_combination
          (a.c1 * b.c1 * c.c2 * tb k - a.c2 * b.c1 * c.c1 * tb k) * sb_pow_three k
          + (a.c1 * b.c1 * c.c2 - a.c2 * b.c1 * c.c1 - a.c2 * b.c3 * c.c3 + a.c3 * b.c3 * c.c2)
            * sb_sq_mul_tb_sq k
      · simp only [mul_c0, mul_c1, mul_c2, mul_c3]
        linear_combination
          (-(a.c1 * b.c2 * c.c2 * tb k) + a.c2 * b.c2 * c.c1 * tb k) * sb_pow_three k
          + (a.c1 * b.c1 * c.c3 - a.c3 * b.c1 * c.c1) * sb_sq_mul_tb_sq k
      · simp only [mul_c0, mul_c1, mul_c2, mul_c3]
        linear_combination
          (-(a.c1 * b.c2 * c.c2 * sb k * tb k ^ 2) + a.c2 * b.c2 * c.c1 * sb k * tb k ^ 2)
            * sb_pow_three k
          + (-(a.c1 * b.c2 * c.c3) - a.c1 * b.c3 * c.c2 + a.c2 * b.c3 * c.c1 + a.c3 * b.c2 * c.c1)
            * sb_sq_mul_tb_sq k)
    (by intro a b; apply Model.eq_of_coords <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3] <;> ring)
    (by intro a; apply Model.eq_of_coords <;> simp)
    (by
      intro a b c
      apply Model.eq_of_coords <;> simp only [mul_c0, mul_c1, mul_c2, mul_c3, add_c0, add_c1, add_c2, add_c3] <;> ring)

theorem sub_c0 (a b : Model k) : (a - b).c0 = a.c0 - b.c0 := by
  rw [sub_eq_add_neg, add_c0, neg_c0, sub_eq_add_neg]
theorem sub_c1 (a b : Model k) : (a - b).c1 = a.c1 - b.c1 := by
  rw [sub_eq_add_neg, add_c1, neg_c1, sub_eq_add_neg]
theorem sub_c2 (a b : Model k) : (a - b).c2 = a.c2 - b.c2 := by
  rw [sub_eq_add_neg, add_c2, neg_c2, sub_eq_add_neg]
theorem sub_c3 (a b : Model k) : (a - b).c3 = a.c3 - b.c3 := by
  rw [sub_eq_add_neg, add_c3, neg_c3, sub_eq_add_neg]

def ofA : A k →+* Model k where
  toFun a := ⟨Ideal.Quotient.mk (I k) a, 0, 0, 0⟩
  map_one' := by apply Model.eq_of_coords <;> simp
  map_mul' a b := by apply Model.eq_of_coords <;> simp
  map_zero' := by apply Model.eq_of_coords <;> simp
  map_add' a b := by apply Model.eq_of_coords <;> simp

instance : Algebra (A k) (Model k) := (ofA (k := k)).toAlgebra

@[simp] theorem algebraMap_c0 (a : A k) :
    (algebraMap (A k) (Model k) a).c0 = Ideal.Quotient.mk (I k) a := rfl
@[simp] theorem algebraMap_c1 (a : A k) : (algebraMap (A k) (Model k) a).c1 = 0 := rfl
@[simp] theorem algebraMap_c2 (a : A k) : (algebraMap (A k) (Model k) a).c2 = 0 := rfl
@[simp] theorem algebraMap_c3 (a : A k) : (algebraMap (A k) (Model k) a).c3 = 0 := rfl

@[simp] theorem smul_c0 (a : A k) (m : Model k) :
    (a • m).c0 = Ideal.Quotient.mk (I k) a * m.c0 := by simp [Algebra.smul_def]
@[simp] theorem smul_c1 (a : A k) (m : Model k) :
    (a • m).c1 = Ideal.Quotient.mk (I k) a * m.c1 := by simp [Algebra.smul_def]
@[simp] theorem smul_c2 (a : A k) (m : Model k) :
    (a • m).c2 = Ideal.Quotient.mk (I k) a * m.c2 := by simp [Algebra.smul_def]
@[simp] theorem smul_c3 (a : A k) (m : Model k) :
    (a • m).c3 = Ideal.Quotient.mk (I k) a * m.c3 := by simp [Algebra.smul_def]

def coordEquiv : Model k ≃ₗ[A k] (Fin 4 → Abar k) where
  toFun m := ![m.c0, m.c1, m.c2, m.c3]
  invFun f := ⟨f 0, f 1, f 2, f 3⟩
  map_add' a b := by
    ext i
    fin_cases i <;> simp
  map_smul' a m := by
    ext i
    fin_cases i <;> simp [Algebra.smul_def]
  left_inv m := rfl
  right_inv f := by
    ext i
    fin_cases i <;> rfl

def gen : Fin 3 → Model k := ![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

end Model

variable {k}

theorem aeval_gen_eq_zero (p : MvPolynomial (Fin 3) (A k)) (hp : p ∈ relIdeal k) :
    aeval (Model.gen (k := k)) p = 0 := by
  have hle : relIdeal k ≤ RingHom.ker (aeval (Model.gen (k := k))) := by
    rw [relIdeal, Ideal.span_le]
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      apply Model.eq_of_coords <;>
      simp [Model.gen, Model.sub_c0, Model.sub_c1, Model.sub_c2, Model.sub_c3, sb, tb, mk_sig,
        pow_two]
  exact hle hp

def toModel : Calg k →ₐ[A k] Model k :=
  Ideal.Quotient.liftₐ (relIdeal k) (aeval Model.gen) aeval_gen_eq_zero

theorem toModel_mk (p : MvPolynomial (Fin 3) (A k)) :
    toModel (Ideal.Quotient.mk (relIdeal k) p) = aeval Model.gen p := rfl

def rep (a0 a1 a2 a3 : A k) : MvPolynomial (Fin 3) (A k) :=
  C a0 + C a1 * X 0 + C a2 * X 1 + C a3 * X 2

theorem aeval_rep (a0 a1 a2 a3 : A k) :
    aeval (Model.gen (k := k)) (rep a0 a1 a2 a3)
      = ⟨Ideal.Quotient.mk (I k) a0, Ideal.Quotient.mk (I k) a1, Ideal.Quotient.mk (I k) a2,
          Ideal.Quotient.mk (I k) a3⟩ := by
  apply Model.eq_of_coords <;> simp [rep, Model.gen]

theorem exists_rep (p : MvPolynomial (Fin 3) (A k)) :
    ∃ a0 a1 a2 a3 : A k, p - rep a0 a1 a2 a3 ∈ relIdeal k := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨a, 0, 0, 0, by simp [rep]⟩
  | add p q hp hq =>
    obtain ⟨a0, a1, a2, a3, ha⟩ := hp
    obtain ⟨b0, b1, b2, b3, hb⟩ := hq
    refine ⟨a0 + b0, a1 + b1, a2 + b2, a3 + b3, ?_⟩
    have h : p + q - rep (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3)
        = (p - rep a0 a1 a2 a3) + (q - rep b0 b1 b2 b3) := by
      simp only [rep, map_add]
      ring
    rw [h]
    exact Ideal.add_mem _ ha hb
  | mul_X p i hp =>
    obtain ⟨a0, a1, a2, a3, ha⟩ := hp
    fin_cases i
    · refine ⟨a3 * (s k * t k), a0, a1 * s k, a1 * (s k ^ 2 * t k) + a2 * s k, ?_⟩
      have h : p * X 0 - rep (a3 * (s k * t k)) a0 (a1 * s k) (a1 * (s k ^ 2 * t k) + a2 * s k)
          = (p - rep a0 a1 a2 a3) * X 0
            + C a1 * (X 0 ^ 2 - (C (s k) * X 1 + C (s k ^ 2 * t k) * X 2))
            + C a2 * (X 0 * X 1 - C (s k) * X 2)
            + C a3 * (X 0 * X 2 - C (s k * t k)) := by
        simp only [rep, map_add, map_mul]
        ring
      show p * X 0 - rep (a3 * (s k * t k)) a0 (a1 * s k) (a1 * (s k ^ 2 * t k) + a2 * s k)
        ∈ relIdeal k
      rw [h]
      exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha)
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · refine ⟨a2 * (s k * t k), a2 * (s k ^ 2 * t k) + a3 * t k, a0, a1 * s k, ?_⟩
      have h : p * X 1 - rep (a2 * (s k * t k)) (a2 * (s k ^ 2 * t k) + a3 * t k) a0 (a1 * s k)
          = (p - rep a0 a1 a2 a3) * X 1
            + C a1 * (X 0 * X 1 - C (s k) * X 2)
            + C a2 * (X 1 ^ 2 - (C (s k * t k) + C (s k ^ 2 * t k) * X 0))
            + C a3 * (X 1 * X 2 - C (t k) * X 0) := by
        simp only [rep, map_add, map_mul]
        ring
      show p * X 1 - rep (a2 * (s k * t k)) (a2 * (s k ^ 2 * t k) + a3 * t k) a0 (a1 * s k)
        ∈ relIdeal k
      rw [h]
      exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha)
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · refine ⟨a1 * (s k * t k), a2 * t k, a3 * t k, a0, ?_⟩
      have h : p * X 2 - rep (a1 * (s k * t k)) (a2 * t k) (a3 * t k) a0
          = (p - rep a0 a1 a2 a3) * X 2
            + C a1 * (X 0 * X 2 - C (s k * t k))
            + C a2 * (X 1 * X 2 - C (t k) * X 0)
            + C a3 * (X 2 ^ 2 - C (t k) * X 1) := by
        simp only [rep, map_mul]
        ring
      show p * X 2 - rep (a1 * (s k * t k)) (a2 * t k) (a3 * t k) a0 ∈ relIdeal k
      rw [h]
      exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha)
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

theorem toModel_surjective : Function.Surjective (toModel (k := k)) := by
  rintro ⟨c0, c1, c2, c3⟩
  obtain ⟨a0, rfl⟩ := Ideal.Quotient.mk_surjective c0
  obtain ⟨a1, rfl⟩ := Ideal.Quotient.mk_surjective c1
  obtain ⟨a2, rfl⟩ := Ideal.Quotient.mk_surjective c2
  obtain ⟨a3, rfl⟩ := Ideal.Quotient.mk_surjective c3
  exact ⟨Ideal.Quotient.mk _ (rep a0 a1 a2 a3), aeval_rep a0 a1 a2 a3⟩

theorem C_mem_relIdeal {a : A k} (ha : Ideal.Quotient.mk (I k) a = 0) :
    (C a : MvPolynomial (Fin 3) (A k)) ∈ relIdeal k := by
  rw [Ideal.Quotient.eq_zero_iff_mem, I] at ha
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  rw [map_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

theorem toModel_injective : Function.Injective (toModel (k := k)) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective c
  obtain ⟨a0, a1, a2, a3, ha⟩ := exists_rep p
  have hp : Ideal.Quotient.mk (relIdeal k) p = Ideal.Quotient.mk (relIdeal k) (rep a0 a1 a2 a3) :=
    Ideal.Quotient.eq.mpr ha
  rw [hp] at hc ⊢
  rw [toModel_mk, aeval_rep] at hc
  have h0 : Ideal.Quotient.mk (I k) a0 = 0 := congrArg Model.c0 hc
  have h1 : Ideal.Quotient.mk (I k) a1 = 0 := congrArg Model.c1 hc
  have h2 : Ideal.Quotient.mk (I k) a2 = 0 := congrArg Model.c2 hc
  have h3 : Ideal.Quotient.mk (I k) a3 = 0 := congrArg Model.c3 hc
  rw [Ideal.Quotient.eq_zero_iff_mem]
  show C a0 + C a1 * X 0 + C a2 * X 1 + C a3 * X 2 ∈ relIdeal k
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ (C_mem_relIdeal h0)
    (Ideal.mul_mem_right _ _ (C_mem_relIdeal h1))) (Ideal.mul_mem_right _ _ (C_mem_relIdeal h2)))
    (Ideal.mul_mem_right _ _ (C_mem_relIdeal h3))

def calgEquivModel : Calg k ≃ₐ[A k] Model k :=
  AlgEquiv.ofBijective toModel ⟨toModel_injective, toModel_surjective⟩

def calgEquiv : Calg k ≃ₗ[A k] (Fin 4 → Abar k) :=
  (calgEquivModel (k := k)).toLinearEquiv ≪≫ₗ Model.coordEquiv

theorem calgEquiv_rep (a0 a1 a2 a3 : A k) :
    calgEquiv (Ideal.Quotient.mk (relIdeal k) (rep a0 a1 a2 a3))
      = ![Ideal.Quotient.mk (I k) a0, Ideal.Quotient.mk (I k) a1, Ideal.Quotient.mk (I k) a2,
          Ideal.Quotient.mk (I k) a3] := by
  show Model.coordEquiv (toModel (Ideal.Quotient.mk (relIdeal k) (rep a0 a1 a2 a3))) = _
  rw [toModel_mk, aeval_rep]
  rfl

end Structure

end T6

end

section

open CategoryTheory AlgebraicGeometry

namespace T6

universe u
variable {k B : Type u} [CommRing k] [CommRing B]

noncomputable abbrev closedMap (k : Type u) [CommRing k] :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I k)))

theorem closedMap_isClosedImmersion : IsClosedImmersion (closedMap k) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

variable [Algebra (A k) B] [Module.Flat (A k) B] [Nontrivial B]

theorem no_affine_lift
    (g : Spec (CommRingCat.of (B ⧸ (I k).map (algebraMap (A k) B))) ⟶
      Spec (CommRingCat.of (Calg k))) :
    g ≫ Spec.map (CommRingCat.ofHom (algebraMap (A k) (Calg k))) ≠
      Spec.map (CommRingCat.ofHom (algebraMap (A k) (B ⧸ (I k).map (algebraMap (A k) B)))) := by
  intro h
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  rw [← Spec.map_comp, Spec.map_injective.eq_iff] at h
  apply (isEmpty_of_nontrivial (k := k) (B := B)).false
  refine { toRingHom := φ.hom, commutes' := fun a => ?_ }
  exact congrArg (fun ψ : CommRingCat.of (A k) ⟶
    CommRingCat.of (B ⧸ (I k).map (algebraMap (A k) B)) => ψ.hom a) h

end T6

end

section

open CategoryTheory AlgebraicGeometry

namespace T6

universe u
variable (k : Type u) [CommRing k]

noncomputable def calgBase : Abar k →+* Calg k :=
  Ideal.Quotient.lift (I k) (algebraMap (A k) (Calg k)) fun a ha => by
    change Ideal.Quotient.mk (relIdeal k) (MvPolynomial.C a) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (C_mem_relIdeal (Ideal.Quotient.eq_zero_iff_mem.mpr ha))

noncomputable instance calgBaseAlgebra : Algebra (Abar k) (Calg k) :=
  @RingHom.toAlgebra (Abar k) (Calg k) _ _ (calgBase k)

instance calgBaseTower : IsScalarTower (A k) (Abar k) (Calg k) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

noncomputable def rankFour : Calg k ≃ₗ[Abar k] (Fin 4 → Abar k) where
  __ := (calgEquiv (k := k)).toAddEquiv
  map_smul' r c := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    change calgEquiv ((algebraMap (A k) (Abar k) a) • c) =
      (algebraMap (A k) (Abar k) a) • calgEquiv c
    simpa only [IsScalarTower.algebraMap_smul] using (calgEquiv (k := k)).map_smul a c

theorem calg_faithfullyFlat : Module.FaithfullyFlat (Abar k) (Calg k) :=
  Module.FaithfullyFlat.of_linearEquiv _ _ ((rankFour k).trans
    (Finsupp.linearEquivFunOnFinite (Abar k) (Abar k) (Fin 4)).symm)

theorem calg_finitePresentation : Algebra.FinitePresentation (Abar k) (Calg k) := by
  let _ : Module.FinitePresentation (Abar k) (Calg k) :=
    Module.FinitePresentation.of_equiv (rankFour k).symm
  exact Algebra.FinitePresentation.of_finitePresentation (Abar k) (Calg k)

noncomputable abbrev coverMap :=
  Spec.map (CommRingCat.ofHom (R := Abar k) (S := Calg k) (calgBase k))

theorem coverMap_comp_closedMap :
    coverMap k ≫ closedMap k = Spec.map (CommRingCat.ofHom (algebraMap (A k) (Calg k))) := by
  rw [← Spec.map_comp]
  rfl

theorem coverMap_flat_surjective : Flat (coverMap k) ∧ Surjective (coverMap k) := by
  apply (flat_and_surjective_SpecMap_iff _).2
  exact RingHom.faithfullyFlat_algebraMap_iff.mpr (calg_faithfullyFlat k)

theorem coverMap_locallyOfFinitePresentation : LocallyOfFinitePresentation (coverMap k) := by
  apply (LocallyOfFinitePresentation.SpecMap_iff _).2
  exact RingHom.finitePresentation_algebraMap.mpr (calg_finitePresentation k)

theorem coverMap_mem_fppfPrecoverage :
    Presieve.singleton (coverMap k) ∈ Scheme.fppfPrecoverage _ := by
  have := (coverMap_flat_surjective k).1
  have := (coverMap_flat_surjective k).2
  have := coverMap_locallyOfFinitePresentation k
  exact (coverMap k).singleton_mem_fppfPrecoverage

theorem coverMap_generates_coveringSieve :
    Sieve.generate (Presieve.singleton (coverMap k)) ∈ Scheme.fppfTopology _ :=
  Precoverage.generate_mem_toGrothendieck (coverMap_mem_fppfPrecoverage k)

noncomputable abbrev sliceCoverMap :
    Over.mk (coverMap k) ⟶ Over.mk (𝟙 (Spec (CommRingCat.of (Abar k)))) :=
  Over.homMk (coverMap k) (Category.comp_id _)

theorem sliceCoverMap_generates_coveringSieve :
    Sieve.generate (Presieve.singleton (sliceCoverMap k)) ∈
      (Scheme.fppfTopology.over _) _ := by
  rw [GrothendieckTopology.mem_over_iff, ← Presieve.ofArrows_pUnit.{0} (sliceCoverMap k)]
  rw [Sieve.overEquiv_ofArrows]
  simp only [Sieve.ofArrows, Presieve.ofArrows_pUnit]
  exact coverMap_generates_coveringSieve k

end T6

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace T6

universe u
variable (k B : Type u) [CommRing k] [CommRing B] [Algebra (A k) B]

abbrev reducedRing := B ⧸ (I k).map (algebraMap (A k) B)

noncomputable abbrev affineTest : Over (Spec (CommRingCat.of (A k))) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap (A k) B)))

noncomputable abbrev quotientTest : Over (Spec (CommRingCat.of (Abar k))) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap (Abar k) (reducedRing k B))))

noncomputable def reducedTestIso :
    (Over.pullback (closedMap k)).obj (affineTest k B) ≅ quotientTest k B := by
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor B (I k)
  let h := pullbackSymmetry (affineTest k B).hom (closedMap k) ≪≫
    pullbackSpecIso (A k) (Abar k) B
  let q := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op
  refine Over.isoMk (h ≪≫ q) ?_
  have hq : q.hom ≫ (quotientTest k B).hom =
      Spec.map (CommRingCat.ofHom (algebraMap (Abar k) (TensorProduct (A k) (Abar k) B))) := by
    change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map _ = _
    rw [← Spec.map_comp, Spec.map_injective.eq_iff]
    exact CommRingCat.hom_ext (RingHom.ext fun a => e.commutes a)
  simp only [Iso.trans_hom, Category.assoc, hq, h]
  rw [pullbackSpecIso_hom_fst']
  exact pullbackSymmetry_hom_comp_fst (affineTest k B).hom (closedMap k)

theorem isEmpty_pullback_to_cover [Module.Flat (A k) B] [Nontrivial B] :
    IsEmpty ((Over.pullback (closedMap k)).obj (affineTest k B) ⟶ Over.mk (coverMap k)) := by
  refine ⟨fun f => ?_⟩
  let g := (reducedTestIso k B).inv ≫ f
  apply no_affine_lift (k := k) (B := B) g.left
  have hg : g.left ≫ coverMap k = (quotientTest k B).hom := Over.w g
  rw [← coverMap_comp_closedMap, ← Category.assoc, hg]
  change Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp, Spec.map_injective.eq_iff]
  rfl

end T6

end

section

open CategoryTheory AlgebraicGeometry OMA.Bridge155221

namespace T6

universe u
variable (k : Type u) [CommRing k]

noncomputable abbrev affineBase := Over.mk (𝟙 (Spec (CommRingCat.of (A k))))

noncomputable def testArrow (B : Type u) [CommRing B] [Algebra (A k) B] :
    affineTest k B ⟶ affineBase k :=
  Over.homMk (affineTest k B).hom (Category.comp_id _)

theorem disproof_of_affine_refinement
    (refineTest : ∀ R : Sieve (affineBase k), R ∈ fppfOver _ _ →
      ∃ (B : Type u) (_ : CommRing B) (_ : Algebra (A k) B),
        Nontrivial B ∧ Module.Flat (A k) B ∧ R (testArrow k B) ∧
        IsStrictlyLocal (fppfOver _) ((Over.pullback (closedMap k)).obj (affineTest k B))) :
    ¬ (type_of% @OMA.S_mo_155221.main.{u}) := by
  let _ := closedMap_isClosedImmersion (k := k)
  let U := (Over.pullback (closedMap k)).obj (affineBase k)
  let g : U ⟶ Over.mk (𝟙 _) := Over.homMk U.hom (Category.comp_id _)
  apply disproof_of_cover_and_tests (closedMap k) (affineBase k) (sliceCoverMap k)
    (sliceCoverMap_generates_coveringSieve k) g
  intro R hR
  obtain ⟨B, _, _, _, _, hf, hlocal⟩ := refineTest R hR
  exact ⟨affineTest k B, testArrow k B, hf, hlocal, isEmpty_pullback_to_cover k B⟩

end T6

end

section

open MvPolynomial

namespace T6.BaseArtin

variable (k : Type*) [Field k]

noncomputable def residue : A k →ₐ[k] k :=
  Ideal.Quotient.liftₐ (J k)
    { toRingHom := constantCoeff, commutes' := fun a => constantCoeff_C _ a }
    (fun p hp => coeff_eq_zero_of_mem_J hp 0 (by simp) (by simp))

private theorem gens : Algebra.adjoin k ({s k, t k} : Set (A k)) = ⊤ := by
  let q := Ideal.Quotient.mkₐ k (J k)
  have h := congrArg (Subalgebra.map q) (adjoin_range_X (σ := Fin 2) (R := k))
  rw [AlgHom.map_adjoin, Algebra.map_top, (AlgHom.range_eq_top q).mpr Ideal.Quotient.mk_surjective] at h
  have hg : q '' Set.range (X : Fin 2 → MvPolynomial (Fin 2) k) = {s k, t k} := by
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | hx)
      · exact ⟨X 0, ⟨0, rfl⟩, rfl⟩
      · obtain rfl : x = t k := hx
        exact ⟨X 1, ⟨1, rfl⟩, rfl⟩
  rwa [hg] at h

instance baseFinite : Module.Finite k (A k) := by
  apply Module.finite_def.mpr
  change (⊤ : Subalgebra k (A k)).toSubmodule.FG
  rw [← gens k]
  apply fg_adjoin_of_finite (Set.toFinite _)
  rintro x (rfl | hx)
  · exact ⟨Polynomial.X ^ 3, Polynomial.monic_X_pow _, by simpa using s_pow_three k⟩
  · obtain rfl : x = t k := hx
    exact ⟨Polynomial.X ^ 3, Polynomial.monic_X_pow _, by simpa using t_pow_three k⟩

instance baseArtinian : IsArtinianRing (A k) := IsArtinianRing.of_finite k _

instance baseLocal : IsLocalRing (A k) := by
  let φ := (residue k).toRingHom
  have hs : Function.Surjective φ := fun a => ⟨algebraMap k (A k) a, (residue k).commutes a⟩
  have hm := RingHom.ker_isMaximal_of_surjective φ hs
  apply IsLocalRing.of_unique_max_ideal
  refine ⟨RingHom.ker φ, hm, fun P hP => (hm.eq_of_le hP.ne_top ?_).symm⟩
  intro x hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hp : coeff 0 p = 0 := hx
  apply (Ideal.span_le.mpr ?_) (mk_mem_span_of_coeff_zero hp)
  rintro z (rfl | hz)
  · exact hP.isPrime.mem_of_pow_mem 3 (by rw [s_pow_three]; exact P.zero_mem)
  · obtain rfl : z = t k := hz
    exact hP.isPrime.mem_of_pow_mem 3 (by rw [t_pow_three]; exact P.zero_mem)

section Reduction

variable {k} {B : Type*} [CommRing B] [Algebra (A k) B] [Algebra k B]

noncomputable def quotientResidue (ρ : B →ₐ[k] k) :
    (B ⧸ (I k).map (algebraMap (A k) B)) →ₐ[k] k := by
  apply Ideal.Quotient.liftₐ _ ρ
  change (I k).map (algebraMap (A k) B) ≤ RingHom.ker ρ.toRingHom
  rw [I, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
  have h : (ρ (algebraMap (A k) B (s k))) ^ 3 = 0 := by
    rw [← map_pow, ← map_pow, s_pow_three, map_zero, map_zero]
  simp [RingHom.mem_ker, sig, eq_zero_of_pow_eq_zero h]

theorem quotientLocal [IsLocalRing B] (ρ : B →ₐ[k] k) :
    IsLocalRing (B ⧸ (I k).map (algebraMap (A k) B)) := by
  let _ := (quotientResidue ρ).toRingHom.domain_nontrivial
  exact IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective

omit [Algebra k B] in
theorem quotientArtinian [Module.Finite (A k) B] :
    IsArtinianRing (B ⧸ (I k).map (algebraMap (A k) B)) := by
  let _ : IsArtinianRing B := IsArtinianRing.of_finite (A k) B
  exact IsArtinianRing.of_finite B _

theorem quotientFinite [IsScalarTower k (A k) B] [Module.Finite (A k) B] :
    Module.Finite k (B ⧸ (I k).map (algebraMap (A k) B)) := by
  let _ : Module.Finite k B := Module.Finite.trans (A k) B
  exact Module.Finite.trans B _

end Reduction
end T6.BaseArtin

end

section

open CategoryTheory AlgebraicGeometry OMA.Bridge155221

namespace T6
open ArtinSite

universe u
variable (k : Type u) [Field k]

def FiniteFlatSpecialization : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra k R] [Module.Finite k R]
    [IsArtinianRing R] [IsLocalRing R], (R →ₐ[k] k) →
    ∀ (B : Type u) [CommRing B] [Algebra R B] [Nontrivial B] [Module.Flat R B]
      [Algebra.FinitePresentation R B], ∃ D : SplitRefinement k R, Nonempty (B →ₐ[R] D.E)

theorem disproof_of_finiteFlatSpecialization (hs : FiniteFlatSpecialization k) :
    ¬ (type_of% @OMA.S_mo_155221.main.{u}) := by
  apply disproof_of_affine_refinement k
  intro S hS
  let a := 𝟙 (Spec (CommRingCat.of (A k)))
  obtain ⟨D, hD⟩ := split_refinements_of_algebra a
    (hs (A k) (BaseArtin.residue k)) S hS
  have htest : S (testArrow k D.E) := by
    rw [← (Sieve.overEquiv (affineBase k)).symm_apply_apply S]
    exact (Sieve.overEquiv_iff S _).mpr hD
  refine ⟨D.E, inferInstance, inferInstance, inferInstance, inferInstance, htest, ?_⟩
  let : IsLocalRing (reducedRing k D.E) := BaseArtin.quotientLocal D.residue
  let : IsArtinianRing (reducedRing k D.E) := BaseArtin.quotientArtinian
  let : Module.Finite k (reducedRing k D.E) := BaseArtin.quotientFinite
  apply ArtinSite.isStrictlyLocal_of_iso (reducedTestIso k D.E).symm
  apply isStrictlyLocal_of_refinements (k := k) (quotientTest k D.E).hom
  exact split_refinements_of_algebra _ (hs _ (BaseArtin.quotientResidue D.residue))

end T6

end

section

open TensorProduct

namespace T6

variable {R : Type*} [CommRing R] (I : Ideal R)
variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem subsingleton_of_nilpotent_fiber (hI : IsNilpotent I)
    [Subsingleton ((R ⧸ I) ⊗[R] M)] : Subsingleton M := by
  have h : I • (⊤ : Submodule R M) = ⊤ := Submodule.Quotient.subsingleton_iff.mp
    (TensorProduct.quotTensorEquivQuotSMul M I).surjective.subsingleton
  obtain ⟨n, hn⟩ := hI
  have hall (j : ℕ) : I ^ j • (⊤ : Submodule R M) = ⊤ := by
    induction j with
    | zero => simp [Ideal.one_eq_top]
    | succ j ih => rw [pow_succ', Submodule.mul_smul, ih, h]
  have heq : (⊥ : Submodule R M) = ⊤ := by simpa [hn] using hall n
  refine ⟨fun x y => sub_eq_zero.mp ?_⟩
  exact (Submodule.mem_bot R).mp (heq.symm ▸ (Submodule.mem_top : x - y ∈ (⊤ : Submodule R M)))

theorem surjective_of_surjective_nilpotent_fiber (hI : IsNilpotent I) (f : M →ₗ[R] N)
    (hf : Function.Surjective (f.lTensor (R ⧸ I))) : Function.Surjective f := by
  let q := (LinearMap.range f).mkQ
  have hzero : (q.lTensor (R ⧸ I)).comp (f.lTensor (R ⧸ I)) = 0 := by
    rw [← LinearMap.lTensor_comp]
    have hqf : q.comp f = 0 := by
      ext x
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
    simp [hqf]
  have hq := LinearMap.lTensor_surjective (R ⧸ I) (LinearMap.range f).mkQ_surjective
  have : Subsingleton ((R ⧸ I) ⊗[R] (N ⧸ LinearMap.range f)) := by
    refine ⟨fun x y => sub_eq_zero.mp ?_⟩
    obtain ⟨z, hz⟩ := hq (x - y)
    obtain ⟨w, rfl⟩ := hf z
    exact hz ▸ LinearMap.congr_fun hzero w
  exact LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp
    (subsingleton_of_nilpotent_fiber I hI))

theorem bijective_of_bijective_nilpotent_fiber [Module.Flat R N] (hI : IsNilpotent I)
    (f : M →ₗ[R] N) (hf : Function.Bijective (f.lTensor (R ⧸ I))) : Function.Bijective f := by
  have hs := surjective_of_surjective_nilpotent_fiber I hI f hf.surjective
  have hk : LinearMap.ker (f.lTensor (R ⧸ I)) = ⊥ := LinearMap.ker_eq_bot.mpr hf.injective
  let _ := Submodule.subsingleton_iff_eq_bot.mpr hk
  let _ := (f.kerLTensorEquivOfSurjective hs (R ⧸ I)).surjective.subsingleton
  exact ⟨LinearMap.ker_eq_bot.mp (Submodule.subsingleton_iff_eq_bot.mp
    (subsingleton_of_nilpotent_fiber I hI)), hs⟩

end T6

end

section

open TensorProduct

namespace T6

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (I : Ideal R)
variable (M : Type*) [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

theorem one_tmul_quotient_surjective {A : Type*} [CommRing A] (J : Ideal A)
    (N : Type*) [AddCommGroup N] [Module A N] :
    Function.Surjective (fun y : N => (1 : A ⧸ J) ⊗ₜ[A] y) := by
  intro t
  let e := TensorProduct.quotTensorEquivQuotSMul N J
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (e t)
  exact ⟨y, e.injective (by simpa [e] using hy)⟩

private noncomputable def compareFibers :
    ((R ⧸ I) ⊗[R] M) ≃ ((S ⧸ I.map (algebraMap R S)) ⊗[S] M) :=
  let J := I.map (algebraMap R S)
  let P := J • (⊤ : Submodule S M)
  let e : I • (⊤ : Submodule R M) = P.restrictScalars R :=
    (Submodule.restrictScalars_map_smul_eq I (⊤ : Submodule S M)).symm
  (quotTensorEquivQuotSMul M I).toEquiv.trans <|
    (Submodule.quotEquivOfEq _ _ e).toEquiv.trans <|
    (Submodule.Quotient.restrictScalarsEquiv R P).toEquiv.trans
    (quotTensorEquivQuotSMul M J).symm.toEquiv

private theorem compareFibers_one (x : M) :
    compareFibers (S := S) I M (1 ⊗ₜ[R] x) = 1 ⊗ₜ[S] x := by
  simp [compareFibers]
  exact quotTensorEquivQuotSMul_symm_mk _ x

variable {M}

theorem bijective_of_relative_fiber {N : Type*} [AddCommGroup N] [Module R N]
    [Module S N] [IsScalarTower R S N] [Module.Flat R N] (hI : IsNilpotent I)
    (f : M →ₗ[S] N) (hf : Function.Bijective (f.lTensor (S ⧸ I.map (algebraMap R S)))) :
    Function.Bijective f := by
  apply bijective_of_bijective_nilpotent_fiber I hI (f.restrictScalars R)
  let a := compareFibers (S := S) I M
  let b := compareFibers (S := S) I N
  have h : (f.restrictScalars R).lTensor (R ⧸ I) =
      b.symm ∘ (f.lTensor (S ⧸ I.map (algebraMap R S))) ∘ a := by
    funext x
    obtain ⟨y, rfl⟩ := one_tmul_quotient_surjective I M x
    apply b.injective
    simp [a, b, compareFibers_one]
  rw [h]
  exact b.symm.bijective.comp (hf.comp a.bijective)

noncomputable def liftRelativeBasis [Module.Flat R M] (hI : IsNilpotent I) {ι : Type*}
    (b : Module.Basis ι (S ⧸ I.map (algebraMap R S)) ((S ⧸ I.map (algebraMap R S)) ⊗[S] M)) :
    Module.Basis ι S M := by
  classical
  let H := S ⧸ I.map (algebraMap R S)
  let v (i : ι) := (one_tmul_quotient_surjective (I.map (algebraMap R S)) M (b i)).choose
  have hv (i : ι) : (1 : H) ⊗ₜ[S] v i = b i :=
    (one_tmul_quotient_surjective (I.map (algebraMap R S)) M (b i)).choose_spec
  let f := Finsupp.linearCombination S v
  let a := (Finsupp.basisSingleOne : Module.Basis ι S (ι →₀ S)).baseChange H
  let e := a.equiv b (Equiv.refl ι)
  have h : f.baseChange H = e.toLinearMap := by
    apply a.ext
    intro i
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply]
    simpa [f, a] using hv i
  have hb : Function.Bijective (f.lTensor H) := by
    change Function.Bijective (f.baseChange H)
    rw [h]
    exact e.bijective
  exact Finsupp.basisSingleOne.map (LinearEquiv.ofBijective f (bijective_of_relative_fiber I hI f hb))

end T6

end

section

open TensorProduct

namespace T6

universe u
variable {R S H D : Type u} [CommRing R] [CommRing S] [CommRing H] [CommRing D]
  [Algebra R S] [Algebra S D] [Algebra R D] [IsScalarTower R S D]
  [Algebra H S] [Algebra H D] [IsScalarTower H S D]

noncomputable def liftSpecializedBasis (I : Ideal R) (hI : IsNilpotent I) [Module.Flat R D]
    {ι : Type*} (e : (S ⧸ I.map (algebraMap R S)) ≃ₐ[H] H)
    (b : Module.Basis ι H (D ⧸ I.map (algebraMap R D))) : Module.Basis ι S D := by
  let J := I.map (algebraMap R S)
  let L := J.map (algebraMap S D)
  have hL : I.map (algebraMap R D) = L := by
    rw [IsScalarTower.algebraMap_eq R S D, ← Ideal.map_map]
  let q := Ideal.quotientEquivAlgOfEq H hL
  let b₀ := b.map q.toLinearEquiv
  let _ : IsScalarTower H (S ⧸ J) (D ⧸ L) := IsScalarTower.of_algebraMap_eq fun c => by
    change Ideal.Quotient.mk L (algebraMap H D c) =
      Ideal.Quotient.mk L (algebraMap S D (algebraMap H S c))
    rw [IsScalarTower.algebraMap_apply H S D]
  let b₁ : Module.Basis ι (S ⧸ J) (D ⧸ L) := b₀.mapCoeffs e.symm.toRingEquiv (by
    intro c x
    change e.symm (algebraMap H H c) • x = c • x
    rw [e.symm.commutes]
    exact IsScalarTower.algebraMap_smul (S ⧸ J) c x)
  exact liftRelativeBasis I hI (b₁.map (Algebra.TensorProduct.quotIdealMapEquivQuotTensor D J).toLinearEquiv)

theorem finite_flat_specialization [Nontrivial R] (s : S →ₐ[R] R)
    {ι : Type*} [Finite ι] [Nonempty ι] (b : Module.Basis ι S D) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra R E),
      Module.Finite R E ∧ Module.Flat R E ∧ Nontrivial E ∧ Nonempty (D →ₐ[R] E) := by
  let _ : Algebra S R := s.toRingHom.toAlgebra
  let _ : IsScalarTower R S R := IsScalarTower.of_algebraMap_eq fun r => (s.commutes r).symm
  let E := R ⊗[S] D
  let b' := b.baseChange R
  let _ : Module.Free R E := Module.Free.of_basis b'
  let _ : Module.Finite R E := Module.Finite.of_basis b'
  have nonzero : Nontrivial E := b'.repr.symm.injective.nontrivial
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, nonzero, ⟨?_⟩⟩
  exact (Algebra.TensorProduct.includeRight : D →ₐ[S] E).restrictScalars R

end T6

end

section

open TensorProduct Algebra.TensorProduct

namespace T6

universe u
variable {k P H R B : Type u} [Field k] [CommRing P] [CommRing H]
    [CommRing R] [CommRing B] [Algebra k P] [Algebra P H] [Algebra k H] [IsScalarTower k P H]
    [Algebra k R] [Algebra R B] [Algebra k B] [IsScalarTower k R B]
    [Algebra P B] [IsScalarTower k P B]

local instance {R₀ A₀ B₀ : Type*} [CommSemiring R₀] [Semiring A₀] [CommSemiring B₀]
    [Algebra R₀ A₀] [Algebra R₀ B₀] : Algebra B₀ (A₀ ⊗[R₀] B₀) :=
  Algebra.TensorProduct.rightAlgebra

theorem finite_flat_slice_of_basis (ρ : R →ₐ[k] k) (hI : IsNilpotent (RingHom.ker ρ.toRingHom))
    [Module.Flat R B] [Module.Flat P H] (v : H →ₐ[k] k) {ι : Type*} [Finite ι] [Nonempty ι]
    (b : Module.Basis ι H (H ⊗[P] (B ⧸ (RingHom.ker ρ.toRingHom).map (algebraMap R B)))) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra R E),
      Module.Finite R E ∧ Module.Flat R E ∧ Nontrivial E ∧ Nonempty (B →ₐ[R] E) := by
  let I := RingHom.ker ρ.toRingHom
  let S := H ⊗[k] R
  let D := H ⊗[P] B
  let incl : B →ₐ[k] D := (includeRight : B →ₐ[P] D).restrictScalars k
  let c := incl.comp (IsScalarTower.toAlgHom k R B)
  let _ : Algebra R D := c.toRingHom.toAlgebra
  let _ : IsScalarTower R B D := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ : S →ₐ[k] D := Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k H D) c
    (fun _ _ => Commute.all _ _)
  let _ : Algebra S D := φ.toRingHom.toAlgebra
  let _ : IsScalarTower R S D := IsScalarTower.of_algebraMap_eq fun x => by
    change c x = φ (1 ⊗ₜ[k] x)
    change c x = (IsScalarTower.toAlgHom k H D) 1 * c x
    rw [map_one, one_mul]
  let _ : IsScalarTower H S D := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap H D x = φ (x ⊗ₜ[k] 1)
    change algebraMap H D x = algebraMap H D x * c 1
    rw [map_one, mul_one]
  let _ : Module.Flat B D := by
    exact Module.Flat.of_linearEquiv (Algebra.TensorProduct.commRight P B H).symm.toLinearEquiv
  let _ : Module.Flat R D := Module.Flat.trans R B D
  have hr : Function.Surjective ρ := fun x => ⟨algebraMap k R x, ρ.commutes x⟩
  let eR : (R ⧸ I) ≃ₐ[k] k := Ideal.quotientKerAlgEquivOfSurjective hr
  let e : (S ⧸ I.map (algebraMap R S)) ≃ₐ[H] H :=
    (Algebra.TensorProduct.tensorQuotientEquiv (R := k) H R H I).symm.trans <|
    (Algebra.TensorProduct.congr (AlgEquiv.refl : H ≃ₐ[H] H) eR).trans (Algebra.TensorProduct.rid k H H)
  let d := Algebra.TensorProduct.tensorQuotientEquiv (R := P) H B H (I.map (algebraMap R B))
  have hD : (I.map (algebraMap R B)).map (includeRight (R := P) (A := H)).toRingHom =
      I.map (algebraMap R D) := by rw [Ideal.map_map]; rfl
  let bd := b.map (d.trans (Ideal.quotientEquivAlgOfEq H hD)).toLinearEquiv
  let bs := liftSpecializedBasis I hI e bd
  let q : S →ₐ[k] R := Algebra.TensorProduct.lift ((Algebra.ofId k R).comp v) (.id k R)
    (fun _ _ => Commute.all _ _)
  let t : S →ₐ[R] R :=
    { q.toRingHom with
      commutes' := fun x => by
        change q (1 ⊗ₜ[k] x) = x
        change ((Algebra.ofId k R).comp v) 1 * x = x
        rw [map_one, one_mul] }
  let _ : Nontrivial R := ρ.toRingHom.domain_nontrivial
  obtain ⟨E, _, _, hfin, hflat, hne, ⟨j⟩⟩ := finite_flat_specialization t bs
  exact ⟨E, inferInstance, inferInstance, hfin, hflat, hne, ⟨j.comp (IsScalarTower.toAlgHom R B D)⟩⟩

end T6

end

section

namespace T6.SpecialFiber

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]
variable (ρ : R →ₐ[k] k)

theorem ker_nilpotent [IsLocalRing R] [IsArtinianRing R] :
    IsNilpotent (RingHom.ker ρ.toRingHom) := by
  have hs : Function.Surjective ρ := fun a => ⟨algebraMap k R a, ρ.commutes a⟩
  rw [IsLocalRing.ker_eq_maximalIdeal _ hs, ← IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  exact IsArtinianRing.isNilpotent_jacobson_bot

variable {B : Type*} [CommRing B] [Algebra R B]

theorem fiber_nontrivial [IsLocalRing R] [IsArtinianRing R] [Nontrivial B] :
    Nontrivial (B ⧸ (RingHom.ker ρ.toRingHom).map (algebraMap R B)) := by
  obtain ⟨n, hn⟩ := ker_nilpotent ρ
  apply Ideal.Quotient.nontrivial_iff.mpr
  intro htop
  have h := Ideal.map_pow (algebraMap R B) (RingHom.ker ρ.toRingHom) n
  rw [hn, Ideal.zero_eq_bot, Ideal.map_bot, htop, ← Ideal.one_eq_top, one_pow, Ideal.one_eq_top] at h
  exact bot_ne_top h

variable [Algebra k B] [IsScalarTower k R B]

theorem fiber_finiteType [Algebra.FiniteType R B] :
    Algebra.FiniteType k (B ⧸ (RingHom.ker ρ.toRingHom).map (algebraMap R B)) := by
  let J := (RingHom.ker ρ.toRingHom).map (algebraMap R B)
  have he : (algebraMap k (B ⧸ J)).comp ρ.toRingHom =
      (Ideal.Quotient.mk J).comp (algebraMap R B) := by
    ext r
    change (algebraMap k (B ⧸ J)) (ρ r) = (Ideal.Quotient.mk J) (algebraMap R B r)
    rw [IsScalarTower.algebraMap_apply k B (B ⧸ J), IsScalarTower.algebraMap_apply k R B]
    change Ideal.Quotient.mk J (algebraMap R B _) = Ideal.Quotient.mk J (algebraMap R B r)
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    exact Ideal.mem_map_of_mem _ (by simp [RingHom.mem_ker] : algebraMap k R (ρ r) - r ∈ RingHom.ker ρ.toRingHom)
  apply RingHom.finiteType_algebraMap.mp
  apply RingHom.FiniteType.of_comp_finiteType (f := ρ.toRingHom)
  change ((algebraMap k (B ⧸ J)).comp ρ.toRingHom).FiniteType
  rw [he]
  exact (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType R B)).comp_surjective
    (Ideal.Quotient.mk_surjective (I := J))

end T6.SpecialFiber

end

section

open TensorProduct

namespace T6

universe u

private theorem lift_normalization {k B : Type u} [Field k] [CommRing B] [Algebra k B]
    (J : Ideal B) {n : ℕ} (g : MvPolynomial (Fin n) k →ₐ[k] B ⧸ J) :
    ∃ f : MvPolynomial (Fin n) k →ₐ[k] B, (Ideal.Quotient.mkₐ k J).comp f = g := by
  classical
  choose x hx using fun i : Fin n => Ideal.Quotient.mk_surjective (g (MvPolynomial.X i))
  refine ⟨MvPolynomial.aeval x, MvPolynomial.algHom_ext fun i => ?_⟩
  simpa using hx i

theorem finiteFlatSpecialization_of_isAlgClosed (k : Type u) [Field k] [IsAlgClosed k] :
    FiniteFlatSpecialization k := by
  classical
  intro R _ _ _ _ _ ρ B _ _ _ _ _
  let : Algebra k B := Algebra.compHom B (algebraMap k R)
  let : IsScalarTower k R B := IsScalarTower.of_algebraMap_eq' rfl
  let J := (RingHom.ker ρ.toRingHom).map (algebraMap R B)
  let Q := B ⧸ J
  let : Nontrivial Q := SpecialFiber.fiber_nontrivial (B := B) ρ
  let : Algebra.FiniteType k Q := SpecialFiber.fiber_finiteType (B := B) ρ
  obtain ⟨n, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg k Q
  let P := MvPolynomial (Fin n) k
  obtain ⟨f, hf⟩ := lift_normalization J g
  let : Algebra P B := f.toRingHom.toAlgebra
  let : IsScalarTower k P B := IsScalarTower.of_algebraMap_eq fun t => (f.commutes t).symm
  have hgQ : algebraMap P Q = g.toRingHom := congrArg AlgHom.toRingHom hf
  let : Module.Finite P Q := show (algebraMap P Q).Finite by
    rw [hgQ]
    exact hfin
  obtain ⟨h, v, hv, hfree⟩ := exists_free_rational_slice (k := k) (n := n) Q
  let H := Localization.Away h
  let ψ : H →ₐ[k] k := IsLocalization.Away.liftAlgHom h
    (f := MvPolynomial.aeval v) (isUnit_iff_ne_zero.mpr hv)
  let : Nontrivial H := ψ.toRingHom.domain_nontrivial
  have hinj : Function.Injective (algebraMap P Q) := by
    rw [hgQ]
    exact hg
  let : Nontrivial (H ⊗[P] Q) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left P H Q hinj
  let b := Module.Free.chooseBasis H (H ⊗[P] Q)
  let : Nonempty (Module.Free.ChooseBasisIndex H (H ⊗[P] Q)) := b.index_nonempty
  obtain ⟨D, _, _, hDfin, hDflat, hDne, ⟨q⟩⟩ := finite_flat_slice_of_basis ρ
    (SpecialFiber.ker_nilpotent ρ) ψ b
  obtain ⟨E, ⟨p⟩⟩ := ArtinSite.exists_splitRefinement_of_finiteFlat ρ D
  exact ⟨E, ⟨p.comp q⟩⟩

end T6

end

section

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155221.main) := by
  let k := AlgebraicClosure (ULift.{_} ℚ)
  exact T6.disproof_of_finiteFlatSpecialization k (T6.finiteFlatSpecialization_of_isAlgClosed k)

end
