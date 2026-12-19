import OMAStatements.S_mo_487454

/-
The proof uses the specialization argument in Gro-Tsen's MathOverflow comment.
We spread a common affine open and its isomorphism over a finitely generated coefficient ring,
then specialize at an algebraic point of the common open to keep the fiber nonempty.
-/

open AlgebraicGeometry CategoryTheory Limits Topology
open scoped AffineSpace

namespace OMA.MO487454

noncomputable section

private abbrev coefficientRings (k L : Type) [Field k] [Field L] [Algebra k L] :
    Finset L ⥤ CommRingCat where
  obj s := .of (Algebra.adjoin k (s : Set L))
  map h := CommRingCat.ofHom
    (Subalgebra.inclusion (Algebra.adjoin_mono (leOfHom h))).toRingHom

private abbrev coefficientCocone (k L : Type) [Field k] [Field L] [Algebra k L] :
    Cocone (coefficientRings k L) where
  pt := .of L
  ι.app s := CommRingCat.ofHom (Algebra.adjoin k (s : Set L)).val.toRingHom
  ι.naturality _ _ _ := by ext x; rfl

/-- An extension field is the filtered union of its finitely generated coefficient rings. -/
private def coefficientColimit (k L : Type) [Field k] [Field L] [Algebra k L] :
    IsColimit (coefficientCocone k L) := by
  classical
  haveI : IsFiltered (Finset L) := inferInstance
  haveI := reflectsColimit_of_reflectsIsomorphisms (coefficientRings k L) (forget CommRingCat)
  apply isColimitOfReflects (forget CommRingCat)
  apply Types.FilteredColimit.isColimitOf'
  · intro x
    exact ⟨{x}, ⟨x, Algebra.subset_adjoin (by simp)⟩, rfl⟩
  · intro i x y hxy
    exact ⟨i, 𝟙 i, congrArg id (Subtype.ext hxy)⟩

private abbrev bases (k L : Type) [Field k] [Field L] [Algebra k L] :
    (Finset L)ᵒᵖ ⥤ Over (Spec (.of k)) where
  obj i := Over.mk (Spec.map (CommRingCat.ofHom
    (algebraMap k (Algebra.adjoin k (i.unop : Set L)))))
  map {i j} h := Over.homMk (Spec.map ((coefficientRings k L).map h.unop)) (by
    change Spec.map ((coefficientRings k L).map h.unop) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (Algebra.adjoin k (j.unop : Set L)))) = _
    rw [← Spec.map_comp]
    rfl)
  map_comp h h' := by
    ext1
    change Spec.map ((coefficientRings k L).map (h ≫ h').unop) =
      Spec.map ((coefficientRings k L).map h.unop) ≫
        Spec.map ((coefficientRings k L).map h'.unop)
    rw [← Spec.map_comp]
    rfl

private abbrev baseCone (k L : Type) [Field k] [Field L] [Algebra k L] :
    Cone (bases k L) where
  pt := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k L)))
  π.app i := Over.homMk (Spec.map ((coefficientCocone k L).ι.app i.unop)) (by
    change Spec.map ((coefficientCocone k L).ι.app i.unop) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (Algebra.adjoin k (i.unop : Set L)))) = _
    rw [← Spec.map_comp]
    rfl)
  π.naturality i j h := by
    ext1
    change 𝟙 _ ≫ _ = _
    rw [Category.id_comp]
    exact (Scheme.Spec.mapCone (coefficientCocone k L).op).w h |>.symm

private def baseLimit (k L : Type) [Field k] [Field L] [Algebra k L] :
    IsLimit (baseCone k L) := by
  classical
  haveI : IsFiltered (Finset L) := inferInstance
  haveI : IsConnected (Finset L)ᵒᵖ := IsCofiltered.isConnected _
  let h : IsLimit ((Over.forget _).mapCone (baseCone k L)) :=
    isLimitOfPreserves Scheme.Spec (coefficientColimit k L).op
  haveI : HasLimit (bases k L ⋙ Over.forget _) := ⟨⟨_, h⟩⟩
  haveI : HasLimit (bases k L) := hasLimit_of_created _ (Over.forget _)
  haveI := reflectsLimit_of_reflectsIsomorphisms (bases k L) (Over.forget _)
  exact isLimitOfReflects (Over.forget _) h

section Families

variable {I : Type} [SmallCategory I] {S X Y : Scheme.{0}} (D : I ⥤ Over S)
variable (f : X ⟶ S) (c : Cone D)

private abbrev family := D ⋙ Over.pullback f ⋙ Over.forget X
private abbrev familyCone : Cone (family D f) :=
  (Over.forget X).mapCone ((Over.pullback f).mapCone c)

private def familyLimit [IsCofiltered I] (hc : IsLimit c) :
    IsLimit (familyCone D f c) :=
  haveI : IsConnected I := IsCofiltered.isConnected I
  isLimitOfPreserves (Over.forget X) (isLimitOfPreserves (Over.pullback f) hc)

private abbrev toBase (i : I) :
    (family D f).obj i ⟶ (D.obj i).left :=
  pullback.fst (D.obj i).hom f

private abbrev toFixed (i : I) :
    (family D f).obj i ⟶ X :=
  pullback.snd (D.obj i).hom f

private abbrev limitToBase :
    (familyCone D f c).pt ⟶ c.pt.left := pullback.fst c.pt.hom f

private abbrev limitToFixed :
    (familyCone D f c).pt ⟶ X := pullback.snd c.pt.hom f

@[simp] private lemma family_map_toBase {i j : I} (m : i ⟶ j) :
    (family D f).map m ≫ toBase D f j = toBase D f i ≫ (D.map m).left := by
  exact pullback.lift_fst _ _ _

@[simp] private lemma family_map_toFixed {i j : I} (m : i ⟶ j) :
    (family D f).map m ≫ toFixed D f j = toFixed D f i := by
  exact pullback.lift_snd _ _ _

@[simp] private lemma family_π_toBase (i : I) :
    (familyCone D f c).π.app i ≫ toBase D f i =
      limitToBase D f c ≫ (c.π.app i).left := by
  exact pullback.lift_fst _ _ _

@[simp] private lemma family_π_toFixed (i : I) :
    (familyCone D f c).π.app i ≫ toFixed D f i = limitToFixed D f c := by
  exact pullback.lift_snd _ _ _

private lemma family_condition (i : I) :
    toBase D f i ≫ (D.obj i).hom = toFixed D f i ≫ f :=
  pullback.condition

private lemma family_limit_condition :
    limitToBase D f c ≫ c.pt.hom = limitToFixed D f c ≫ f :=
  pullback.condition

private lemma family_map_isPullback {i j : I} (m : i ⟶ j) :
    IsPullback ((family D f).map m) (toBase D f i) (toBase D f j) (D.map m).left := by
  refine (IsPullback.paste_horiz_iff (IsPullback.of_hasPullback (D.obj j).hom f).flip
    (family_map_toBase D f m)).mp ?_
  change IsPullback ((family D f).map m ≫ toFixed D f j) (toBase D f i) f
    ((D.map m).left ≫ (D.obj j).hom)
  rw [family_map_toFixed D f m, Over.w]
  exact (IsPullback.of_hasPullback (D.obj i).hom f).flip

private lemma family_map_affine [∀ {i j : I} (m : i ⟶ j), IsAffineHom (D.map m).left]
    {i j : I} (m : i ⟶ j) : IsAffineHom ((family D f).map m) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (family_map_isPullback D f m).flip
    inferInstance

private abbrev familyStructure :
    family D f ⟶ (Functor.const I).obj S where
  app i := toFixed D f i ≫ f
  naturality i j m := by
    change (family D f).map m ≫ toFixed D f j ≫ f = toFixed D f i ≫ f ≫ 𝟙 _
    rw [← Category.assoc, family_map_toFixed D f m, Category.comp_id]

private lemma family_hom_ext {W : Scheme.{0}} {i : I}
    {a b : W ⟶ (family D f).obj i}
    (h₁ : a ≫ toBase D f i = b ≫ toBase D f i)
    (h₂ : a ≫ toFixed D f i = b ≫ toFixed D f i) : a = b :=
  pullback.hom_ext h₁ h₂

variable (g : Y ⟶ S)

private abbrev atStage {i : I} (a : (family D f).obj i ⟶ Y)
    (ha : a ≫ g = toFixed D f i ≫ f) :
    (family D f).obj i ⟶ (family D g).obj i :=
  pullback.lift (toBase D f i) a ((pullback.condition (f := (D.obj i).hom) (g := f)).trans ha.symm)

@[simp] private lemma atStage_toBase {i : I} (a : (family D f).obj i ⟶ Y)
    (ha : a ≫ g = toFixed D f i ≫ f) :
    atStage D f g a ha ≫ toBase D g i = toBase D f i := pullback.lift_fst _ _ _

@[simp] private lemma atStage_toFixed {i : I} (a : (family D f).obj i ⟶ Y)
    (ha : a ≫ g = toFixed D f i ≫ f) :
    atStage D f g a ha ≫ toFixed D g i = a := pullback.lift_snd _ _ _

end Families

section Descent

variable {I : Type} [SmallCategory I] [IsCofiltered I] {S X Y : Scheme.{0}} (D : I ⥤ Over S)
variable [∀ {i j : I} (m : i ⟶ j), IsAffineHom (D.map m).left]
variable (f : X ⟶ S) (g : Y ⟶ S) (c : Cone D) (hc : IsLimit c)

include hc in
private lemma liftHom [LocallyOfFinitePresentation g]
    [∀ i, CompactSpace ((family D f).obj i)]
    [∀ i, QuasiSeparatedSpace ((family D f).obj i)]
    (a : (familyCone D f c).pt ⟶ (familyCone D g c).pt)
    (ha : a ≫ limitToBase D g c = limitToBase D f c) :
    ∃ (i : I) (a' : (family D f).obj i ⟶ Y),
      (familyCone D f c).π.app i ≫ a' = a ≫ limitToFixed D g c ∧
      a' ≫ g = toFixed D f i ≫ f := by
  have {i j : I} (m : i ⟶ j) : IsAffineHom ((family D f).map m) :=
    family_map_affine D f m
  apply Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (family D f) (familyStructure D f) g (familyCone D f c) (familyLimit D f c hc)
  apply NatTrans.ext
  funext i
  change (familyCone D f c).π.app i ≫ toFixed D f i ≫ f =
    (a ≫ limitToFixed D g c) ≫ g
  rw [← Category.assoc, family_π_toFixed, Category.assoc, ← family_limit_condition D g c,
    ← Category.assoc, ha, family_limit_condition D f c]

include hc in
private lemma eventuallyEq [LocallyOfFiniteType g]
    [∀ i, CompactSpace ((family D f).obj i)]
    {i : I} (a b : (family D f).obj i ⟶ (family D g).obj i)
    (ha : a ≫ toBase D g i = toBase D f i) (hb : b ≫ toBase D g i = toBase D f i)
    (e : (familyCone D f c).π.app i ≫ a = (familyCone D f c).π.app i ≫ b) :
    ∃ (j : I) (m : j ⟶ i), (family D f).map m ≫ a = (family D f).map m ≫ b := by
  have {i j : I} (m : i ⟶ j) : IsAffineHom ((family D f).map m) :=
    family_map_affine D f m
  have hover (a : (family D f).obj i ⟶ (family D g).obj i)
      (ha : a ≫ toBase D g i = toBase D f i) :
      (familyStructure D f).app i = (a ≫ toFixed D g i) ≫ g := by
    change toFixed D f i ≫ f = (a ≫ toFixed D g i) ≫ g
    rw [Category.assoc, ← family_condition D g, ← Category.assoc, ha, family_condition D f]
  obtain ⟨j, m, hm⟩ := Scheme.exists_hom_comp_eq_comp_of_locallyOfFiniteType
    (family D f) (familyStructure D f) g (familyCone D f c) (familyLimit D f c hc)
    (a ≫ toFixed D g i) (b ≫ toFixed D g i) (hover a ha) (hover b hb)
    (by simpa only [Category.assoc] using congrArg (· ≫ toFixed D g i) e)
  refine ⟨j, m, family_hom_ext D g ?_ ?_⟩
  · simp only [Category.assoc, ha, hb]
  · simpa only [Category.assoc] using hm

-- Descend both maps and then their two inverse equations.
set_option maxHeartbeats 800000 in
include hc in
private lemma descendIso [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation g]
    [∀ i, CompactSpace ((family D f).obj i)] [∀ i, QuasiSeparatedSpace ((family D f).obj i)]
    [∀ i, CompactSpace ((family D g).obj i)] [∀ i, QuasiSeparatedSpace ((family D g).obj i)]
    (e : (familyCone D f c).pt ≅ (familyCone D g c).pt)
    (he : e.hom ≫ limitToBase D g c = limitToBase D f c) :
    ∃ (i : I) (e' : (family D f).obj i ≅ (family D g).obj i),
      e'.hom ≫ toBase D g i = toBase D f i := by
  have he' : e.inv ≫ limitToBase D f c = limitToBase D g c := by
    rw [← he, Iso.inv_hom_id_assoc]
  obtain ⟨i, a, ha, hao⟩ := liftHom D f g c hc e.hom he
  obtain ⟨j, b, hb, hbo⟩ := liftHom D g f c hc e.inv he'
  let k := IsCofiltered.min i j
  let mi : k ⟶ i := IsCofiltered.minToLeft i j
  let mj : k ⟶ j := IsCofiltered.minToRight i j
  let aₖ := atStage D f g ((family D f).map mi ≫ a) (by
    rw [Category.assoc, hao, ← Category.assoc, family_map_toFixed])
  let bₖ := atStage D g f ((family D g).map mj ≫ b) (by
    rw [Category.assoc, hbo, ← Category.assoc, family_map_toFixed])
  have haoₖ : aₖ ≫ toBase D g k = toBase D f k := atStage_toBase ..
  have hboₖ : bₖ ≫ toBase D f k = toBase D g k := atStage_toBase ..
  have hafₖ : aₖ ≫ toFixed D g k = (family D f).map mi ≫ a := atStage_toFixed ..
  have hbfₖ : bₖ ≫ toFixed D f k = (family D g).map mj ≫ b := atStage_toFixed ..
  have haₖ : (familyCone D f c).π.app k ≫ aₖ = e.hom ≫ (familyCone D g c).π.app k := by
    apply family_hom_ext D g
    · simp only [Category.assoc, haoₖ, family_π_toBase]
      rw [← Category.assoc, he]
    · simp only [Category.assoc, hafₖ, family_π_toFixed]
      rw [← Category.assoc, Cone.w, ha]
  have hbₖ : (familyCone D g c).π.app k ≫ bₖ = e.inv ≫ (familyCone D f c).π.app k := by
    apply family_hom_ext D f
    · simp only [Category.assoc, hboₖ, family_π_toBase]
      rw [← Category.assoc, he']
    · simp only [Category.assoc, hbfₖ, family_π_toFixed]
      rw [← Category.assoc, Cone.w, hb]
  obtain ⟨l, ml, hl⟩ := eventuallyEq D f f c hc (aₖ ≫ bₖ) (𝟙 _)
    (by simp only [Category.assoc, hboₖ, haoₖ]) (Category.id_comp _)
    (by
      rw [← Category.assoc, haₖ, Category.assoc, hbₖ, Iso.hom_inv_id_assoc, Category.comp_id])
  obtain ⟨r, mr, hr⟩ := eventuallyEq D g g c hc (bₖ ≫ aₖ) (𝟙 _)
    (by simp only [Category.assoc, hboₖ, haoₖ]) (Category.id_comp _)
    (by
      rw [← Category.assoc, hbₖ, Category.assoc, haₖ, Iso.inv_hom_id_assoc, Category.comp_id])
  obtain ⟨s, sl, sr, hs⟩ := IsCofiltered.cospan ml mr
  let m : s ⟶ k := sl ≫ ml
  have hlf : (family D f).map m ≫ aₖ ≫ bₖ = (family D f).map m := by
    simpa [m, Category.assoc] using congrArg ((family D f).map sl ≫ ·) hl
  have hrg : (family D g).map m ≫ bₖ ≫ aₖ = (family D g).map m := by
    simpa [m, hs, Category.assoc] using congrArg ((family D g).map sr ≫ ·) hr
  let aₛ := atStage D f g ((family D f).map m ≫ aₖ ≫ toFixed D g k) (by
    simp only [Category.assoc]
    rw [← family_condition D g, ← Category.assoc aₖ, haoₖ, ← Category.assoc,
      family_map_toBase, Category.assoc, Over.w, family_condition D f])
  let bₛ := atStage D g f ((family D g).map m ≫ bₖ ≫ toFixed D f k) (by
    simp only [Category.assoc]
    rw [← family_condition D f, ← Category.assoc bₖ, hboₖ, ← Category.assoc,
      family_map_toBase, Category.assoc, Over.w, family_condition D g])
  have haoₛ : aₛ ≫ toBase D g s = toBase D f s := atStage_toBase ..
  have hboₛ : bₛ ≫ toBase D f s = toBase D g s := atStage_toBase ..
  have hafₛ : aₛ ≫ toFixed D g s = (family D f).map m ≫ aₖ ≫ toFixed D g k :=
    atStage_toFixed ..
  have hbfₛ : bₛ ≫ toFixed D f s = (family D g).map m ≫ bₖ ≫ toFixed D f k :=
    atStage_toFixed ..
  have hₐ : aₛ ≫ (family D g).map m = (family D f).map m ≫ aₖ := by
    apply family_hom_ext D g
    · simp only [Category.assoc, family_map_toBase, haoₖ, reassoc_of% haoₛ]
    · simp only [Category.assoc, family_map_toFixed, hafₛ]
  have hᵦ : bₛ ≫ (family D f).map m = (family D g).map m ≫ bₖ := by
    apply family_hom_ext D f
    · simp only [Category.assoc, family_map_toBase, hboₖ, reassoc_of% hboₛ]
    · simp only [Category.assoc, family_map_toFixed, hbfₛ]
  refine ⟨s, ⟨aₛ, bₛ, ?_, ?_⟩, haoₛ⟩
  · apply (family_map_isPullback D f m).hom_ext
    · rw [Category.assoc, hᵦ, ← Category.assoc, hₐ, Category.assoc, hlf, Category.id_comp]
    · simp only [Category.assoc, hboₛ, haoₛ, Category.id_comp]
  · apply (family_map_isPullback D g m).hom_ext
    · rw [Category.assoc, hₐ, ← Category.assoc, hᵦ, Category.assoc, hrg, Category.id_comp]
    · simp only [Category.assoc, haoₛ, hboₛ, Category.id_comp]

end Descent


section Geometry

variable {I : Type} [SmallCategory I] {S X : Scheme.{0}} (D : I ⥤ Over S)
variable (f : X ⟶ S) (c : Cone D)

private lemma family_π_isPullback (i : I) :
    IsPullback ((familyCone D f c).π.app i) (limitToBase D f c)
      (toBase D f i) (c.π.app i).left := by
  refine (IsPullback.paste_horiz_iff (IsPullback.of_hasPullback (D.obj i).hom f).flip
    (family_π_toBase D f c i)).mp ?_
  change IsPullback ((familyCone D f c).π.app i ≫ toFixed D f i) (limitToBase D f c)
    f ((c.π.app i).left ≫ (D.obj i).hom)
  rw [family_π_toFixed D f c i, Over.w]
  exact (IsPullback.of_hasPullback c.pt.hom f).flip

-- A stage open pulled back to the limit is itself a base change over the stage.
private lemma openAtLimit_isPullback (i : I) (U : ((family D f).obj i).Opens) :
    IsPullback ((familyCone D f c).π.app i ∣_ U)
      (((familyCone D f c).π.app i ⁻¹ᵁ U).ι ≫ limitToBase D f c)
      (U.ι ≫ toBase D f i) (c.π.app i).left :=
  (isPullback_morphismRestrict _ U).paste_vert (family_π_isPullback D f c i)

-- A nonempty affine scheme of finite type over an algebraically closed field has a rational point.
private lemma existsRationalPoint {k : Type} [Field k] [IsAlgClosed k]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of k))
    [IsAffine X] [Nonempty X] [LocallyOfFiniteType f] :
    ∃ x : Spec (.of k) ⟶ X, x ≫ f = 𝟙 _ := by
  obtain ⟨p, hp : Spec.map p = X.isoSpec.inv ≫ f⟩ :=
    Spec.homEquiv.symm.surjective (X.isoSpec.inv ≫ f)
  let R := Γ(X, ⊤)
  let : Algebra k R := p.hom.toAlgebra
  have : Nontrivial R := PrimeSpectrum.nonempty_iff_nontrivial.mp
    ⟨X.isoSpec.hom (Classical.arbitrary X)⟩
  have : LocallyOfFiniteType (Spec.map p) := hp ▸ inferInstance
  have : Algebra.FiniteType k R := HasRingHomProperty.Spec_iff.mp
    (show LocallyOfFiniteType (Spec.map p) from inferInstance)
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (α := R)
  let : Field (R ⧸ M) := Ideal.Quotient.field M
  have : Algebra.FiniteType k (R ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k M) Ideal.Quotient.mk_surjective
  have : Module.Finite k (R ⧸ M) := finite_of_finite_type_of_isJacobsonRing k (R ⧸ M)
  let q : R ⧸ M →ₐ[k] k := IsAlgClosed.lift
  refine ⟨Spec.map (CommRingCat.ofHom (q.toRingHom.comp (Ideal.Quotient.mk M))) ≫
    X.isoSpec.inv, ?_⟩
  rw [Category.assoc, ← hp, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext q.commutes)

-- Pull back an open in a family along a section of its base.
private lemma specializeOpen {B W : Scheme.{0}} (p : B ⟶ S)
    (U : (pullback p f).Opens) (t : S ⟶ B) (ht : t ≫ p = 𝟙 S)
    (u : W ⟶ U.toScheme) (w : W ⟶ S)
    (h : IsPullback u w (U.ι ≫ pullback.fst p f) t) :
    IsOpenImmersion (u ≫ U.ι ≫ pullback.snd p f) ∧
      (u ≫ U.ι ≫ pullback.snd p f) ≫ f = w := by
  let a := u ≫ U.ι ≫ pullback.snd p f
  have ha : a ≫ f = w := by
    simp only [a, Category.assoc]
    rw [← pullback.condition, ← Category.assoc U.ι, ← Category.assoc u, h.w,
      Category.assoc, ht, Category.comp_id]
  let l : X ⟶ pullback p f :=
    pullback.lift (f ≫ t) (𝟙 _) (by simp [Category.assoc, ht])
  have hl : IsPullback l f (pullback.fst p f) t := by
    refine (IsPullback.paste_horiz_iff (IsPullback.of_hasPullback p f).flip
      (pullback.lift_fst _ _ _)).mp ?_
    simpa only [l, pullback.lift_snd, ht] using (IsPullback.of_id_fst (f := f))
  have he : u ≫ U.ι = a ≫ l := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, hl.w, ← reassoc_of% ha] using h.w
    · have hls : l ≫ pullback.snd p f = 𝟙 X := pullback.lift_snd _ _ _
      change a = (a ≫ l) ≫ pullback.snd p f
      rw [Category.assoc, hls, Category.comp_id]
  have h' := (IsPullback.paste_vert_iff hl he).mp (by simpa only [ha] using h)
  exact ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback h' inferInstance, ha⟩

private lemma birational_of_common_open {S X Y W : Scheme.{0}}
    [IsIntegral X] [IsIntegral Y] [Nonempty W]
    (f : X ⟶ S) (g : Y ⟶ S) (a : W ⟶ X) (b : W ⟶ Y)
    [IsOpenImmersion a] [IsOpenImmersion b] (h : a ≫ f = b ≫ g) :
    Scheme.BirationalOver f g := by
  have dominant {Z : Scheme.{0}} [IsIntegral Z] (i : W ⟶ Z) [IsOpenImmersion i] :
      IsDominant i := by
    refine ⟨IsOpen.dense ?_ (Set.range_nonempty i)⟩
    rw [← Set.image_univ]
    exact i.isOpenEmbedding.isOpenMap _ isOpen_univ
  have : IsDominant a := dominant a
  have : IsDominant b := dominant b
  exact (a.birationalOver f _ rfl).symm.trans (b.birationalOver g _ h.symm)

end Geometry


private lemma affineCommonOpen {B X Y : Scheme.{0}} [Nonempty Y]
    (f : X ⟶ B) (g : Y ⟶ B) (h : Scheme.BirationalOver f g) :
    ∃ (U : X.Opens) (V : Y.Opens) (e : U.toScheme ≅ V.toScheme),
      IsAffineOpen U ∧ IsAffineOpen V ∧ Nonempty U ∧
        e.hom ≫ V.ι ≫ g = U.ι ≫ f := by
  let q := h.partialIso
  obtain ⟨y, hy⟩ := q.dense_target.nonempty
  let x : q.source.toScheme := q.iso.inv ⟨y, hy⟩
  obtain ⟨_, ⟨O : q.source.toScheme.Opens, hO, rfl⟩, hx, _⟩ :=
    q.source.toScheme.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ x) isOpen_univ
  let a := q.source.ι
  let b := q.iso.hom ≫ q.target.ι
  have hq : b ≫ g = a ≫ f := by
    simpa only [b, a, Category.assoc] using h.partialIso_isOver
  refine ⟨a ''ᵁ O, b ''ᵁ O, (a.isoImage O).symm ≪≫ b.isoImage O,
    hO.image_of_isOpenImmersion a, hO.image_of_isOpenImmersion b,
    ⟨⟨a x, ⟨x, hx, rfl⟩⟩⟩, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Scheme.Hom.isoImage_hom_ι_assoc]
  rw [hq, Scheme.Hom.isoImage_inv_ι_assoc]

private lemma baseFiniteType (k L : Type) [Field k] [Field L] [Algebra k L]
    (i : (Finset L)ᵒᵖ) : LocallyOfFiniteType ((bases k L).obj i).hom :=
  HasRingHomProperty.Spec_iff.mpr
    (RingHom.finiteType_algebraMap.mpr (Algebra.FiniteType.adjoin_of_finite i.unop.finite_toSet))

-- Descend the open correspondence to a finite coefficient ring, then take a rational fiber.
set_option maxHeartbeats 1600000 in
private lemma descendBirational {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [LocallyOfFiniteType g]
    [Nonempty (familyCone (bases k L) g (baseCone k L)).pt]
    (h : Scheme.BirationalOver (limitToBase (bases k L) f (baseCone k L))
      (limitToBase (bases k L) g (baseCone k L))) :
    Scheme.BirationalOver f g := by
  classical
  let S := Spec (.of k)
  let D := bases k L
  let c := baseCone k L
  let hc := baseLimit k L
  have (i : _) : IsAffine (D.obj i).left := inferInstanceAs (IsAffine (Spec _))
  have {i j : _} (m : i ⟶ j) : IsAffineHom (D.map m).left := isAffineHom_of_isAffine _
  have (i : _) : LocallyOfFiniteType (D.obj i).hom := baseFiniteType k L i
  have (i : _) : IsLocallyNoetherian (D.obj i).left :=
    LocallyOfFiniteType.isLocallyNoetherian (D.obj i).hom
  have (i : _) : LocallyOfFiniteType (toBase D f i) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (D.obj i).hom f).flip ‹LocallyOfFiniteType f›
  have (i : _) : LocallyOfFiniteType (toBase D g i) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (D.obj i).hom g).flip ‹LocallyOfFiniteType g›
  have (i : _) : IsLocallyNoetherian ((family D f).obj i) :=
    LocallyOfFiniteType.isLocallyNoetherian (toBase D f i)
  have (i : _) : IsLocallyNoetherian ((family D g).obj i) :=
    LocallyOfFiniteType.isLocallyNoetherian (toBase D g i)
  have {i j : _} (m : i ⟶ j) : IsAffineHom ((family D f).map m) := family_map_affine D f m
  have {i j : _} (m : i ⟶ j) : IsAffineHom ((family D g).map m) := family_map_affine D g m
  obtain ⟨Uₗ, Vₗ, e, hUₗ, hVₗ, hn, he⟩ := affineCommonOpen
    (limitToBase D f c) (limitToBase D g c) h
  obtain ⟨ix, U₀, hU₀, hx⟩ := exists_isAffineOpen_preimage_eq
    (family D f) _ (familyLimit D f c hc) Uₗ hUₗ
  obtain ⟨iy, V₀, hV₀, hy⟩ := exists_isAffineOpen_preimage_eq
    (family D g) _ (familyLimit D g c hc) Vₗ hVₗ
  let i := IsCofiltered.min ix iy
  let mx : i ⟶ ix := IsCofiltered.minToLeft ix iy
  let my : i ⟶ iy := IsCofiltered.minToRight ix iy
  let U := (family D f).map mx ⁻¹ᵁ U₀
  let V := (family D g).map my ⁻¹ᵁ V₀
  have hU : IsAffineOpen U := hU₀.preimage _
  have hV : IsAffineOpen V := hV₀.preimage _
  have eqU : (familyCone D f c).π.app i ⁻¹ᵁ U = Uₗ := by
    rw [show U = (family D f).map mx ⁻¹ᵁ U₀ from rfl, ← Scheme.Hom.comp_preimage, Cone.w, hx]
  have eqV : (familyCone D g c).π.app i ⁻¹ᵁ V = Vₗ := by
    rw [show V = (family D g).map my ⁻¹ᵁ V₀ from rfl, ← Scheme.Hom.comp_preimage, Cone.w, hy]
  let D' : Over i ⥤ Over (D.obj i).left := Over.post (X := i) (D ⋙ Over.forget S)
  let c' : Cone D' := (Over.conePost (D ⋙ Over.forget S) i).obj ((Over.forget S).mapCone c)
  have hc' : IsLimit c' := Over.isLimitConePost i (isLimitOfPreserves (Over.forget S) hc)
  let u := U.ι ≫ toBase D f i
  let v := V.ι ≫ toBase D g i
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  have : LocallyOfFinitePresentation (toBase D f i) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation (toBase D g i) :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : LocallyOfFinitePresentation u := locallyOfFinitePresentation_comp _ _
  have : LocallyOfFinitePresentation v := locallyOfFinitePresentation_comp _ _
  have affineStage (j : Over i) : IsAffine (D'.obj j).left := ‹∀ i, IsAffine (D.obj i).left› j.left
  have {j j' : Over i} (m : j ⟶ j') : IsAffineHom (D'.map m).left := isAffineHom_of_isAffine _
  have (j : Over i) : IsAffine ((family D' u).obj j) := by
    have hproj : IsAffineHom (pullback.fst (D'.obj j).hom u) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback (D'.obj j).hom u).flip (isAffineHom_of_isAffine u)
    exact @isAffine_of_isAffineHom _ _ (pullback.fst (D'.obj j).hom u) hproj (affineStage j)
  have (j : Over i) : IsAffine ((family D' v).obj j) := by
    have hproj : IsAffineHom (pullback.fst (D'.obj j).hom v) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback (D'.obj j).hom v).flip (isAffineHom_of_isAffine v)
    exact @isAffine_of_isAffineHom _ _ (pullback.fst (D'.obj j).hom v) hproj (affineStage j)
  let eu : _ ≅ (familyCone D' u c').pt := (openAtLimit_isPullback D f c i U).flip.isoPullback
  let ev : _ ≅ (familyCone D' v c').pt := (openAtLimit_isPullback D g c i V).flip.isoPullback
  let alpha := (familyCone D f c).pt.isoOfEq eqU
  let beta := (familyCone D g c).pt.isoOfEq eqV
  let E : (familyCone D' u c').pt ≅ (familyCone D' v c').pt :=
    eu.symm ≪≫ alpha ≪≫ e ≪≫ beta.symm ≪≫ ev
  have euf : eu.hom ≫ limitToBase D' u c' =
      ((familyCone D f c).π.app i ⁻¹ᵁ U).ι ≫ limitToBase D f c :=
    (openAtLimit_isPullback D f c i U).flip.isoPullback_hom_fst
  have evf : ev.hom ≫ limitToBase D' v c' =
      ((familyCone D g c).π.app i ⁻¹ᵁ V).ι ≫ limitToBase D g c :=
    (openAtLimit_isPullback D g c i V).flip.isoPullback_hom_fst
  have alphai : alpha.hom ≫ Uₗ.ι = ((familyCone D f c).π.app i ⁻¹ᵁ U).ι :=
    Scheme.isoOfEq_hom_ι _ eqU
  have betai : beta.inv ≫ ((familyCone D g c).π.app i ⁻¹ᵁ V).ι = Vₗ.ι :=
    Scheme.isoOfEq_inv_ι _ eqV
  have Eover : E.hom ≫ limitToBase D' v c' = limitToBase D' u c' := by
    rw [← cancel_epi eu.hom]
    simp only [E, Iso.trans_hom, Iso.symm_hom, Category.assoc, evf, euf, Iso.hom_inv_id_assoc]
    have hleft := (Category.assoc beta.inv _ (limitToBase D g c)).symm.trans
      (congrArg (· ≫ limitToBase D g c) betai)
    have hright := (Category.assoc alpha.hom _ (limitToBase D f c)).symm.trans
      (congrArg (· ≫ limitToBase D f c) alphai)
    exact (congrArg (alpha.hom ≫ e.hom ≫ ·) hleft).trans
      ((congrArg (alpha.hom ≫ ·) he).trans hright)
  obtain ⟨j, ej, hej⟩ := descendIso D' u v c' hc' E Eover
  have hn' : Nonempty ((family D' u).obj j) :=
    ⟨(familyCone D' u c').π.app j (eu.hom (alpha.inv (Classical.arbitrary Uₗ)))⟩
  let p : (D'.obj j).left ⟶ S := (D.obj j.left).hom
  let d := (D'.obj j).hom
  let uj := toBase D' u j
  let vj := toBase D' v j
  have hTypeOpen : LocallyOfFiniteType uj :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback d u).flip (show LocallyOfFiniteType u from inferInstance)
  have hTypeBase : LocallyOfFiniteType p := baseFiniteType k L j.left
  have : LocallyOfFiniteType (uj ≫ p) :=
    @locallyOfFiniteType_comp _ _ _ uj p hTypeOpen hTypeBase
  obtain ⟨z, hz⟩ := existsRationalPoint (uj ≫ p)
  let t := z ≫ uj
  have hd : d ≫ (D.obj i).hom = p := Over.w (D.map j.hom)
  have ht : (t ≫ d) ≫ (D.obj i).hom = 𝟙 S := by
    rw [Category.assoc, hd]
    exact hz
  let W := pullback t uj
  let w : W ⟶ S := pullback.fst t uj
  let a : W ⟶ (family D' u).obj j := pullback.snd t uj
  have hW : Nonempty W :=
    ⟨pullback.lift (𝟙 S) z (Category.id_comp t) (Classical.arbitrary S)⟩
  have pa : IsPullback a w uj t := (IsPullback.of_hasPullback t uj).flip
  have pab : IsPullback ej.hom uj vj (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simpa only [Category.comp_id] using hej⟩
  have qa : IsPullback (a ≫ toFixed D' u j) w u (t ≫ d) :=
    pa.paste_horiz (IsPullback.of_hasPullback d u).flip
  have qb : IsPullback ((a ≫ ej.hom) ≫ toFixed D' v j) w v (t ≫ d) := by
    simpa only [Category.comp_id] using
      (pa.paste_horiz pab).paste_horiz (IsPullback.of_hasPullback d v).flip
  obtain ⟨ha, haover⟩ := specializeOpen f (D.obj i).hom U (t ≫ d) ht _ w qa
  obtain ⟨hb, hbover⟩ := specializeOpen g (D.obj i).hom V (t ≫ d) ht _ w qb
  exact birational_of_common_open f g _ _ (haover.trans hbover.symm)

private lemma birational_of_iso {S X Y : Scheme.{0}}
    (f : X ⟶ S) (g : Y ⟶ S) (e : X ≅ Y) (he : e.hom ≫ g = f) :
    Scheme.BirationalOver f g := by
  refine ⟨.ofIso e, ?_⟩
  change (X.topIso ≪≫ e ≪≫ Y.topIso.symm).hom ≫ (⊤ : Y.Opens).ι ≫ g =
    (⊤ : X.Opens).ι ≫ f
  have htop : Y.topIso.inv ≫ (⊤ : Y.Opens).ι = 𝟙 Y := Y.topIso.inv_hom_id
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, reassoc_of% htop,
    he, Scheme.topIso_hom]

-- Reordering the pullback factors and identifying complex affine space use canonical isomorphisms.
set_option maxHeartbeats 800000 in
private lemma question {X : Scheme.{0}}
    (f : X ⟶ Spec (.of (AlgebraicClosure ℚ))) [IsIntegral X] [LocallyOfFiniteType f]
    (j : AlgebraicClosure ℚ →+* ℂ) (n : ℕ)
    (h : Scheme.BirationalOver (pullback.snd f (Spec.map (CommRingCat.ofHom j)))
      (𝔸(Fin n; Spec (.of ℂ)) ↘ Spec (.of ℂ))) :
    Scheme.BirationalOver f (𝔸(Fin n; Spec (.of (AlgebraicClosure ℚ))) ↘
      Spec (.of (AlgebraicClosure ℚ))) := by
  let k := AlgebraicClosure ℚ
  let : Algebra k ℂ := j.toAlgebra
  let p := Spec.map (CommRingCat.ofHom j)
  let Y := 𝔸(Fin n; Spec (.of k))
  let g : Y ⟶ Spec (.of k) := Y ↘ Spec (.of k)
  let gC := 𝔸(Fin n; Spec (.of ℂ)) ↘ Spec (.of ℂ)
  let ey := (AffineSpace.isPullback_map (n := Fin n) p).flip.isoPullback
  let ex := pullbackSymmetry p f
  have hX : Scheme.BirationalOver (pullback.fst p f) (pullback.snd f p) :=
    birational_of_iso _ _ ex (pullbackSymmetry_hom_comp_snd p f)
  have hY : Scheme.BirationalOver gC (pullback.fst p g) :=
    birational_of_iso _ _ ey ((AffineSpace.isPullback_map (n := Fin n) p).flip.isoPullback_hom_fst)
  have : Nonempty (familyCone (bases k ℂ) g (baseCone k ℂ)).pt :=
    ⟨ey.hom (Classical.arbitrary 𝔸(Fin n; Spec (.of ℂ)))⟩
  exact descendBirational (k := k) (L := ℂ) f g (hX.trans h |>.trans hY)

end

end OMA.MO487454

theorem OMA.solution : type_of% @OMA.S_mo_487454.main := by
  intro X f _ _ _ _ j h
  obtain ⟨n, hn⟩ := h
  exact ⟨n, OMA.MO487454.question f j n hn⟩
