import OMAStatements.S_mo_320659

/-!
Crux. For every field k, topological group G, topological space X with a continuous
left G-action, and sheaf I of k-vector spaces on X, there is a sheaf P on X such
that for every equivariant sheaf F and every morphism f from its underlying
sheaf to I there exist an equivariant sheaf Q, an equivariant map q : F ⟶ Q,
a monomorphism j : Q.sheaf ⟶ P, and a map p : Q.sheaf ⟶ I with q.val ≫ p = f.
The proposed P is the product of all finite iterates of the inverse-image
functors obtained by normalizing either end of a groupoid arrow.
-/

open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_320659 (EquivariantSheaf)

universe u

noncomputable section

namespace Mo320659

variable {k G X : Type u} [Field k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

private abbrev Sh (k : Type u) [Field k] (T : TopCat.{u}) := T.Sheaf (ModuleCat.{u} k)

private abbrev pb (k : Type u) [Field k] {A B : TopCat.{u}} (f : A ⟶ B) :=
  TopCat.Sheaf.pullback (ModuleCat.{u} k) f

private def src : TopCat.of (G × X) ⟶ TopCat.of X :=
  TopCat.ofHom ⟨fun p : G × X => p.1⁻¹ • p.2, continuous_fst.inv.smul continuous_snd⟩

private def tgt : TopCat.of (G × X) ⟶ TopCat.of X :=
  TopCat.ofHom ⟨Prod.snd, continuous_snd⟩

private abbrev S := pb k (src (G := G) (X := X))
private abbrev T := pb k (tgt (G := G) (X := X))

private abbrev U : EquivariantSheaf k G X ⥤ Sh k (TopCat.of X) where
  obj F := F.sheaf
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

private instance : (U (k := k) (G := G) (X := X)).Faithful where
  map_injective h := Subtype.ext h

private abbrev theta (F : EquivariantSheaf k G X) :
    (S (k := k) (G := G) (X := X)).obj F.sheaf ≅ (T (k := k) (G := G) (X := X)).obj F.sheaf :=
  F.theta

private theorem square {F H : EquivariantSheaf k G X} (f : F ⟶ H) :
    (S (k := k) (G := G) (X := X)).map (U.map f) ≫ H.theta.hom = F.theta.hom ≫ (T (k := k) (G := G) (X := X)).map (U.map f) :=
  f.property

private def homMk {F H : EquivariantSheaf k G X} (f : F.sheaf ⟶ H.sheaf)
    (h : (S (k := k) (G := G) (X := X)).map f ≫ H.theta.hom = F.theta.hom ≫ (T (k := k) (G := G) (X := X)).map f) : F ⟶ H :=
  ⟨f, h⟩

private instance pbLex {A B : TopCat.{u}} (f : A ⟶ B) :
    PreservesFiniteLimits (pb k f) := by
  unfold pb TopCat.Sheaf.pullback
  letI : ReflectsLimits (CategoryTheory.forget (ModuleCat.{u} k)) :=
    reflectsLimits_of_reflectsIsomorphisms
  exact Functor.sheafPullbackConstruction.preservesFiniteLimits _ _ _ _

private def pbAdj {A B : TopCat.{u}} (f : A ⟶ B) :=
  TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k) f

private def pbComp {A B C : TopCat.{u}} (a : A ⟶ B) (b : B ⟶ C) :
    pb k b ⋙ pb k a ≅ pb k (a ≫ b) :=
  ((pbAdj (k := k) b).comp (pbAdj (k := k) a)).leftAdjointUniq (pbAdj (k := k) (a ≫ b))

private def pbId (A : TopCat.{u}) : pb k (𝟙 A) ≅ 𝟭 (Sh k A) :=
  (pbAdj (k := k) (𝟙 A)).leftAdjointUniq Adjunction.id

private def pbCmp {A B C : TopCat.{u}} (a : A ⟶ B) (b : B ⟶ C) {t : A ⟶ C}
    (h : a ≫ b = t) : pb k b ⋙ pb k a ≅ pb k t :=
  pbComp a b ≪≫ eqToIso (congrArg (pb k) h)

private def firstFace : TopCat.of (G × G × X) ⟶ TopCat.of (G × X) :=
  TopCat.ofHom ⟨fun p : G × G × X => (p.2.1, p.1⁻¹ • p.2.2),
    (continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.inv.smul (continuous_snd.comp continuous_snd))⟩

private def lastFace : TopCat.of (G × G × X) ⟶ TopCat.of (G × X) :=
  TopCat.ofHom ⟨fun p : G × G × X => (p.1, p.2.2),
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)⟩

private def middleFace : TopCat.of (G × G × X) ⟶ TopCat.of (G × X) :=
  TopCat.ofHom ⟨fun p : G × G × X => (p.1 * p.2.1, p.2.2),
    (continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)⟩

private def identitySection : TopCat.of X ⟶ TopCat.of (G × X) :=
  TopCat.ofHom ⟨fun x : X => (1, x), continuous_const.prodMk continuous_id⟩

private theorem middle_src : middleFace (G := G) (X := X) ≫ (src (G := G) (X := X)) = (firstFace (G := G) (X := X)) ≫ (src (G := G) (X := X)) := by
  apply TopCat.hom_ext
  ext p
  change (p.1 * p.2.1)⁻¹ • p.2.2 = p.2.1⁻¹ • (p.1⁻¹ • p.2.2)
  rw [mul_inv_rev, mul_smul]

private theorem identity_src : identitySection (G := G) (X := X) ≫ (src (G := G) (X := X)) = 𝟙 _ := by
  apply TopCat.hom_ext
  ext x
  change (1 : G)⁻¹ • x = x
  simp

private def mapAlong {A : TopCat.{u}} (l : A ⟶ TopCat.of (G × X))
    {s t : A ⟶ TopCat.of X} (hs : l ≫ (src (G := G) (X := X)) = s) (ht : l ≫ (tgt (G := G) (X := X)) = t)
    {F : Sh k (TopCat.of X)} (a : (S (k := k) (G := G) (X := X)).obj F ⟶ (T (k := k) (G := G) (X := X)).obj F) :
    (pb k s).obj F ⟶ (pb k t).obj F :=
  (pbCmp l (src (G := G) (X := X)) hs).inv.app F ≫ (pb k l).map a ≫ (pbCmp l (tgt (G := G) (X := X)) ht).hom.app F

private theorem mapAlong_natural {A : TopCat.{u}} (l : A ⟶ TopCat.of (G × X))
    {s t : A ⟶ TopCat.of X} (hs : l ≫ (src (G := G) (X := X)) = s) (ht : l ≫ (tgt (G := G) (X := X)) = t)
    {F H : Sh k (TopCat.of X)} {a : (S (k := k) (G := G) (X := X)).obj F ⟶ (T (k := k) (G := G) (X := X)).obj F} {b : (S (k := k) (G := G) (X := X)).obj H ⟶ (T (k := k) (G := G) (X := X)).obj H}
    {f : F ⟶ H} (h : (S (k := k) (G := G) (X := X)).map f ≫ b = a ≫ (T (k := k) (G := G) (X := X)).map f) :
    (pb k s).map f ≫ mapAlong (G := G) (X := X) l hs ht b = mapAlong (G := G) (X := X) l hs ht a ≫ (pb k t).map f := by
  have hS : (pb k s).map f ≫ (pbCmp l (src (G := G) (X := X)) hs).inv.app H =
      (pbCmp l (src (G := G) (X := X)) hs).inv.app F ≫ (pb k l).map ((S (k := k) (G := G) (X := X)).map f) :=
    (pbCmp l (src (G := G) (X := X)) hs).inv.naturality f
  have hT : (pb k l).map ((T (k := k) (G := G) (X := X)).map f) ≫
      (pbCmp l (tgt (G := G) (X := X)) ht).hom.app H =
    (pbCmp l (tgt (G := G) (X := X)) ht).hom.app F ≫ (pb k t).map f :=
    (pbCmp l (tgt (G := G) (X := X)) ht).hom.naturality f
  unfold mapAlong
  rw [reassoc_of% hS, ← Functor.map_comp_assoc, h, Functor.map_comp, Category.assoc, hT]
  simp only [Category.assoc]

private abbrev face₀ {F : Sh k (TopCat.of X)} (a : (S (k := k) (G := G) (X := X)).obj F ⟶ (T (k := k) (G := G) (X := X)).obj F) :=
  mapAlong (G := G) (X := X) (firstFace (G := G) (X := X)) rfl rfl a

private abbrev face₁ {F : Sh k (TopCat.of X)} (a : (S (k := k) (G := G) (X := X)).obj F ⟶ (T (k := k) (G := G) (X := X)).obj F) :=
  mapAlong (G := G) (X := X) (middleFace (G := G) (X := X)) (middle_src (G := G) (X := X)) (show (middleFace (G := G) (X := X)) ≫ (tgt (G := G) (X := X)) = (lastFace (G := G) (X := X)) ≫ (tgt (G := G) (X := X)) from rfl) a

private abbrev face₂ {F : Sh k (TopCat.of X)} (a : (S (k := k) (G := G) (X := X)).obj F ⟶ (T (k := k) (G := G) (X := X)).obj F) :=
  mapAlong (G := G) (X := X) (lastFace (G := G) (X := X)) (show (lastFace (G := G) (X := X)) ≫ (src (G := G) (X := X)) = (firstFace (G := G) (X := X)) ≫ (tgt (G := G) (X := X)) from rfl) rfl a

private abbrev atUnit {F : Sh k (TopCat.of X)} (a : (S (k := k) (G := G) (X := X)).obj F ⟶ (T (k := k) (G := G) (X := X)).obj F) :=
  mapAlong (G := G) (X := X) (identitySection (G := G) (X := X)) (identity_src (G := G) (X := X)) (show (identitySection (G := G) (X := X)) ≫ (tgt (G := G) (X := X)) = 𝟙 _ from rfl) a

private def dataOfCocone {ι : Type u} (F : ι → EquivariantSheaf k G X)
    {H : Sh k (TopCat.of X)} (b : (S (k := k) (G := G) (X := X)).obj H ≅ (T (k := k) (G := G) (X := X)).obj H) (q : ∀ i, (F i).sheaf ⟶ H)
    (comm : ∀ i, (S (k := k) (G := G) (X := X)).map (q i) ≫ b.hom = (F i).theta.hom ≫ (T (k := k) (G := G) (X := X)).map (q i))
    (joint : ∀ {A : TopCat.{u}} (l : A ⟶ TopCat.of X) {Y : Sh k A}
      (f g : (pb k l).obj H ⟶ Y), (∀ i, (pb k l).map (q i) ≫ f =
        (pb k l).map (q i) ≫ g) → f = g) :
    EquivariantSheaf k G X where
  sheaf := H
  theta := b
  cocycle := by
    change face₀ (G := G) (X := X) b.hom ≫ face₂ (G := G) (X := X) b.hom = face₁ (G := G) (X := X) b.hom
    apply joint ((firstFace (G := G) (X := X)) ≫ (src (G := G) (X := X)))
    intro i
    have h₀ := mapAlong_natural (G := G) (X := X) (firstFace (G := G) (X := X)) rfl rfl (comm i)
    have h₂ := mapAlong_natural (G := G) (X := X) (lastFace (G := G) (X := X)) (show (lastFace (G := G) (X := X)) ≫ (src (G := G) (X := X)) = (firstFace (G := G) (X := X)) ≫ (tgt (G := G) (X := X)) from rfl)
      rfl (comm i)
    have h₁ := mapAlong_natural (G := G) (X := X) (middleFace (G := G) (X := X)) (middle_src (G := G) (X := X))
      (show (middleFace (G := G) (X := X)) ≫ (tgt (G := G) (X := X)) = (lastFace (G := G) (X := X)) ≫ (tgt (G := G) (X := X)) from rfl) (comm i)
    change _ ≫ face₀ (G := G) (X := X) b.hom = face₀ (G := G) (X := X) (F i).theta.hom ≫ _ at h₀
    change _ ≫ face₂ (G := G) (X := X) b.hom = face₂ (G := G) (X := X) (F i).theta.hom ≫ _ at h₂
    change _ ≫ face₁ (G := G) (X := X) b.hom = face₁ (G := G) (X := X) (F i).theta.hom ≫ _ at h₁
    have h : face₀ (G := G) (X := X) (F i).theta.hom ≫ face₂ (G := G) (X := X) (F i).theta.hom = face₁ (G := G) (X := X) (F i).theta.hom :=
      (F i).cocycle
    rw [← Category.assoc, h₀, Category.assoc, h₂, h₁, ← Category.assoc, h]
  unit := by
    change atUnit (G := G) (X := X) b.hom = 𝟙 _
    apply joint (𝟙 (TopCat.of X))
    intro i
    have h := mapAlong_natural (G := G) (X := X) (identitySection (G := G) (X := X)) (identity_src (G := G) (X := X))
      (show (identitySection (G := G) (X := X)) ≫ (tgt (G := G) (X := X)) = 𝟙 _ from rfl) (comm i)
    change _ ≫ atUnit (G := G) (X := X) b.hom = atUnit (G := G) (X := X) (F i).theta.hom ≫ _ at h
    have hi : atUnit (G := G) (X := X) (F i).theta.hom = 𝟙 _ := (F i).unit
    rw [h, hi, Category.id_comp, Category.comp_id]

private def dataOfEpi (F : EquivariantSheaf k G X) {H : Sh k (TopCat.of X)}
    (b : (S (k := k) (G := G) (X := X)).obj H ≅ (T (k := k) (G := G) (X := X)).obj H) (q : F.sheaf ⟶ H) [Epi q]
    (comm : (S (k := k) (G := G) (X := X)).map q ≫ b.hom = F.theta.hom ≫ (T (k := k) (G := G) (X := X)).map q) : EquivariantSheaf k G X :=
  dataOfCocone (ι := PUnit) (fun _ => F) b (fun _ => q) (fun _ => comm)
    (by
      intro A l Y f g he
      exact (cancel_epi ((pb k l).map q)).mp (he PUnit.unit))

private def dataOfMono (F : EquivariantSheaf k G X) {H : Sh k (TopCat.of X)}
    (b : (S (k := k) (G := G) (X := X)).obj H ≅ (T (k := k) (G := G) (X := X)).obj H) (q : H ⟶ F.sheaf) [Mono q]
    (comm : (S (k := k) (G := G) (X := X)).map q ≫ F.theta.hom = b.hom ≫ (T (k := k) (G := G) (X := X)).map q) : EquivariantSheaf k G X where
  sheaf := H
  theta := b
  cocycle := by
    change face₀ (G := G) (X := X) b.hom ≫ face₂ (G := G) (X := X) b.hom = face₁ (G := G) (X := X) b.hom
    apply (cancel_mono ((pb k ((lastFace (G := G) (X := X)) ≫ (tgt (G := G) (X := X)))).map q)).mp
    have h₀ := mapAlong_natural (G := G) (X := X) (firstFace (G := G) (X := X)) rfl rfl comm
    have h₂ := mapAlong_natural (G := G) (X := X) (lastFace (G := G) (X := X)) (show (lastFace (G := G) (X := X)) ≫ (src (G := G) (X := X)) = (firstFace (G := G) (X := X)) ≫ (tgt (G := G) (X := X)) from rfl) rfl comm
    have h₁ := mapAlong_natural (G := G) (X := X) (middleFace (G := G) (X := X)) (middle_src (G := G) (X := X))
      (show (middleFace (G := G) (X := X)) ≫ (tgt (G := G) (X := X)) = (lastFace (G := G) (X := X)) ≫ (tgt (G := G) (X := X)) from rfl) comm
    change _ ≫ face₀ (G := G) (X := X) F.theta.hom = face₀ (G := G) (X := X) b.hom ≫ _ at h₀
    change _ ≫ face₂ (G := G) (X := X) F.theta.hom = face₂ (G := G) (X := X) b.hom ≫ _ at h₂
    change _ ≫ face₁ (G := G) (X := X) F.theta.hom = face₁ (G := G) (X := X) b.hom ≫ _ at h₁
    have h : face₀ (G := G) (X := X) F.theta.hom ≫ face₂ (G := G) (X := X) F.theta.hom = face₁ (G := G) (X := X) F.theta.hom := F.cocycle
    rw [Category.assoc, ← h₂, ← Category.assoc, ← h₀, ← h₁, Category.assoc, h]
  unit := by
    change atUnit (G := G) (X := X) b.hom = 𝟙 _
    apply (cancel_mono ((pb k (𝟙 (TopCat.of X))).map q)).mp
    have h := mapAlong_natural (G := G) (X := X) (identitySection (G := G) (X := X)) (identity_src (G := G) (X := X))
      (show (identitySection (G := G) (X := X)) ≫ (tgt (G := G) (X := X)) = 𝟙 _ from rfl) comm
    change _ ≫ atUnit (G := G) (X := X) F.theta.hom = atUnit (G := G) (X := X) b.hom ≫ _ at h
    have hi : atUnit (G := G) (X := X) F.theta.hom = 𝟙 _ := F.unit
    rw [← h, hi, Category.id_comp, Category.comp_id]

private theorem pbEquiv {A B : TopCat.{u}} (e : A ≅ B) : (pb k e.hom).IsEquivalence :=
  Functor.IsEquivalence.mk' (pb k e.inv)
    (pbCmp e.inv e.hom e.inv_hom_id ≪≫ pbId B).symm
    (pbCmp e.hom e.inv e.hom_inv_id ≪≫ pbId A)

private def actionIso (g : G) : TopCat.of X ≅ TopCat.of X where
  hom := TopCat.ofHom ⟨fun x => g • x, continuous_const.smul continuous_id⟩
  inv := TopCat.ofHom ⟨fun x => g⁻¹ • x, continuous_const.smul continuous_id⟩
  hom_inv_id := by
    apply TopCat.hom_ext
    ext x
    change g⁻¹ • (g • x) = x
    simp
  inv_hom_id := by
    apply TopCat.hom_ext
    ext x
    change g • (g⁻¹ • x) = x
    simp

private def targetSlice (g : G) : TopCat.of X ⟶ TopCat.of (G × X) :=
  TopCat.ofHom ⟨fun x => (g, x), continuous_const.prodMk continuous_id⟩

private def sourceSlice (g : G) : TopCat.of X ⟶ TopCat.of (G × X) :=
  TopCat.ofHom ⟨fun x => (g, g • x), continuous_const.prodMk
    (continuous_const.smul continuous_id)⟩

private theorem sourceSlice_src (g : G) : sourceSlice (X := X) g ≫ (src (G := G) (X := X)) = 𝟙 _ := by
  apply TopCat.hom_ext
  ext x
  change g⁻¹ • (g • x) = x
  simp

private def sourceSliceS (g : G) : (S (k := k) (G := G) (X := X)) ⋙ pb k (sourceSlice g) ≅ 𝟭 (Sh k (TopCat.of X)) :=
  pbCmp (sourceSlice g) (src (G := G) (X := X)) (sourceSlice_src g) ≪≫ pbId _

private def targetSliceT (g : G) : (T (k := k) (G := G) (X := X)) ⋙ pb k (targetSlice g) ≅ 𝟭 (Sh k (TopCat.of X)) :=
  pbCmp (targetSlice g) (tgt (G := G) (X := X)) rfl ≪≫ pbId _

private def sourceSliceT (g : G) : (T (k := k) (G := G) (X := X)) ⋙ pb k (sourceSlice g) ≅ pb k (actionIso (X := X) g).hom :=
  pbCmp (sourceSlice g) (tgt (G := G) (X := X)) rfl

private def targetSliceS (g : G) : (S (k := k) (G := G) (X := X)) ⋙ pb k (targetSlice g) ≅ pb k (actionIso (X := X) g).inv :=
  pbCmp (targetSlice g) (src (G := G) (X := X)) rfl

private def normalized (i : G ⊕ G) : Sh k (TopCat.of X) ⥤ Sh k (TopCat.of X) :=
  match i with
  | .inl g => pb k (actionIso g).hom
  | .inr g => pb k (actionIso g).inv

private instance normalized_limits (i : G ⊕ G) :
    PreservesLimits (normalized (k := k) (X := X) i) := by
  cases i with
  | inl g =>
    letI := pbEquiv (k := k) (actionIso (X := X) g)
    exact (Adjunction.ofIsRightAdjoint (pb k (actionIso (X := X) g).hom)).rightAdjoint_preservesLimits
  | inr g =>
    letI : (pb k (actionIso (X := X) g).inv).IsEquivalence :=
      pbEquiv (k := k) (actionIso (X := X) g).symm
    exact (Adjunction.ofIsRightAdjoint (pb k (actionIso (X := X) g).inv)).rightAdjoint_preservesLimits

private def normalizedMap (F : EquivariantSheaf k G X) (i : G ⊕ G) :
    F.sheaf ⟶ (normalized i).obj F.sheaf :=
  match i with
  | .inl g => (sourceSliceS g).inv.app F.sheaf ≫
      (pb k (sourceSlice g)).map F.theta.hom ≫ (sourceSliceT g).hom.app F.sheaf
  | .inr g => (targetSliceT g).inv.app F.sheaf ≫
      (pb k (targetSlice g)).map F.theta.inv ≫ (targetSliceS g).hom.app F.sheaf

set_option maxHeartbeats 700000 in
private theorem detectPullback {A B : TopCat.{u}} {ι : Type u} (l : ι → (A ⟶ B))
    (hl : ∀ b : B, ∃ (i : ι) (a : A), ContinuousMap.toFun (TopCat.Hom.hom (l i)) a = b) {F H : Sh k B} {f h : F ⟶ H}
    (eqs : ∀ i, (pb k (l i)).map f = (pb k (l i)).map h) : f = h := by
  refine ((Opens.isConservativeFamilyOfPoints_pointsGrothendieckTopology (↑B : Type u)).jointlyFaithful
    (ModuleCat.{u} k)).map_injective ?_
  rintro ⟨Φ, ⟨b⟩⟩
  obtain ⟨i, a, rfl⟩ := hl b
  letI : InitiallySmall
      (TopologicalSpace.Opens.map (l i) ⋙ (Opens.pointGrothendieckTopology a).fiber).Elements :=
    (Opens.pointGrothendieckTopology (ContinuousMap.toFun (TopCat.Hom.hom (l i)) a)).initiallySmall
  let e : (Opens.pointGrothendieckTopology (ContinuousMap.toFun (TopCat.Hom.hom (l i)) a)).sheafFiber ≅
      pb k (l i) ⋙ (Opens.pointGrothendieckTopology a).sheafFiber :=
    (Opens.pointGrothendieckTopology a).sheafFiberComapIso
      (TopologicalSpace.Opens.map (l i)) (coverPreserving_opens_map (l i)) (ModuleCat.{u} k)
  letI : IsIso (e.hom.app H) := ⟨⟨e.inv.app H, e.hom_inv_id_app H, e.inv_hom_id_app H⟩⟩
  apply (cancel_mono (e.hom.app H)).mp
  exact (e.hom.naturality f).trans
    ((congrArg (fun t => e.hom.app F ≫ (Opens.pointGrothendieckTopology a).sheafFiber.map t) (eqs i)).trans
      (e.hom.naturality h).symm)

section Words

variable {C : Type (u + 1)} [Category.{u} C] {ι : Type u}
  (A : ι → C ⥤ C)

private def wordFunctor : List ι → C ⥤ C
  | [] => 𝟭 C
  | i :: w => wordFunctor w ⋙ A i

variable {A} {F I : C} (a : ∀ i, F ⟶ (A i).obj F)

private def wordMap : (w : List ι) → F ⟶ (wordFunctor A w).obj F
  | [] => 𝟙 F
  | i :: w => a i ≫ (A i).map (wordMap w)

variable [HasProducts.{u} C]

private abbrev tests (I : C) : List ι → C := fun w => (wordFunctor A w).obj I

private def observe (f : F ⟶ I) : F ⟶ ∏ᶜ tests (A := A) I :=
  Pi.lift (fun w => wordMap a w ≫ (wordFunctor A w).map f)

private theorem kernel_observe [HasZeroMorphisms C] [HasKernels C]
    [∀ i, PreservesLimits (A i)] [∀ i, (A i).PreservesZeroMorphisms]
    (f : F ⟶ I) (i : ι) :
    kernel.ι (observe a f) ≫ a i ≫ (A i).map (observe a f) = 0 := by
  let m := observe a f
  let hc := isLimitOfPreserves (A i) (limit.isLimit (Discrete.functor (tests (A := A) I)))
  apply hc.hom_ext
  rintro ⟨w⟩
  change (kernel.ι m ≫ a i ≫ (A i).map m) ≫ (A i).map (Pi.π (tests I) w) =
    0 ≫ (A i).map (Pi.π (tests I) w)
  rw [zero_comp, Category.assoc, Category.assoc, ← Functor.map_comp]
  rw [show m ≫ Pi.π (tests (A := A) I) w =
    wordMap a w ≫ (wordFunctor A w).map f from Pi.lift_π _ _]
  have he := kernel.condition_assoc m (Pi.π (tests (A := A) I) (i :: w))
  rw [zero_comp] at he
  have he' : kernel.ι m ≫ (wordMap a (i :: w) ≫ (wordFunctor A (i :: w)).map f) = 0 := by
    simpa only [m, observe, Pi.lift_π] using he
  simp only [Functor.map_comp]
  change kernel.ι m ≫ ((a i ≫ (A i).map (wordMap a w)) ≫
    (A i).map ((wordFunctor A w).map f)) = 0 at he'
  simpa only [Category.assoc] using he'

end Words

private theorem slice_zero {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D]
    {L R : C ⥤ D} {l : D ⥤ C} [l.PreservesZeroMorphisms]
    {A : C ⥤ C} (eL : L ⋙ l ≅ 𝟭 C) (eR : R ⋙ l ≅ A)
    {K F Q : C} (κ : K ⟶ F) (b : L.obj F ⟶ R.obj F) (q : F ⟶ Q)
    (h : κ ≫ (eL.inv.app F ≫ l.map b ≫ eR.hom.app F) ≫ A.map q = 0) :
    l.map (L.map κ ≫ b ≫ R.map q) = l.map 0 := by
  apply (cancel_mono (eR.hom.app Q)).mp
  apply (cancel_epi (eL.inv.app K)).mp
  have hL : κ ≫ eL.inv.app F = eL.inv.app K ≫ l.map (L.map κ) := eL.inv.naturality κ
  have hR : l.map (R.map q) ≫ eR.hom.app Q = eR.hom.app F ≫ A.map q := eR.hom.naturality q
  simp only [Category.assoc] at h
  simp only [Functor.map_comp, Category.assoc, hR, ← reassoc_of% hL,
    h, Functor.map_zero, zero_comp, comp_zero]

private def descendTheta {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] [HasCokernels C]
    (L R : C ⥤ D) [L.PreservesZeroMorphisms] [R.PreservesZeroMorphisms]
    [PreservesColimits L] [PreservesColimits R]
    {K F : C} (κ : K ⟶ F) (b : L.obj F ≅ R.obj F)
    (h : L.map κ ≫ b.hom ≫ R.map (cokernel.π κ) = 0)
    (h' : R.map κ ≫ b.inv ≫ L.map (cokernel.π κ) = 0) :
    { e : L.obj (cokernel κ) ≅ R.obj (cokernel κ) //
      L.map (cokernel.π κ) ≫ e.hom = b.hom ≫ R.map (cokernel.π κ) } := by
  let q := cokernel.π κ
  let l := isColimitOfHasCokernelOfPreservesColimit L κ
  let r := isColimitOfHasCokernelOfPreservesColimit R κ
  obtain ⟨f, hf⟩ := CokernelCofork.IsColimit.desc' l (b.hom ≫ R.map q) h
  obtain ⟨g, hg⟩ := CokernelCofork.IsColimit.desc' r (b.inv ≫ L.map q) h'
  change L.map q ≫ f = _ at hf
  change R.map q ≫ g = _ at hg
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · apply (cancel_epi (L.map q)).mp
    rw [← Category.assoc, hf, Category.assoc, hg, Iso.hom_inv_id_assoc, Category.comp_id]
  · apply (cancel_epi (R.map q)).mp
    rw [← Category.assoc, hg, Category.assoc, hf, Iso.inv_hom_id_assoc, Category.comp_id]

set_option maxHeartbeats 700000 in
private theorem boundedQuotients (I : Sh k (TopCat.of X)) :
    ∃ P : Sh k (TopCat.of X), ∀ (F : EquivariantSheaf k G X) (f : F.sheaf ⟶ I),
      ∃ (Q : EquivariantSheaf k G X) (q : F ⟶ Q) (j : Q.sheaf ⟶ P) (p : Q.sheaf ⟶ I),
        Mono j ∧ U.map q ≫ p = f := by
  let A := normalized (k := k) (G := G) (X := X)
  letI (i : G ⊕ G) : PreservesLimits (A i) := normalized_limits i
  letI (i : G ⊕ G) : (A i).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_preserves_terminal_object
  refine ⟨∏ᶜ tests (A := A) I, ?_⟩
  intro F f
  let a := normalizedMap F
  let m := observe a f
  let κ := kernel.ι m
  let q := Abelian.coimage.π m
  let j := Abelian.factorThruCoimage m
  letI hMono : Mono j := inferInstanceAs (Mono (Abelian.factorThruCoimage m))
  have hj : q ≫ j = m := Abelian.coimage.fac m
  have hz (i : G ⊕ G) : κ ≫ a i ≫ (A i).map q = 0 := by
    apply (cancel_mono ((A i).map j)).mp
    rw [zero_comp, Category.assoc, Category.assoc, ← Functor.map_comp, hj]
    exact kernel_observe a f i
  let L := S (k := k) (G := G) (X := X)
  let R := T (k := k) (G := G) (X := X)
  have hl : L.map κ ≫ F.theta.hom ≫ R.map q = 0 := by
    refine detectPullback (sourceSlice (X := X)) ?_ (fun g => ?_)
    · rintro ⟨g, x⟩
      exact ⟨g, g⁻¹ • x, by change (g, g • (g⁻¹ • x)) = (g, x); simp⟩
    · exact slice_zero (sourceSliceS g) (sourceSliceT g) κ F.theta.hom q
        (hz (.inl g))
  have hr : R.map κ ≫ F.theta.inv ≫ L.map q = 0 := by
    refine detectPullback (targetSlice (X := X)) ?_ (fun g => ?_)
    · rintro ⟨g, x⟩
      exact ⟨g, x, rfl⟩
    · exact slice_zero (targetSliceT g) (targetSliceS g) κ F.theta.inv q
        (hz (.inr g))
  obtain ⟨e, he⟩ := descendTheta L R κ F.theta hl hr
  let Q := dataOfEpi F e q he
  refine ⟨Q, homMk q he, j, j ≫ Pi.π (tests (A := A) I) [], hMono, ?_⟩
  change q ≫ j ≫ Pi.π (tests (A := A) I) [] = f
  rw [← Category.assoc, hj]
  change Pi.lift (fun w => wordMap a w ≫ (wordFunctor A w).map f) ≫ Pi.π (tests (A := A) I) [] = f
  rw [Pi.lift_π]
  change 𝟙 _ ≫ f = f
  exact Category.id_comp f

set_option maxHeartbeats 700000 in
private theorem liftColimits {J : Type u} [Category.{u} J]
    (K : J ⥤ EquivariantSheaf k G X) :
    ∃ d : Cocone K, Nonempty (IsColimit d) ∧
      (U (k := k) (G := G) (X := X)).mapCocone d = colimit.cocone (K ⋙ U) := by
  let L := S (k := k) (G := G) (X := X)
  let R := T (k := k) (G := G) (X := X)
  let V := U (k := k) (G := G) (X := X)
  let c := colimit.cocone (K ⋙ V)
  let hc := colimit.isColimit (K ⋙ V)
  let α : (K ⋙ V) ⋙ L ≅ (K ⋙ V) ⋙ R :=
    NatIso.ofComponents (fun i => (theta (K.obj i))) (fun f => square (K.map f))
  let hl := isColimitOfPreserves L hc
  let hr := isColimitOfPreserves R hc
  let b := IsColimit.coconePointsIsoOfNatIso hl hr α
  have comm (i : J) : L.map (c.ι.app i) ≫ b.hom =
      (theta (K.obj i)).hom ≫ R.map (c.ι.app i) :=
    IsColimit.comp_coconePointsIsoOfNatIso_hom hl hr α i
  let Q := dataOfCocone K.obj b c.ι.app comm (fun l _ _ _ eqs =>
    (isColimitOfPreserves (pb k l) hc).hom_ext eqs)
  let d : Cocone K :=
    { pt := Q
      ι :=
        { app := fun i => homMk (c.ι.app i) (comm i)
          naturality := by
            intro i j f
            apply V.map_injective
            change (K ⋙ V).map f ≫ c.ι.app j = c.ι.app i ≫ 𝟙 _
            simpa only [Category.comp_id] using c.w f } }
  have mapd : V.mapCocone d = c := rfl
  have hd : IsColimit d :=
    { desc := fun s => homMk (hc.desc (V.mapCocone s)) (by
        apply hl.hom_ext
        intro i
        change L.map (c.ι.app i) ≫ (L.map (hc.desc (V.mapCocone s)) ≫ (theta s.pt).hom) =
          L.map (c.ι.app i) ≫ (b.hom ≫ R.map (hc.desc (V.mapCocone s)))
        have hi : c.ι.app i ≫ hc.desc (V.mapCocone s) = V.map (s.ι.app i) := hc.fac _ i
        calc
          L.map (c.ι.app i) ≫ L.map (hc.desc (V.mapCocone s)) ≫ (theta s.pt).hom =
              L.map (V.map (s.ι.app i)) ≫ (theta s.pt).hom := by
            rw [← L.map_comp_assoc (c.ι.app i) (hc.desc (V.mapCocone s)), hi]
          _ = (theta (K.obj i)).hom ≫ R.map (V.map (s.ι.app i)) := square (s.ι.app i)
          _ = L.map (c.ι.app i) ≫ b.hom ≫ R.map (hc.desc (V.mapCocone s)) := by
            rw [← Category.assoc, comm i, Category.assoc,
              ← R.map_comp (c.ι.app i) (hc.desc (V.mapCocone s)), hi])
      fac := fun s i => V.map_injective (hc.fac (V.mapCocone s) i)
      uniq := fun s m hm => V.map_injective (hc.uniq (V.mapCocone s) (V.map m)
        (fun i => congrArg (fun t => V.map t) (hm i))) }
  exact ⟨d, ⟨hd⟩, mapd⟩

private theorem forget_colimits :
    ∃ _ : HasColimits (EquivariantSheaf k G X),
      PreservesColimits (U (k := k) (G := G) (X := X)) := by
  refine ⟨⟨fun J _ => ⟨fun K => ?_⟩⟩, ⟨fun {J} _ => ⟨fun {K} => ?_⟩⟩⟩
  · obtain ⟨d, ⟨hd⟩, _⟩ := liftColimits K
    exact ⟨⟨d, hd⟩⟩
  · obtain ⟨d, ⟨hd⟩, he⟩ := liftColimits K
    apply preservesColimit_of_preserves_colimit_cocone hd
    rw [he]
    exact colimit.isColimit _

set_option maxHeartbeats 700000 in
private theorem forget_monos : (U (k := k) (G := G) (X := X)).PreservesMonomorphisms := by
  constructor
  intro F H f hf
  let V := U (k := k) (G := G) (X := X)
  let L := S (k := k) (G := G) (X := X)
  let R := T (k := k) (G := G) (X := X)
  let g : F.sheaf ⟶ H.sheaf := V.map f
  let κ := kernel.ι g
  letI : Mono κ := inferInstanceAs (Mono (kernel.ι g))
  have hs : L.map g ≫ (theta H).hom = (theta F).hom ≫ R.map g := square f
  have ht : R.map g ≫ (theta H).inv = (theta F).inv ≫ L.map g := by
    apply (cancel_mono (theta H).hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hs, Iso.inv_hom_id_assoc]
  have h : (L.map κ ≫ (theta F).hom) ≫ R.map g = 0 := by
    rw [Category.assoc, ← hs, ← Functor.map_comp_assoc]
    change L.map (kernel.ι g ≫ g) ≫ _ = 0
    rw [kernel.condition, Functor.map_zero, zero_comp]
  have h' : (R.map κ ≫ (theta F).inv) ≫ L.map g = 0 := by
    rw [Category.assoc, ← ht, ← Functor.map_comp_assoc]
    change R.map (kernel.ι g ≫ g) ≫ _ = 0
    rw [kernel.condition, Functor.map_zero, zero_comp]
  obtain ⟨a, ha⟩ := KernelFork.IsLimit.lift' (isLimitOfHasKernelOfPreservesLimit R g) _ h
  obtain ⟨b, hb⟩ := KernelFork.IsLimit.lift' (isLimitOfHasKernelOfPreservesLimit L g) _ h'
  change a ≫ R.map κ = _ at ha
  change b ≫ L.map κ = _ at hb
  let e : L.obj (kernel g) ≅ R.obj (kernel g) :=
    { hom := a
      inv := b
      hom_inv_id := (cancel_mono (L.map κ)).mp (by
        rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc,
          Iso.hom_inv_id, Category.comp_id, Category.id_comp])
      inv_hom_id := (cancel_mono (R.map κ)).mp (by
        rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc,
          Iso.inv_hom_id, Category.comp_id, Category.id_comp]) }
  have comm : L.map κ ≫ (theta F).hom = e.hom ≫ R.map κ := ha.symm
  let Q := dataOfMono F e κ comm
  let m : Q ⟶ F := homMk κ comm
  let z : Q ⟶ F := homMk 0 (by
    change L.map (0 : kernel g ⟶ F.sheaf) ≫ (theta F).hom = e.hom ≫ R.map 0
    rw [L.map_zero, R.map_zero, zero_comp, comp_zero])
  have he : m ≫ f = z ≫ f := by
    apply V.map_injective
    change kernel.ι g ≫ g = 0 ≫ g
    rw [kernel.condition, zero_comp]
  apply Abelian.mono_of_kernel_ι_eq_zero
  exact congrArg (fun t => V.map t) ((cancel_mono f).mp he)

private def DescentData (H : Sh k (TopCat.of X)) :=
  { b : (S (k := k) (G := G) (X := X)).obj H ≅ (T (k := k) (G := G) (X := X)).obj H //
    face₀ (G := G) (X := X) b.hom ≫ face₂ (G := G) (X := X) b.hom = face₁ (G := G) (X := X) b.hom ∧
      atUnit (G := G) (X := X) b.hom = 𝟙 _ }

private def ofDescentData {H : Sh k (TopCat.of X)}
    (b : DescentData (G := G) H) : EquivariantSheaf k G X :=
  ⟨H, b.val, b.property.1, b.property.2⟩

set_option maxHeartbeats 700000 in
private theorem forget_solutionSet :
    SolutionSetCondition.{u} (U (k := k) (G := G) (X := X)).op := by
  let L := S (k := k) (G := G) (X := X)
  let R := T (k := k) (G := G) (X := X)
  let V := U (k := k) (G := G) (X := X)
  intro I
  obtain ⟨P, hP⟩ := boundedQuotients (G := G) I.unop
  let s : Subobject P ≃ Shrink.{u} (Subobject P) := equivShrink _
  let rep (i : Shrink.{u} (Subobject P)) : Sh k (TopCat.of X) := (s.symm i : Subobject P)
  let ι := Σ i : Shrink.{u} (Subobject P), DescentData (G := G) (rep i) × (rep i ⟶ I.unop)
  let B (i : ι) : (EquivariantSheaf k G X)ᵒᵖ := Opposite.op (ofDescentData i.2.1)
  let p (i : ι) : I ⟶ V.op.obj (B i) := i.2.2.op
  refine ⟨ι, B, p, ?_⟩
  intro F f
  obtain ⟨Q, q, j, t, hj, hq⟩ := hP F.unop f.unop
  let i := s (Subobject.mk j)
  let e : Q.sheaf ≅ rep i := Subobject.isoOfMkEq j (s.symm i) (s.symm_apply_apply _).symm
  let b := (L.mapIso e).symm ≪≫ (theta Q) ≪≫ R.mapIso e
  have hc : L.map e.hom ≫ b.hom = (theta Q).hom ≫ R.map e.hom := by
    change L.map e.hom ≫ L.map e.inv ≫ (theta Q).hom ≫ R.map e.hom = _
    rw [← L.map_comp_assoc, e.hom_inv_id, L.map_id, Category.id_comp]
  let Q' := dataOfEpi Q b e.hom hc
  let j' : ι := ⟨i, ⟨b, Q'.cocycle, Q'.unit⟩, e.inv ≫ t⟩
  let r : Q ⟶ (B j').unop := homMk e.hom hc
  refine ⟨j', (q ≫ r).op, Quiver.Hom.unop_inj ?_⟩
  change (V.map q ≫ e.hom) ≫ e.inv ≫ t = f.unop
  rw [Category.assoc, e.hom_inv_id_assoc, hq]

private theorem forget_adjoint : (U (k := k) (G := G) (X := X)).IsLeftAdjoint := by
  let V := U (k := k) (G := G) (X := X)
  obtain ⟨hc, hp⟩ := forget_colimits (k := k) (G := G) (X := X)
  letI := hc
  letI := hp
  letI := preservesLimits_op V
  letI : V.op.IsRightAdjoint :=
    isRightAdjoint_of_preservesLimits_of_solutionSetCondition V.op forget_solutionSet
  exact (Adjunction.ofIsRightAdjoint V.op).unop.isLeftAdjoint

end Mo320659

theorem OMA.solution : type_of% @OMA.S_mo_320659.main := by
  intro k G X _ _ _ _ _ _ _
  letI := Mo320659.forget_monos (k := k) (G := G) (X := X)
  letI := Mo320659.forget_adjoint (k := k) (G := G) (X := X)
  exact EnoughInjectives.of_adjunction (Adjunction.ofIsLeftAdjoint Mo320659.U)
