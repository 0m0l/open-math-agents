import OMAStatements.S_mo_360130

/- Crux: For every universe u, let k be ULift of ZMod 2, A be ULift of
ZMod 3, X be Spec k, and Ω be an algebraic closure of k. For each positive
integer n let Yₙ be the spectrum of the degree n extension of k, as an
object of the small étale site of X. Let F be the sheafification of the
presheaf sending V to the free A-module on the disjoint union, over all
positive integers n, of the sets of X-morphisms V ⟶ Yₙ. For every étale
U ⟶ X and every X-morphism l : Spec Ω ⟶ U, there is a positive integer d
such that precomposition by the d-th power of Frobenius fixes l and
induces a nonidentity endomorphism of the geometric stalk of F at
Spec Ω ⟶ X. -/

open AlgebraicGeometry CategoryTheory Opposite Limits
open OMA.S_mo_360130

universe u v

namespace OMA.Mo360130

section OrbitSheaf

variable {C : Type v} [Category.{u} C] {J : GrothendieckTopology C}
variable (A : Type u) [Ring A] (Y : ℕ → C)

private abbrev neighborhoodMaps (V : Cᵒᵖ) : Type u :=
  Σ n : ℕ, V.unop ⟶ Y n

private abbrev liftMaps (Φ : J.Point.{u}) : Type u :=
  Σ n : ℕ, Φ.fiber.obj (Y n)

private noncomputable def orbitPresheaf : Cᵒᵖ ⥤ ModuleCat.{u} A :=
  ({
    obj V := neighborhoodMaps Y V
    map f := ↾fun z ↦ ⟨z.1, f.unop ≫ z.2⟩
    map_id V := by
      apply ConcreteCategory.hom_ext
      rintro ⟨n, f⟩
      change (⟨n, 𝟙 _ ≫ f⟩ : neighborhoodMaps Y V) = ⟨n, f⟩
      rw [Category.id_comp]
    map_comp f g := by
      apply ConcreteCategory.hom_ext
      rintro ⟨n, h⟩
      change (⟨n, (f ≫ g).unop ≫ h⟩ : neighborhoodMaps Y _) = ⟨n, g.unop ≫ f.unop ≫ h⟩
      rw [unop_comp, Category.assoc]
  } : Cᵒᵖ ⥤ Type u) ⋙ ModuleCat.free A

private def orbitGermMap (Φ : J.Point.{u}) (V : C) (v : Φ.fiber.obj V) :
    neighborhoodMaps Y (op V) ⟶ liftMaps Y Φ :=
  ↾fun z ↦ ⟨z.1, Φ.fiber.map z.2 v⟩

private lemma orbitGermMap_compatible (Φ : J.Point.{u}) ⦃V W : C⦄
    (f : V ⟶ W) (v : Φ.fiber.obj V) :
    (orbitPresheaf A Y).map f.op ≫ (ModuleCat.free A).map (orbitGermMap Y Φ V v) =
      (ModuleCat.free A).map (orbitGermMap Y Φ W (Φ.fiber.map f v)) := by
  change (ModuleCat.free A).map _ ≫ (ModuleCat.free A).map _ =
    (ModuleCat.free A).map _
  rw [← Functor.map_comp]
  congr 1
  apply ConcreteCategory.hom_ext
  rintro ⟨n, g⟩
  change (⟨n, Φ.fiber.map (f ≫ g) v⟩ : liftMaps Y Φ) =
    ⟨n, Φ.fiber.map g (Φ.fiber.map f v)⟩
  rw [Functor.map_comp_apply]

private noncomputable def orbitToFree (Φ : J.Point.{u}) :
    Φ.presheafFiber.obj (orbitPresheaf A Y) ⟶ (ModuleCat.free A).obj (liftMaps Y Φ) :=
  Φ.presheafFiberDesc
    (fun V v ↦ (ModuleCat.free A).map (orbitGermMap Y Φ V v))
    (orbitGermMap_compatible A Y Φ)

-- Represent a lifted basis vector by the identity section at its destination.
private noncomputable def orbitFromFree (Φ : J.Point.{u}) :
    (ModuleCat.free A).obj (liftMaps Y Φ) ⟶ Φ.presheafFiber.obj (orbitPresheaf A Y) :=
  ModuleCat.freeDesc (↾fun z : liftMaps Y Φ ↦
    Φ.toPresheafFiber (Y z.1) z.2 (orbitPresheaf A Y)
      (ModuleCat.freeMk (⟨z.1, 𝟙 (Y z.1)⟩ : neighborhoodMaps Y (op (Y z.1)))))

private lemma orbitToFree_apply (Φ : J.Point.{u}) (V : C) (v : Φ.fiber.obj V)
    (n : ℕ) (g : V ⟶ Y n) :
    orbitToFree A Y Φ
      (Φ.toPresheafFiber V v (orbitPresheaf A Y)
        (ModuleCat.freeMk (⟨n, g⟩ : neighborhoodMaps Y (op V)))) =
      ModuleCat.freeMk (⟨n, Φ.fiber.map g v⟩ : liftMaps Y Φ) := by
  have h := Φ.toPresheafFiber_presheafFiberDesc (P := orbitPresheaf A Y)
    (fun W w ↦ (ModuleCat.free A).map (orbitGermMap Y Φ W w))
    (orbitGermMap_compatible A Y Φ) V v
  let z : neighborhoodMaps Y (op V) := ⟨n, g⟩
  have h' : orbitToFree A Y Φ (Φ.toPresheafFiber V v (orbitPresheaf A Y)
      (ModuleCat.freeMk z)) = (ModuleCat.free A).map (orbitGermMap Y Φ V v)
        (ModuleCat.freeMk z) :=
    ConcreteCategory.congr_hom h (ModuleCat.freeMk z)
  exact h'.trans (ModuleCat.free_map_apply (orbitGermMap Y Φ V v) z)

private lemma orbitFromFree_apply (Φ : J.Point.{u}) (n : ℕ) (v : Φ.fiber.obj (Y n)) :
    orbitFromFree A Y Φ (ModuleCat.freeMk (⟨n, v⟩ : liftMaps Y Φ)) =
      Φ.toPresheafFiber (Y n) v (orbitPresheaf A Y)
        (ModuleCat.freeMk (⟨n, 𝟙 (Y n)⟩ : neighborhoodMaps Y (op (Y n)))) :=
  ModuleCat.freeDesc_apply _ _

private noncomputable def orbitFiberIso (Φ : J.Point.{u}) :
    Φ.presheafFiber.obj (orbitPresheaf A Y) ≅ (ModuleCat.free A).obj (liftMaps Y Φ) where
  hom := orbitToFree A Y Φ
  inv := orbitFromFree A Y Φ
  hom_inv_id := by
    apply Φ.presheafFiber_hom_ext
    intro V v
    rw [Category.comp_id, ← Category.assoc]
    apply ModuleCat.free_hom_ext
    rintro ⟨n, g⟩
    change orbitFromFree A Y Φ
      (orbitToFree A Y Φ (Φ.toPresheafFiber V v (orbitPresheaf A Y) (ModuleCat.freeMk ⟨n, g⟩))) =
      Φ.toPresheafFiber V v (orbitPresheaf A Y) (ModuleCat.freeMk ⟨n, g⟩)
    rw [orbitToFree_apply, orbitFromFree_apply]
    have h := Φ.toPresheafFiber_w_apply g v (orbitPresheaf A Y)
      (ModuleCat.freeMk (⟨n, 𝟙 (Y n)⟩ : neighborhoodMaps Y (op (Y n))))
    rw [← h]
    congr 1
    change (ModuleCat.free A).map _ (ModuleCat.freeMk _) = _
    rw [ModuleCat.free_map_apply]
    congr 1
    change (⟨n, g ≫ 𝟙 _⟩ : neighborhoodMaps Y (op V)) = ⟨n, g⟩
    rw [Category.comp_id]
  inv_hom_id := by
    apply ModuleCat.free_hom_ext
    rintro ⟨n, v⟩
    change orbitToFree A Y Φ (orbitFromFree A Y Φ (ModuleCat.freeMk ⟨n, v⟩)) =
      ModuleCat.freeMk ⟨n, v⟩
    rw [orbitFromFree_apply, orbitToFree_apply, Φ.fiber.map_id, types_id_apply]

private lemma orbitFiber_natural {Φ Ψ : J.Point.{u}} (s : Ψ ⟶ Φ) :
    s.presheafFiber.app (orbitPresheaf A Y) ≫ (orbitFiberIso A Y Ψ).hom =
      (orbitFiberIso A Y Φ).hom ≫
        (ModuleCat.free A).map (↾fun z : liftMaps Y Φ ↦ ⟨z.1, s.hom.app _ z.2⟩) := by
  apply Φ.presheafFiber_hom_ext
  intro V v
  simp only [← Category.assoc, GrothendieckTopology.Point.Hom.presheafFiber_app,
    GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc]
  apply ModuleCat.free_hom_ext
  rintro ⟨n, g⟩
  change orbitToFree A Y Ψ
      (Ψ.toPresheafFiber V (s.hom.app V v) (orbitPresheaf A Y) (ModuleCat.freeMk ⟨n, g⟩)) =
    (ModuleCat.free A).map (↾fun z : liftMaps Y Φ ↦ ⟨z.1, s.hom.app (Y z.1) z.2⟩)
      (orbitToFree A Y Φ (Φ.toPresheafFiber V v (orbitPresheaf A Y) (ModuleCat.freeMk ⟨n, g⟩)))
  rw [orbitToFree_apply, orbitToFree_apply, ModuleCat.free_map_apply]
  exact congrArg (fun z ↦ ModuleCat.freeMk (R := A) (⟨n, z⟩ : liftMaps Y Ψ))
    (NatTrans.naturality_apply s.hom g v).symm

variable [HasWeakSheafify J (ModuleCat.{u} A)]

private noncomputable def orbitSheaf : Sheaf J (ModuleCat.{u} A) :=
  (presheafToSheaf J (ModuleCat.{u} A)).obj (orbitPresheaf A Y)

private noncomputable def orbitSheafFiberIso (Φ : J.Point.{u}) :
    Φ.sheafFiber.obj (orbitSheaf (J := J) A Y) ≅ (ModuleCat.free A).obj (liftMaps Y Φ) :=
  (asIso (Φ.presheafFiber.map (toSheafify J (orbitPresheaf A Y)))).symm ≪≫ orbitFiberIso A Y Φ

private lemma orbitSheafFiber_natural {Φ Ψ : J.Point.{u}} (s : Ψ ⟶ Φ) :
    s.sheafFiber.app (orbitSheaf (J := J) A Y) ≫ (orbitSheafFiberIso A Y Ψ).hom =
      (orbitSheafFiberIso A Y Φ).hom ≫
        (ModuleCat.free A).map (↾fun z : liftMaps Y Φ ↦ ⟨z.1, s.hom.app _ z.2⟩) := by
  let η := toSheafify J (orbitPresheaf A Y)
  let a := asIso (Φ.presheafFiber.map (toSheafify J (orbitPresheaf A Y)))
  let b := asIso (Ψ.presheafFiber.map (toSheafify J (orbitPresheaf A Y)))
  let f := s.presheafFiber.app (sheafify J (orbitPresheaf A Y))
  let g := s.presheafFiber.app (orbitPresheaf A Y)
  have h : a.hom ≫ f = g ≫ b.hom := s.presheafFiber.naturality η
  apply (cancel_epi a.hom).mp
  change a.hom ≫ f ≫ b.inv ≫ (orbitFiberIso A Y Ψ).hom =
    a.hom ≫ (a.inv ≫ (orbitFiberIso A Y Φ).hom) ≫ (ModuleCat.free A).map _
  calc
    a.hom ≫ f ≫ b.inv ≫ (orbitFiberIso A Y Ψ).hom = g ≫ (orbitFiberIso A Y Ψ).hom := by
      rw [← Category.assoc a.hom f, h, Category.assoc, Iso.hom_inv_id_assoc]
    _ = (orbitFiberIso A Y Φ).hom ≫ (ModuleCat.free A).map _ := orbitFiber_natural A Y s
    _ = _ := by rw [← Category.assoc, Iso.hom_inv_id_assoc]

private lemma orbitStalk_isIso {Φ Ψ : J.Point.{u}} (s : Ψ ⟶ Φ)
    (h : ∀ n, Function.Bijective (s.hom.app (Y n))) :
    IsIso (s.sheafFiber.app (orbitSheaf (J := J) A Y)) := by
  let f : liftMaps Y Φ ⟶ liftMaps Y Ψ :=
    ↾fun z ↦ ⟨z.1, s.hom.app _ z.2⟩
  haveI : IsIso f := by
    rw [isIso_iff_bijective]
    exact (Equiv.sigmaCongrRight (fun n ↦ Equiv.ofBijective _ (h n))).bijective
  haveI : IsIso
      (s.sheafFiber.app (orbitSheaf (J := J) A Y) ≫ (orbitSheafFiberIso A Y Ψ).hom) := by
    rw [orbitSheafFiber_natural]
    change IsIso ((orbitSheafFiberIso A Y Φ).hom ≫ (ModuleCat.free A).map f)
    infer_instance
  exact IsIso.of_isIso_comp_right _ (orbitSheafFiberIso A Y Ψ).hom

private lemma orbitStalk_ne_id [Nontrivial A] {Φ : J.Point.{u}} (s : Φ ⟶ Φ)
    (n : ℕ) (v : Φ.fiber.obj (Y n)) (hv : s.hom.app (Y n) v ≠ v) :
    s.sheafFiber.app (orbitSheaf (J := J) A Y) ≠ 𝟙 _ := by
  intro h
  have h' := orbitSheafFiber_natural A Y s
  rw [h, Category.id_comp] at h'
  have hf := (cancel_epi (orbitSheafFiberIso A Y Φ).hom).mp
    ((Category.comp_id _).trans h')
  let z : liftMaps Y Φ := ⟨n, v⟩
  let f : liftMaps Y Φ ⟶ liftMaps Y Φ := ↾fun w ↦ ⟨w.1, s.hom.app _ w.2⟩
  have hc : ModuleCat.freeMk (R := A) z =
      (ModuleCat.free A).map f (ModuleCat.freeMk z) :=
    ConcreteCategory.congr_hom hf (ModuleCat.freeMk z)
  have hm := hc.trans (ModuleCat.free_map_apply (R := A) f z)
  have he : (⟨n, v⟩ : liftMaps Y Φ) = ⟨n, s.hom.app (Y n) v⟩ :=
    Finsupp.single_left_injective (one_ne_zero (α := A)) hm
  exact hv ((Sigma.mk.inj_iff.mp he).2.eq).symm

end OrbitSheaf

private noncomputable def includeLift {X : Scheme.{u}} {K : Type u} [Field K] [IsSepClosed K]
    {x : Spec (CommRingCat.of K) ⟶ X} {U : X.Etale}
    (l : (Scheme.pointSmallEtale x).fiber.obj U) (W : U.left.Etale)
    (w : (Scheme.pointSmallEtale l.left).fiber.obj W) :
    (Scheme.pointSmallEtale x).fiber.obj ((etalePostcompose U).obj W) :=
  Over.homMk w.left (by
    change w.left ≫ (W.hom ≫ U.hom) = x
    have hw : w.left ≫ W.hom = l.left := Over.w w
    have hl : l.left ≫ U.hom = x := Over.w l
    exact (Category.assoc w.left W.hom U.hom).symm.trans
      ((congrArg (fun g ↦ g ≫ U.hom) hw).trans hl))

private lemma includeLift_map {X : Scheme.{u}} {K : Type u} [Field K] [IsSepClosed K]
    {x : Spec (CommRingCat.of K) ⟶ X} {U : X.Etale}
    (l : (Scheme.pointSmallEtale x).fiber.obj U) {V W : U.left.Etale}
    (f : V ⟶ W) (v : (Scheme.pointSmallEtale l.left).fiber.obj V) :
    (Scheme.pointSmallEtale x).fiber.map ((etalePostcompose U).map f) (includeLift l V v) =
      includeLift l W ((Scheme.pointSmallEtale l.left).fiber.map f v) := by
  apply Over.OverMorphism.ext
  rfl

private lemma trivialized_stalk_fixed {X : Scheme.{u}} {A K : Type u} [Ring A] [Field K]
    [IsSepClosed K] {x : Spec (CommRingCat.of K) ⟶ X}
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u} A)) (U : X.Etale)
    (l : (Scheme.pointSmallEtale x).fiber.obj U) (M : ModuleCat.{u} A)
    (e : (etalePostcompose U).op ⋙ F.obj ≅
      ((constantSheaf U.left.smallEtaleTopology (ModuleCat.{u} A)).obj M).obj)
    (s : Scheme.pointSmallEtale x ⟶ Scheme.pointSmallEtale x) (hs : s.hom.app U l = l) :
    s.sheafFiber.app F = 𝟙 _ := by
  let Φ := Scheme.pointSmallEtale x
  let Ψ := Scheme.pointSmallEtale l.left
  let B := etalePostcompose U
  let Q := B.op ⋙ F.obj
  let P := (Functor.const U.left.Etaleᵒᵖ).obj M
  let η₀ : P ⟶ ((constantSheaf U.left.smallEtaleTopology (ModuleCat.{u} A)).obj M).obj :=
    toSheafify U.left.smallEtaleTopology P
  letI : Presheaf.IsLocallySurjective U.left.smallEtaleTopology η₀ := by
    exact (U.left.smallEtaleTopology.W_toSheafify P).isLocallySurjective
  let η : P ⟶ Q := η₀ ≫ e.inv
  letI : Presheaf.IsLocallySurjective U.left.smallEtaleTopology η :=
    Presheaf.isLocallySurjective_comp _ η₀ e.inv
  let U₀ : U.left.Etale := Scheme.Etale.mk (𝟙 U.left)
  let j : U ⟶ B.obj U₀ := MorphismProperty.Over.homMk (𝟙 U.left) (by
    change 𝟙 _ ≫ (𝟙 _ ≫ U.hom) = U.hom
    simp)
  -- Refine each germ over U, then lift it locally to a section of the constant presheaf.
  have surj : Function.Surjective (Φ.toPresheafFiber (B.obj U₀) (Φ.fiber.map j l) F.obj) := by
    intro p
    obtain ⟨V, v, z, rfl⟩ := Φ.toPresheafFiber_jointly_surjective p
    let W : U.left.Etale := Scheme.Etale.mk (pullback.snd V.hom U.hom)
    let q : B.obj W ⟶ V := MorphismProperty.Over.homMk (pullback.fst V.hom U.hom)
      (pullback.condition)
    let w : Ψ.fiber.obj W := Over.homMk
      (pullback.lift v.left l.left (by
        exact (show v.left ≫ V.hom = x from Over.w v).trans
          (show l.left ≫ U.hom = x from Over.w l).symm))
      (pullback.lift_snd ..)
    have hw : Φ.fiber.map q (includeLift l W w) = v := by
      apply Over.OverMorphism.ext
      exact pullback.lift_fst ..
    let a : Q.obj (op W) := F.obj.map q.op z
    obtain ⟨T, f, ⟨m, hm⟩, t, ht⟩ := Ψ.jointly_surjective (Presheaf.imageSieve η a)
      (Presheaf.imageSieve_mem U.left.smallEtaleTopology η a) w
    let g : T ⟶ U₀ := MorphismProperty.Over.homMk T.hom (by exact Category.comp_id T.hom)
    have hg : Φ.fiber.map (B.map g) (includeLift l T t) = Φ.fiber.map j l := by
      apply Over.OverMorphism.ext
      change t.left ≫ T.hom = l.left ≫ 𝟙 _
      rw [Category.comp_id]
      exact Over.w t
    have hf : Φ.fiber.map (B.map f) (includeLift l T t) = includeLift l W w := by
      exact (includeLift_map l f t).trans (congrArg (includeLift l W) ht)
    refine ⟨η.app (op U₀) m, ?_⟩
    calc
      _ = Φ.toPresheafFiber (B.obj T) (includeLift l T t) F.obj
          (F.obj.map (B.map g).op (η.app (op U₀) m)) := by
            rw [Φ.toPresheafFiber_w_apply, hg]
      _ = Φ.toPresheafFiber (B.obj T) (includeLift l T t) F.obj (η.app (op T) m) := by
            congr 1
            exact (NatTrans.naturality_apply η g.op m).symm
      _ = Φ.toPresheafFiber (B.obj T) (includeLift l T t) F.obj
          (F.obj.map (B.map f).op (F.obj.map q.op z)) := by rw [hm]; rfl
      _ = Φ.toPresheafFiber V v F.obj z := by
            rw [Φ.toPresheafFiber_w_apply, hf, Φ.toPresheafFiber_w_apply, hw]
  have hfixed : s.hom.app (B.obj U₀) (Φ.fiber.map j l) = Φ.fiber.map j l := by
    rw [NatTrans.naturality_apply, hs]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨m, rfl⟩ := surj z
  have heq := Φ.toPresheafFiber_presheafFiberDesc
    (fun W w ↦ Φ.toPresheafFiber W (s.hom.app W w) F.obj)
    (by
      intro V W f w
      rw [Φ.toPresheafFiber_w, ← NatTrans.naturality_apply]) (B.obj U₀) (Φ.fiber.map j l)
  change s.presheafFiber.app F.obj (Φ.toPresheafFiber (B.obj U₀) (Φ.fiber.map j l) F.obj m) = _
  rw [← ModuleCat.comp_apply]
  change (Φ.toPresheafFiber (B.obj U₀) (Φ.fiber.map j l) F.obj ≫ _) m = _
  rw [GrothendieckTopology.Point.Hom.presheafFiber_app, heq, hfixed]
  rfl

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private abbrev Base := ULift.{u} (ZMod 2)
private abbrev Coeff := ULift.{u} (ZMod 3)
private abbrev Closure := AlgebraicClosure Base.{u}
private abbrev Ext (n : ℕ) := ULift.{u} (GaloisField 2 (n + 1))
private noncomputable abbrev X := Spec (CommRingCat.of Base.{u})

private lemma base_ringHom_unique {R : Type u} [CommRing R] (a b : Base.{u} →+* R) :
    a = b := by
  ext x
  exact DFunLike.congr_fun
    (RingHom.ext_zmod (a.comp ULift.ringEquiv.symm.toRingHom)
      (b.comp ULift.ringEquiv.symm.toRingHom)) x.down

private lemma base_spec_hom_unique {R : CommRingCat.{u}} (a b : Spec R ⟶ X.{u}) :
    a = b := by
  obtain ⟨a, rfl⟩ := Scheme.Spec.map_surjective a
  obtain ⟨b, rfl⟩ := Scheme.Spec.map_surjective b
  exact congrArg Scheme.Spec.map (Quiver.Hom.unop_inj (CommRingCat.hom_ext (base_ringHom_unique a.unop.hom b.unop.hom)))

noncomputable local instance (n : ℕ) : Algebra Base.{u} (Ext.{u} n) := ULift.algebra' (ZMod 2) (Ext.{u} n)

private lemma ext_etale (n : ℕ) :
    Etale (Spec.map (CommRingCat.ofHom (algebraMap Base.{u} (Ext.{u} n)))) := by
  refine (HasRingHomProperty.Spec_iff (P := @Etale)).2 ?_
  change (algebraMap Base.{u} (Ext.{u} n)).Etale
  rw [RingHom.etale_algebraMap]
  letI : Module.Finite Base.{u} (Ext.{u} n) := Module.Finite.of_finite
  exact ⟨.of_isSeparable _ _, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

private noncomputable def Y (n : ℕ) : X.{u}.Etale :=
  letI := ext_etale.{u} n
  Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap Base.{u} (Ext.{u} n))))

private noncomputable abbrev point {K : Type u} [Field K] [IsSepClosed K]
    (x : Spec (CommRingCat.of K) ⟶ X.{u}) := Scheme.pointSmallEtale x

private noncomputable def liftEquiv {K : Type u} [Field K] [IsSepClosed K]
    (x : Spec (CommRingCat.of K) ⟶ X.{u}) (n : ℕ) :
    (point x).fiber.obj (Y n) ≃ (Ext.{u} n →+* K) where
  toFun v := (Scheme.Spec.preimage v.left).unop.hom
  invFun a := Over.homMk (Spec.map (CommRingCat.ofHom a)) (base_spec_hom_unique _ _)
  left_inv v := by
    apply Over.OverMorphism.ext
    exact Scheme.Spec.map_preimage v.left
  right_inv a := by
    change (Scheme.Spec.preimage (Spec.map (CommRingCat.ofHom a))).unop.hom = a
    exact congrArg (fun f ↦ f.unop.hom) (Scheme.Spec.preimage_map (CommRingCat.ofHom a).op)

private noncomputable def endY (n : ℕ) (g : Ext.{u} n →+* Ext.{u} n) : Y n ⟶ Y n :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom g)) (base_spec_hom_unique _ _)

private lemma liftEquiv_map {K : Type u} [Field K] [IsSepClosed K]
    (x : Spec (CommRingCat.of K) ⟶ X.{u}) (n : ℕ) (g : Ext.{u} n →+* Ext.{u} n)
    (v : (point x).fiber.obj (Y n)) :
    liftEquiv x n ((point x).fiber.map (endY n g) v) = (liftEquiv x n v).comp g := by
  obtain ⟨a, rfl⟩ := (liftEquiv x n).symm.surjective v
  apply (liftEquiv x n).symm.injective
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom a) ≫ Spec.map (CommRingCat.ofHom g) =
    Spec.map (CommRingCat.ofHom (a.comp g))
  rw [← Spec.map_comp]
  rfl

private lemma finiteEmbeddings_transitive {E K : Type u} [Field E] [Finite E] [Field K]
    [Algebra (ZMod 2) E] (a b : E →+* K) : ∃ e : E ≃+* E, a.comp e.toRingHom = b := by
  letI : Algebra E K := a.toAlgebra
  letI : Algebra (ZMod 2) K := (a.comp (algebraMap (ZMod 2) E)).toAlgebra
  letI : IsScalarTower (ZMod 2) E K := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  let b' : E →ₐ[ZMod 2] K :=
    { b with
      commutes' := DFunLike.congr_fun (RingHom.ext_zmod
        (b.comp (algebraMap (ZMod 2) E)) (algebraMap (ZMod 2) K)) }
  let e := Normal.algHomEquivAut (ZMod 2) K E b'
  refine ⟨e.toRingEquiv, RingHom.ext fun z ↦ ?_⟩
  exact DFunLike.congr_fun ((Normal.algHomEquivAut (ZMod 2) K E).symm_apply_apply b') z

private noncomputable def someLift {K : Type u} [Field K] [IsSepClosed K]
    (x : Spec (CommRingCat.of K) ⟶ X.{u}) (n : ℕ) : (point x).fiber.obj (Y n) := by
  letI : Algebra Base.{u} K := (Scheme.Spec.preimage x).unop.hom.toAlgebra
  exact (liftEquiv x n).symm (IsSepClosed.lift (K := Base.{u}) (L := Ext.{u} n) (M := K)).toRingHom

private lemma fiberMap_bijective {K L : Type u} [Field K] [IsSepClosed K]
    [Field L] [IsSepClosed L] {x : Spec (CommRingCat.of K) ⟶ X.{u}}
    {t : Spec (CommRingCat.of L) ⟶ X.{u}} (s : point t ⟶ point x) (n : ℕ) :
    Function.Bijective (s.hom.app (Y n)) := by
  constructor
  · intro a b h
    obtain ⟨e, he⟩ := finiteEmbeddings_transitive (liftEquiv x n a) (liftEquiv x n b)
    have hb : (point x).fiber.map (endY n e.toRingHom) a = b :=
      (liftEquiv x n).injective ((liftEquiv_map x n _ a).trans he)
    have h' : (point t).fiber.map (endY n e.toRingHom) (s.hom.app _ a) = s.hom.app _ a := by
      rw [← NatTrans.naturality_apply, hb, h]
    have he' := congrArg (liftEquiv t n) h'
    rw [liftEquiv_map] at he'
    have heId : e.toRingHom = RingHom.id _ :=
      RingHom.ext fun z ↦ (liftEquiv t n (s.hom.app _ a)).injective (DFunLike.congr_fun he' z)
    apply (liftEquiv x n).injective
    rw [← he, heId, RingHom.comp_id]
  · intro b
    let a := someLift x n
    obtain ⟨e, he⟩ := finiteEmbeddings_transitive (liftEquiv t n (s.hom.app _ a)) (liftEquiv t n b)
    refine ⟨(point x).fiber.map (endY n e.toRingHom) a, ?_⟩
    rw [NatTrans.naturality_apply]
    exact (liftEquiv t n).injective ((liftEquiv_map t n _ _).trans he)

local instance : CharP Closure.{u} 2 := charP_of_injective_algebraMap' Base.{u} 2

private noncomputable def geom : Spec (CommRingCat.of Closure.{u}) ⟶ X.{u} :=
  Spec.map (CommRingCat.ofHom (algebraMap Base.{u} Closure.{u}))

private noncomputable def frobOver (d : ℕ) : Over.mk geom.{u} ⟶ Over.mk geom.{u} :=
  Over.homMk (Spec.map (CommRingCat.ofHom (iterateFrobenius Closure.{u} 2 d)))
    (base_spec_hom_unique _ _)

private noncomputable def geometricFrob (d : ℕ) : point geom.{u} ⟶ point geom.{u} where
  hom :=
    { app := fun _ ↦ ↾fun l ↦ frobOver d ≫ l
      naturality := by
        intro V W f
        ext l
        change (frobOver d ≫ l) ≫ (Scheme.Etale.forget X).map f =
          frobOver d ≫ l ≫ (Scheme.Etale.forget X).map f
        exact Category.assoc _ _ _ }

private lemma finiteRing_fixed {R : Type u} [CommRing R] [Finite R]
    (a : R →+* Closure.{u}) :
    ∃ d : ℕ, 0 < d ∧ (iterateFrobenius Closure.{u} 2 d).comp a = a := by
  let S := a.range
  letI : Finite S := Finite.of_surjective a.rangeRestrict a.rangeRestrict_surjective
  letI : Fintype S := Fintype.ofFinite S
  letI : ExpChar S 2 := S.subtype.expChar S.subtype_injective 2
  let d := (Fintype.card S).factorial
  have hinj : Function.Injective (frobenius S 2) := by
    intro x y h
    apply S.subtype_injective
    apply (frobenius Closure.{u} 2).injective
    simpa only [RingHom.map_frobenius] using congrArg S.subtype h
  have hf : (frobenius S 2)^[d] = id :=
    (Function.injective_iff_iterate_factorial_card_eq_id).mp hinj
  refine ⟨d, Nat.factorial_pos _, RingHom.ext fun z ↦ ?_⟩
  have hz := congrFun hf (a.rangeRestrict z)
  rw [← coe_iterateFrobenius] at hz
  change iterateFrobenius Closure.{u} 2 d (a z) = a z
  rw [← show S.subtype (a.rangeRestrict z) = a z from rfl, ← RingHom.map_iterateFrobenius]
  exact congrArg S.subtype hz

private lemma fixed_lift (U : X.{u}.Etale) (l : (point geom.{u}).fiber.obj U) :
    ∃ d : ℕ, 0 < d ∧ (geometricFrob d).hom.app U l = l := by
  let p : Spec (CommRingCat.of Closure.{u}) ⟶ U.left := l.left
  obtain ⟨R, j, hj, hr, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (X := U.left) (x := p default) (U := ⊤) trivial
  letI : IsOpenImmersion j := hj
  let l' := IsOpenImmersion.lift j p (by
    rintro _ ⟨x, rfl⟩
    have he : x = (default : Spec (CommRingCat.of Closure.{u})) := Subsingleton.elim _ _
    exact he.symm ▸ hr)
  have hfac : l' ≫ j = p := IsOpenImmersion.lift_fac j p _
  let φ := (Scheme.Spec.preimage (j ≫ U.hom)).unop
  have hφ : Etale (Spec.map φ) := by
    rw [show Spec.map φ = j ≫ U.hom from Scheme.Spec.map_preimage _]
    infer_instance
  have hφ' := (HasRingHomProperty.Spec_iff (P := @Etale)).1 hφ
  letI : Algebra Base.{u} R := φ.hom.toAlgebra
  letI : Algebra.Etale Base.{u} R := RingHom.etale_algebraMap.mp hφ'
  -- An affine étale neighborhood over the finite base field has a finite coordinate ring.
  letI : Module.Finite Base.{u} R := Algebra.FormallyUnramified.finite_of_free _ _
  letI : Finite R := Module.finite_of_finite Base.{u}
  let a := (Scheme.Spec.preimage l').unop
  obtain ⟨d, hd, hfixed⟩ := finiteRing_fixed a.hom
  refine ⟨d, hd, Over.OverMorphism.ext ?_⟩
  change Spec.map (CommRingCat.ofHom (iterateFrobenius Closure.{u} 2 d)) ≫ p = p
  have he : Spec.map (CommRingCat.ofHom (iterateFrobenius Closure.{u} 2 d)) ≫ l' = l' := by
    rw [← show Spec.map a = l' from Scheme.Spec.map_preimage _, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext hfixed)
  rw [← hfac]
  exact (Category.assoc _ l' j).symm.trans (congrArg (fun f ↦ f ≫ j) he)

private lemma frobenius_moves_extension (d : ℕ) (hd : 0 < d) :
    ∃ z : Ext.{u} d, z ^ (2 ^ d) ≠ z := by
  by_contra! h
  let L := GaloisField 2 (d + 1)
  let f := FiniteField.frobeniusAlgHom (ZMod 2) L
  have hpow : f ^ d = 1 := by
    ext z
    change (f ^ d) z = z
    have hz : z ^ (2 ^ d) = z := congrArg ULift.down (h (ULift.up z))
    simpa only [f, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card] using hz
  have horder := orderOf_dvd_of_pow_eq_one hpow
  rw [FiniteField.orderOf_frobeniusAlgHom, GaloisField.finrank 2 (Nat.succ_ne_zero d)] at horder
  exact (Nat.not_succ_le_self d) (Nat.le_of_dvd hd horder)

private lemma geometricFrob_liftEquiv (d n : ℕ) (v : (point geom.{u}).fiber.obj (Y n)) :
    liftEquiv geom.{u} n ((geometricFrob d).hom.app (Y n) v) =
      (iterateFrobenius Closure.{u} 2 d).comp (liftEquiv geom.{u} n v) := by
  obtain ⟨a, rfl⟩ := (liftEquiv geom.{u} n).symm.surjective v
  apply (liftEquiv geom.{u} n).symm.injective
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (iterateFrobenius Closure.{u} 2 d)) ≫
    Spec.map (CommRingCat.ofHom a) = _
  rw [← Spec.map_comp]
  rfl

private lemma frobenius_moves_lift (d : ℕ) (hd : 0 < d) :
    ∃ v : (point geom.{u}).fiber.obj (Y d), (geometricFrob d).hom.app (Y d) v ≠ v := by
  let v := someLift geom.{u} d
  refine ⟨v, fun h ↦ ?_⟩
  have hα := congrArg (liftEquiv geom.{u} d) h
  rw [geometricFrob_liftEquiv] at hα
  obtain ⟨z, hz⟩ := frobenius_moves_extension.{u} d hd
  apply hz
  apply (liftEquiv geom.{u} d v).injective
  simpa only [RingHom.comp_apply, iterateFrobenius_def, map_pow] using DFunLike.congr_fun hα z

private lemma coefficient : CoefficientCondition X.{u} Coeff.{u} := by
  refine ⟨3, by decide, CharP.cast_eq_zero Coeff.{u} 3, fun x ↦ ?_⟩
  let a : Base.{u} →+* X.{u}.residueField x :=
    (Scheme.Spec.preimage (X.{u}.fromSpecResidueField x)).unop.hom
  have htwo : (2 : X.{u}.residueField x) = 0 :=
    (map_ofNat a 2).symm.trans ((congrArg a (CharP.cast_eq_zero Base.{u} 2)).trans (map_zero a))
  have hthree : (3 : X.{u}.residueField x) = 1 := by
    rw [show (3 : X.{u}.residueField x) = 2 + 1 by norm_num, htwo, zero_add]
  rw [Nat.cast_ofNat, hthree]
  exact isUnit_one

private noncomputable def counterexample : Sheaf X.{u}.smallEtaleTopology (ModuleCat.{u} Coeff.{u}) :=
  orbitSheaf Coeff.{u} Y

private lemma counterexample_acyclic : IsIdentityLocallyAcyclic counterexample.{u} := by
  intro K L _ _ _ _ x t s
  exact orbitStalk_isIso Coeff.{u} Y s (fiberMap_bijective s)

private lemma counterexample_not_locally_constant : ¬ IsEtaleLocallyConstant counterexample.{u} := by
  intro hc
  obtain ⟨U, y, M, hy, ⟨e⟩⟩ := hc (geom.{u} default)
  obtain ⟨l, hl, _⟩ := Scheme.exists_fac_of_etale_of_isSepClosed U.hom geom.{u} y hy
  let l' : (point geom.{u}).fiber.obj U := Over.homMk l hl
  obtain ⟨d, hd, hfix⟩ := fixed_lift U l'
  obtain ⟨v, hv⟩ := frobenius_moves_lift.{u} d hd
  exact (orbitStalk_ne_id Coeff.{u} Y (geometricFrob d) d v hv)
    (trivialized_stalk_fixed counterexample.{u} U l' M e (geometricFrob d) hfix)

end OMA.Mo360130

open OMA.Mo360130 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360130.main) := by
  intro h
  exact counterexample_not_locally_constant (h X Coeff coefficient counterexample counterexample_acyclic)
