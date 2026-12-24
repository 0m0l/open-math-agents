import OMAStatements.S_mo_444795

open CategoryTheory Opposite
open OMA.S_mo_444795

noncomputable section

namespace OMA.Mo444795
private def evaluatePoint : (Typeᵒᵖ ⥤ Type) ⥤ Type :=
  (evaluation (Typeᵒᵖ) (Type)).obj (op PUnit)

private def point {X : Type} (x : X) : PUnit ⟶ X :=
  ↾fun _ => x

private def extendPoint (F : Typeᵒᵖ ⥤ Type) (Y : Type)
    (f : evaluatePoint.obj F ⟶ Y) : F ⟶ yoneda.obj Y where
  app X := ↾fun x => ↾fun a => f (F.map (point a).op x)
  naturality X X' g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply ConcreteCategory.hom_ext
    intro a
    change f (F.map (point a).op (F.map g x)) =
      f (F.map (point (g.unop a)).op x)
    congr 1
    rw [← Functor.map_comp_apply]
    have h : g ≫ (point a).op = (point (g.unop a)).op := by
      rfl
    rw [h]

private def pointEquiv (F : Typeᵒᵖ ⥤ Type) (Y : Type) :
    (evaluatePoint.obj F ⟶ Y) ≃ (F ⟶ yoneda.obj Y) where
  toFun := extendPoint F Y
  invFun α := ↾fun x =>
    let k : PUnit ⟶ Y := α.app (op PUnit) x
    k PUnit.unit
  left_inv f := by
    apply ConcreteCategory.hom_ext
    intro x
    change f (F.map (point PUnit.unit).op x) = f x
    have h : (point PUnit.unit).op = 𝟙 (op (PUnit : Type)) := by
      rfl
    rw [h]
    exact congrArg (fun y : F.obj (op (PUnit : Type)) => f y)
      (Functor.map_id_apply F (op (PUnit : Type)) x)
  right_inv α := by
    apply NatTrans.ext
    funext X
    apply ConcreteCategory.hom_ext
    intro x
    apply ConcreteCategory.hom_ext
    intro a
    exact congrArg (fun k : PUnit ⟶ Y => k PUnit.unit)
      (α.naturality_apply (point a).op x)

private theorem typesTotal : IsTotal (Type) := by
  apply Adjunction.isRightAdjoint (G := evaluatePoint)
  apply Adjunction.mkOfHomEquiv
  refine ⟨pointEquiv, ?_, ?_⟩
  · intro X' X Y f g
    rfl
  · intro X Y Y' f g
    rfl

private abbrev SmallSets : Type 1 :=
  {s : Set (Type) // Small.{0} s}

private instance : Category.{0} SmallSets where
  Hom X Y := PLift (X.val ⊆ Y.val)
  id _ := ⟨fun _ h => h⟩
  comp f g := ⟨fun _ h => g.down (f.down h)⟩
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

private instance (X Y : SmallSets) : Subsingleton (X ⟶ Y) :=
  inferInstanceAs (Subsingleton (PLift (X.val ⊆ Y.val)))

private def singletonObj (x : Type) : SmallSets :=
  ⟨{x}, small_of_injective
    (f := fun _ : ↥({x} : Set (Type)) => PUnit.unit) (by
      intro a b _
      apply Subtype.ext
      exact (Set.mem_singleton_iff.mp a.property).trans
        (Set.mem_singleton_iff.mp b.property).symm)⟩

private theorem smallSetsNotTotal : ¬ IsTotal SmallSets := by
  intro h
  have : (yoneda : SmallSets ⥤ SmallSetsᵒᵖ ⥤ Type).IsRightAdjoint := h
  let Y : SmallSets ⥤ SmallSetsᵒᵖ ⥤ Type := yoneda
  let F : SmallSetsᵒᵖ ⥤ Type := (Functor.const _).obj PUnit
  let c : SmallSets := Y.leftAdjoint.obj F
  let η : F ⟶ Y.obj c := (Adjunction.ofIsRightAdjoint Y).unit.app F
  have hc (x : Type) : x ∈ c.val :=
    (η.app (op (singletonObj x)) PUnit.unit : singletonObj x ⟶ c).down
      (Set.mem_singleton x)
  have : Small.{0} (↥c.val) := c.property
  exact not_small_type (small_of_injective
    (f := fun x : Type => (⟨x, hc x⟩ : ↥c.val))
    (fun _ _ he => congrArg Subtype.val he))

private def carrier (X : SmallSets) : Type :=
  letI : Small.{0} (↥X.val) := X.property
  Shrink.{0} (↥X.val)

private def carrierEquiv (X : SmallSets) : carrier X ≃ ↥X.val :=
  letI : Small.{0} (↥X.val) := X.property
  (equivShrink _).symm

private def inclusion {X Y : SmallSets} (f : X ⟶ Y) (x : carrier X) : carrier Y :=
  (carrierEquiv Y).symm ⟨(carrierEquiv X x).val, f.down (carrierEquiv X x).property⟩

private theorem inclusion_val {X Y : SmallSets} (f : X ⟶ Y) (x : carrier X) :
    (carrierEquiv Y (inclusion f x)).val = (carrierEquiv X x).val := by
  unfold inclusion
  rw [Equiv.apply_symm_apply]

private def toTypes : SmallSets ⥤ Type where
  obj := carrier
  map f := ↾inclusion f
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro x
    apply (carrierEquiv X).injective
    apply Subtype.ext
    exact inclusion_val (𝟙 X) x
  map_comp {X Y Z} f g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply (carrierEquiv Z).injective
    apply Subtype.ext
    change (carrierEquiv Z (inclusion (f ≫ g) x)).val =
      (carrierEquiv Z (inclusion g (inclusion f x))).val
    rw [inclusion_val, inclusion_val, inclusion_val]

variable {K : Type 1} [Category.{0} K]

private def supportUnion (φ : Kᵒᵖ ⥤ Type) (d : K ⥤ SmallSets) : Set (Type) :=
  {x | ∃ k : K, Nonempty (φ.obj (op k)) ∧ x ∈ (d.obj k).val}

private def testPoint (φ : Kᵒᵖ ⥤ Type) (d : K ⥤ SmallSets) (t : Type) :
    φ ⟶ (d ⋙ toTypes).op ⋙ yoneda.obj (Prop) where
  app k := ↾fun _ => ↾fun y => (carrierEquiv (d.obj k.unop) y).val = t
  naturality k l f := by
    apply ConcreteCategory.hom_ext
    intro u
    apply ConcreteCategory.hom_ext
    intro y
    change ((carrierEquiv (d.obj l.unop) y).val = t) =
      ((carrierEquiv (d.obj k.unop) (inclusion (d.map f.unop) y)).val = t)
    exact congrArg (fun x : Type => x = t) (inclusion_val (d.map f.unop) y).symm

private theorem unionSmall (φ : Kᵒᵖ ⥤ Type) (d : K ⥤ SmallSets)
    (h : HasWeightedColimit φ (d ⋙ toTypes)) : Small.{0} (↥(supportUnion φ d)) := by
  obtain ⟨c, η, hc⟩ := h
  have represented (x : ↥(supportUnion φ d)) :
      ∃ (k : K) (_ : φ.obj (op k)) (y : carrier (d.obj k)),
        (carrierEquiv (d.obj k) y).val = x.val := by
    obtain ⟨k, ⟨u⟩, hx⟩ := x.property
    refine ⟨k, u, (carrierEquiv (d.obj k)).symm ⟨x.val, hx⟩, ?_⟩
    rw [Equiv.apply_symm_apply]
  choose k u y hy using represented
  let f (x : ↥(supportUnion φ d)) : c :=
    let p : carrier (d.obj (k x)) ⟶ c := η.app (op (k x)) (u x)
    p (y x)
  apply small_of_injective (f := f)
  intro x z hxz
  obtain ⟨g, hg⟩ := (hc (Prop)).surjective (testPoint φ d x.val)
  have evaluate (w : ↥(supportUnion φ d)) : g (f w) = (w.val = x.val) := by
    have he := NatTrans.congr_app hg (op (k w))
    have hw := congrArg
      (fun q : φ.obj (op (k w)) ⟶ (carrier (d.obj (k w)) ⟶ Prop) => q (u w) (y w)) he
    change g (f w) = ((carrierEquiv (d.obj (k w)) (y w)).val = x.val) at hw
    rw [hy] at hw
    exact hw
  apply Subtype.ext
  have he : z.val = x.val := by
    rw [← evaluate z, ← hxz, evaluate x]
  exact he.symm

private def unionCocone (φ : Kᵒᵖ ⥤ Type) (d : K ⥤ SmallSets) (a : SmallSets)
    (ha : supportUnion φ d ⊆ a.val) : φ ⟶ d.op ⋙ yoneda.obj a where
  app k := ↾fun u => (⟨fun _ hx => ha ⟨k.unop, ⟨u⟩, hx⟩⟩ : d.obj k.unop ⟶ a)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro u
    apply Subsingleton.elim (α := _ ⟶ a)

private theorem colimitOfSmallUnion (φ : Kᵒᵖ ⥤ Type) (d : K ⥤ SmallSets)
    (h : Small.{0} (↥(supportUnion φ d))) : HasWeightedColimit φ d := by
  let c : SmallSets := ⟨supportUnion φ d, h⟩
  refine ⟨c, unionCocone φ d c (fun _ hx => hx), ?_⟩
  intro a
  constructor
  · intro _ _ _
    apply Subsingleton.elim
  · intro t
    have ha : c.val ⊆ a.val := by
      rintro x ⟨k, ⟨u⟩, hx⟩
      exact (t.app (op k) u : d.obj k ⟶ a).down hx
    refine ⟨⟨ha⟩, ?_⟩
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro u
    apply Subsingleton.elim (α := _ ⟶ a)

end OMA.Mo444795

open OMA.Mo444795 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444795.main) := by
  rintro ⟨Φ, hΦ⟩
  have ht := (hΦ (Type)).mpr typesTotal
  apply smallSetsNotTotal
  apply (hΦ SmallSets).mp
  intro K _ φ hφ d
  exact colimitOfSmallUnion φ d (unionSmall φ d (ht K φ hφ (d ⋙ toTypes)))
