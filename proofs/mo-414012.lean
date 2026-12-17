import OMAStatements.S_mo_414012

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_414012

universe u

/-- Pairs of sets whose second set can be inhabited only when the first is. -/
structure SupportPair where
  left : Type u
  right : Type u
  supported : Nonempty right → Nonempty left

namespace SupportPair

structure Hom (X Y : SupportPair.{u}) where
  left : X.left → Y.left
  right : X.right → Y.right

theorem Hom.ext {X Y : SupportPair.{u}} {f g : Hom X Y}
    (hl : f.left = g.left) (hr : f.right = g.right) : f = g := by
  cases f
  cases g
  cases hl
  cases hr
  rfl

instance : Category SupportPair.{u} where
  Hom := Hom
  id _ := ⟨id, id⟩
  comp f g := ⟨g.left ∘ f.left, g.right ∘ f.right⟩

@[simp] theorem id_left {X : SupportPair.{u}} (x : X.left) :
    (𝟙 X : Hom X X).left x = x := rfl

@[simp] theorem id_right {X : SupportPair.{u}} (x : X.right) :
    (𝟙 X : Hom X X).right x = x := rfl

@[simp] theorem comp_left {X Y Z : SupportPair.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.left) :
    (f ≫ g : Hom X Z).left x = g.left (f.left x) := rfl

@[simp] theorem comp_right {X Y Z : SupportPair.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.right) :
    (f ≫ g : Hom X Z).right x = g.right (f.right x) := rfl

private def voidPair : SupportPair.{u} := ⟨PEmpty, PEmpty, fun h ↦ h.elim PEmpty.elim⟩
private def leftPoint : SupportPair.{u} := ⟨PUnit, PEmpty, fun _ ↦ ⟨PUnit.unit⟩⟩
private def twoPoints : SupportPair.{u} := ⟨PUnit, PUnit, fun _ ↦ ⟨PUnit.unit⟩⟩
private def sumPoint : SupportPair.{u} := ⟨ULift Bool, PUnit, fun _ ↦ ⟨ULift.up false⟩⟩
private def detector : SupportPair.{u} := ⟨PUnit, ULift Bool, fun _ ↦ ⟨PUnit.unit⟩⟩

private def fromVoid (X : SupportPair.{u}) : voidPair ⟶ X := ⟨PEmpty.elim, PEmpty.elim⟩

private def lowerLeft : leftPoint.{u} ⟶ sumPoint.{u} := ⟨fun _ ↦ ULift.up false, PEmpty.elim⟩
private def lowerRight : twoPoints.{u} ⟶ sumPoint.{u} := ⟨fun _ ↦ ULift.up true, id⟩
private def test : twoPoints.{u} ⟶ sumPoint.{u} := ⟨fun _ ↦ ULift.up false, id⟩
private def upperLeft : leftPoint.{u} ⟶ twoPoints.{u} := ⟨id, PEmpty.elim⟩

private def lowerIsColimit : IsColimit (BinaryCofan.mk lowerLeft.{u} lowerRight.{u}) := by
  refine BinaryCofan.isColimitMk (fun s ↦ ⟨fun x ↦ if x.down then
    s.inr.left PUnit.unit else s.inl.left PUnit.unit, s.inr.right⟩) ?_ ?_ ?_
  · intro s
    apply Hom.ext
    · funext x
      cases x
      rfl
    · funext x
      exact x.elim
  · intro s
    apply Hom.ext
    · funext x
      cases x
      rfl
    · rfl
  · intro s m hl hr
    apply Hom.ext
    · funext x
      obtain ⟨_ | _⟩ := x
      · exact congrArg (fun f : Hom leftPoint s.pt ↦ f.left PUnit.unit) hl
      · exact congrArg (fun f : Hom twoPoints s.pt ↦ f.left PUnit.unit) hr
    · funext x
      exact congrArg (fun f : Hom twoPoints s.pt ↦ f.right x) hr

private theorem leftComm : upperLeft.{u} ≫ test = 𝟙 leftPoint ≫ lowerLeft := by
  apply Hom.ext
  · rfl
  · funext x
    exact x.elim

private theorem leftPullback : IsPullback upperLeft.{u} (𝟙 leftPoint) test lowerLeft := by
  apply IsPullback.of_isLimit (c := PullbackCone.mk _ _ leftComm)
  refine PullbackCone.IsLimit.mk leftComm (fun s ↦ s.snd) ?_ ?_ ?_
  · intro s
    apply Hom.ext
    · funext x
      exact (Subsingleton.elim _ _ : (_ : PUnit) = _)
    · funext x
      exact (s.snd.right x).elim
  · intro s
    simp
  · intro s m _ h
    simpa using h

private theorem rightComm : fromVoid.{u} twoPoints ≫ test = fromVoid twoPoints ≫ lowerRight := by
  apply Hom.ext <;> (funext x; exact x.elim)

private theorem rightPullback :
    IsPullback (fromVoid.{u} twoPoints) (fromVoid twoPoints) test lowerRight := by
  apply IsPullback.of_isLimit (c := PullbackCone.mk _ _ rightComm)
  have noLeft (s : PullbackCone test.{u} lowerRight) : s.pt.left → PEmpty := by
    intro x
    have clash := congrArg (fun f : Hom s.pt sumPoint ↦ f.left x) s.condition
    change (ULift.up false : ULift.{u} Bool) = ULift.up true at clash
    cases clash
  have noRight (s : PullbackCone test.{u} lowerRight) : s.pt.right → PEmpty := by
    intro x
    exact False.elim ((s.pt.supported ⟨x⟩).elim (fun y ↦ (noLeft s y).elim))
  refine PullbackCone.IsLimit.mk rightComm (fun s ↦ ⟨noLeft s, noRight s⟩) ?_ ?_ ?_
  · intro s
    apply Hom.ext
    · funext x
      exact (noLeft s x).elim
    · funext x
      exact (noRight s x).elim
  · intro s
    apply Hom.ext
    · funext x
      exact (noLeft s x).elim
    · funext x
      exact (noRight s x).elim
  · intro s m _ _
    apply Hom.ext
    · funext x
      exact (noLeft s x).elim
    · funext x
      exact (noRight s x).elim

end SupportPair

/-- The pullback of the displayed binary coproduct fails to be a coproduct in this category. -/
theorem not_finitaryExtensive_supportPair : ¬ FinitaryExtensive SupportPair.{u} := by
  intro h
  let upper : BinaryCofan SupportPair.leftPoint.{u} SupportPair.voidPair :=
    BinaryCofan.mk SupportPair.upperLeft (SupportPair.fromVoid SupportPair.twoPoints)
  let α : pair SupportPair.leftPoint.{u} SupportPair.voidPair ⟶
      pair SupportPair.leftPoint SupportPair.twoPoints :=
    mapPair (𝟙 SupportPair.leftPoint) (SupportPair.fromVoid SupportPair.twoPoints)
  have huv := (FinitaryExtensive.vanKampen _ SupportPair.lowerIsColimit.{u}).isUniversal
  obtain ⟨colimit⟩ := huv upper α SupportPair.test (by
    apply NatTrans.ext
    funext j
    rcases j with ⟨⟨⟩⟩
    · exact SupportPair.leftComm.symm
    · exact SupportPair.rightComm.symm)
    (NatTrans.Equifibered.of_discrete α) (by
    rintro ⟨⟨⟩⟩
    · exact SupportPair.leftPullback
    · exact SupportPair.rightPullback)
  let f : upper.pt ⟶ SupportPair.detector.{u} := ⟨id, fun _ ↦ ULift.up false⟩
  let g : upper.pt ⟶ SupportPair.detector.{u} := ⟨id, fun _ ↦ ULift.up true⟩
  have same : f = g := colimit.hom_ext (by
    rintro ⟨⟨⟩⟩ <;> apply SupportPair.Hom.ext
    all_goals first | rfl | (funext x; exact x.elim))
  have clash := congrArg (fun m : SupportPair.Hom upper.pt SupportPair.detector ↦
    m.right PUnit.unit) same
  change (ULift.up false : ULift.{u} Bool) = ULift.up true at clash
  cases clash

end OMA.S_mo_414012
open Opposite CategoryTheory.Functor CategoryTheory.Limits

universe u v w

namespace OMA.S_mo_414012

private abbrev tag {X : Base.{u}} (a : Support X) : Index X := op ⟨a⟩

private abbrev collection (Z : Total.{u}) : Type u :=
  Σ a : Support Z.base, Z.fiber.obj (tag a)

private def toPair : Total.{u} ⥤ SupportPair.{u} where
  obj Z := ⟨Carrier Z.base, collection Z, fun ⟨⟨a, _⟩⟩ ↦ a.down.down⟩
  map f := ⟨f.base.app star,
    fun ⟨a, z⟩ ↦ ⟨supportMap f.base a, f.fiber.app (tag a) z⟩⟩
  map_id Z := by
    apply SupportPair.Hom.ext
    · rfl
    · funext z
      rcases z with ⟨a, z⟩
      change (⟨_, _⟩ : collection Z) = ⟨a, z⟩
      rfl
  map_comp f g := by
    apply SupportPair.Hom.ext
    · rfl
    · funext z
      rcases z with ⟨a, z⟩
      rfl

private def constBase (A : Type u) : Base.{u} :=
  (Functor.const _).obj A

private def constFiber {X : Base.{u}} (A : Type u) : Index X ⥤ Type u :=
  (Functor.const _).obj A

private theorem indices_equal {X : Base.{u}} (i j : Index X) : i = j := by
  rcases i with ⟨⟨⟨⟨hi⟩⟩⟩⟩
  rcases j with ⟨⟨⟨⟨hj⟩⟩⟩⟩
  rfl

private theorem baseIndices_equal (i j : (Discrete Point)ᵒᵖ) : i = j := by
  rcases i with ⟨⟨⟨hi⟩⟩⟩
  rcases j with ⟨⟨⟨hj⟩⟩⟩
  rfl

private instance : toPair.{u}.Faithful where
  map_injective := by
    intro X Y f g h
    rcases f with ⟨f, α⟩
    rcases g with ⟨g, β⟩
    have e : f = g := by
      apply NatTrans.ext
      funext i
      rw [baseIndices_equal i star]
      apply ConcreteCategory.hom_ext
      intro x
      exact congrArg (fun k => k.left x) h
    subst g
    suffices hαβ : α = β by subst β; rfl
    apply NatTrans.ext
    funext i
    let a : Support X.base := i.unop.as
    change α.app (tag a) = β.app (tag a)
    apply ConcreteCategory.hom_ext
    intro z
    have hAt := congrArg (fun k => k.right ⟨a, z⟩) h
    exact eq_of_heq (Sigma.ext_iff.mp hAt).2

private instance : toPair.{u}.Full where
  map_surjective := by
    intro X Y f
    let left : X.base ⟶ Y.base :=
      { app := fun i => eqToHom (congrArg X.base.obj (baseIndices_equal i star)) ≫
          (↾f.left) ≫ eqToHom (congrArg Y.base.obj (baseIndices_equal star i))
        naturality := by
          intro i j g
          have e := baseIndices_equal i j
          subst j
          rw [Subsingleton.elim g (𝟙 i)]
          simp }
    let right : X.fiber ⟶ (presheafFibers.map left.op).toFunctor.obj Y.fiber :=
      { app := fun i => ↾(fun z => (f.right ⟨i.unop.as, z⟩).2)
        naturality := by
          intro i j g
          have e := indices_equal i j
          subst j
          rw [Subsingleton.elim g (𝟙 i)]
          let A : Index X.base ⥤ Type u := X.fiber
          let B : Index X.base ⥤ Type u := indexMap left ⋙ Y.fiber
          change A.map (𝟙 i) ≫ _ = _ ≫ B.map (𝟙 i)
          rw [A.map_id, B.map_id]
          rfl }
    refine ⟨⟨left, right⟩, ?_⟩
    apply SupportPair.Hom.ext
    · funext x
      simp [toPair, left]
    · funext z
      rcases z with ⟨a, z⟩
      rfl

private instance : toPair.{u}.EssSurj where
  mem_essImage Y := by
    let X : Total.{u} := ⟨constBase Y.left, constFiber Y.right⟩
    refine ⟨X, ⟨{
      hom := ⟨id, Sigma.snd⟩
      inv := ⟨id, fun y => ⟨⟨⟨Y.supported ⟨y⟩⟩⟩, y⟩⟩
      hom_inv_id := by
        apply SupportPair.Hom.ext
        · rfl
        · funext z
          rcases z with ⟨a, z⟩
          rfl
      inv_hom_id := by rfl }⟩⟩

private instance : toPair.{u}.IsEquivalence := by
  constructor <;> infer_instance

private theorem no_presheaf_equivalence {D : Type w} [Category.{v} D]
    (e : Total.{u} ≌ (Dᵒᵖ ⥤ Type u)) : False := by
  let equivalence : SupportPair.{u} ≌ (Dᵒᵖ ⥤ Type u) :=
    toPair.asEquivalence.symm.trans e
  let : HasPullbacks SupportPair.{u} :=
    Adjunction.hasLimitsOfShape_of_equivalence equivalence.functor
  let : HasFiniteCoproducts SupportPair.{u} :=
    ⟨fun _ => Adjunction.hasColimitsOfShape_of_equivalence equivalence.functor⟩
  exact not_finitaryExtensive_supportPair
    (finitaryExtensive_of_preserves_and_reflects_isomorphism equivalence.functor)

end OMA.S_mo_414012

open OMA.S_mo_414012 in
theorem OMA.solution : type_of% @OMA.S_mo_414012.main := by
  intro D _
  exact ⟨no_presheaf_equivalence⟩
