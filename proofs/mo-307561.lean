import OMAStatements.S_mo_307561

/-!
For the universe-matched small categories in the statement, Freyd's argument
makes the category thin. Each object is represented by the complement of
its principal upper set. The principal upper sets are detected by one
equation for each family of objects, using maps to a two-element powerset.
-/

open CategoryTheory CategoryTheory.Limits Cardinal Set

namespace SmallPresentability

universe v

private theorem finite_presentable {X : Type v} (S : Set X) (hS : S.Finite) :
    IsFinitelyPresentable.{v} S := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  constructor
  intro J _ _
  constructor
  intro K
  constructor
  intro c hc
  refine ⟨Types.FilteredColimit.isColimitOf' _ _ ?_ ?_⟩
  · intro u
    have hs : S ⊆ ⋃ j, K.obj j := by
      have hu : S ⊆ c.pt := leOfHom u
      refine hu.trans ?_
      have hU : (⋃ j, K.obj j) ∈ upperBounds (Set.range K.obj) := by
        rintro _ ⟨j, rfl⟩
        exact Set.subset_iUnion _ j
      exact leOfHom (hc.desc (Preorder.coconeOfUpperBound K hU))
    obtain ⟨I, hI, hcover⟩ := Set.finite_subset_iUnion hS hs
    have hdir : Directed (· ⊆ ·) K.obj := fun i j =>
      ⟨IsFiltered.max i j, leOfHom (K.map (IsFiltered.leftToMax i j)),
        leOfHom (K.map (IsFiltered.rightToMax i j))⟩
    classical
    have : Nonempty J := IsFiltered.nonempty
    obtain ⟨i, hi⟩ := hdir.finset_le hI.toFinset
    have hh : S ⊆ K.obj i :=
      hcover.trans (Set.iUnion₂_subset fun j hj => hi j (hI.mem_toFinset.mpr hj))
    refine ⟨i, homOfLE hh, Subsingleton.elim (α := S ⟶ c.pt) _ _⟩
  · intro i f g _
    refine ⟨i, 𝟙 i, ?_⟩
    exact Subsingleton.elim (α := S ⟶ K.obj i) _ _

private theorem powerset_lfp (X : Type v) :
    OMA.S_mo_307561.IsLFP (Set X) := by
  let : Fact (aleph0.{v}).IsRegular := fact_isRegular_aleph0
  let P : ObjectProperty (Set X) := fun s => s.Finite
  have hg : P.IsCardinalFilteredGenerator aleph0.{v} := by
    refine ⟨fun S hS => finite_presentable S hS, fun S => ?_⟩
    classical
    let J := Finset S
    have hJ : IsCardinalFiltered J aleph0.{v} :=
      (isCardinalFiltered_aleph0_iff J).mpr inferInstance
    let F : J ⥤ Set X :=
      { obj := fun s => Subtype.val '' (s : Set S)
        map := fun f => homOfLE (Set.image_mono (leOfHom f)) }
    have hB : IsLUB (Set.range F.obj) S := by
      constructor
      · rintro _ ⟨s, rfl⟩ y ⟨z, _, rfl⟩
        exact z.property
      · intro U hU y hy
        have hh := hU (Set.mem_range_self ({⟨y, hy⟩} : J))
        exact hh ⟨⟨y, hy⟩, Finset.mem_singleton_self _, rfl⟩
    let L := Preorder.colimitCoconeOfIsLUB F hB
    exact ⟨J, inferInstance, hJ, ⟨{
      diag := F
      ι := L.cocone.ι
      isColimit := L.isColimit
      prop_diag_obj := fun s => s.finite_toSet.image Subtype.val
    }⟩⟩
  exact { toHasCardinalFilteredGenerator := hg.hasCardinalFilteredGenerator
          toHasColimitsOfSize := inferInstance }

private def hit {X : Type v} (B S : Set X) : Set PUnit.{v + 1} :=
  { _z | (S ∩ B).Nonempty }

private def hitRight {X : Type v} (B : Set X) (T : Set PUnit.{v + 1}) : Set X :=
  { x | x ∈ B → PUnit.unit ∈ T }

private theorem hitGC {X : Type v} (B : Set X) : GaloisConnection (hit B) (hitRight B) := by
  intro S T
  constructor
  · intro h x hx hB
    exact h ⟨x, hx, hB⟩
  · rintro h ⟨⟩ ⟨x, hx, hB⟩
    exact h hx hB

private abbrev hitFunctor {X : Type v} (B : Set X) : Set X ⥤ Set PUnit.{v + 1} :=
  (hitGC B).monotone_l.functor

private theorem hit_finitary {X : Type v} (B : Set X) :
    OMA.S_mo_307561.IsFinitaryLeftAdjoint (hitFunctor B) :=
  ⟨(hitGC B).adjunction.isLeftAdjoint, fun S _ => finite_presentable (hit B S) (Set.toFinite _)⟩

private inductive Node (C : Type v) : Type v
  | base
  | test (A : C)

private inductive Edge {C : Type v} : Node C → Node C → Type v
  | id (j : Node C) : Edge j j
  | existsHit (A : C) : Edge .base (.test A)
  | infHit (A : C) : Edge .base (.test A)

private def edgeComp {C : Type v} {i j k : Node C} :
    Edge i j → Edge j k → Edge i k
  | .id _, g => g
  | .existsHit _, .id _ => .existsHit _
  | .infHit _, .id _ => .infHit _

private instance {C : Type v} : SmallCategory (Node C) where
  Hom := Edge
  id := Edge.id
  comp := edgeComp
  id_comp := by intros; rfl
  comp_id := by intros _ _ f; cases f <;> rfl
  assoc := by intros _ _ _ _ f g h; cases f <;> cases g <;> cases h <;> rfl

section Category

variable {C : Type v} [Category.{v} C]

private def lowerFamily (A : Set C) := {x : C // ∀ a ∈ A, Nonempty (x ⟶ a)}

private noncomputable def boundObj [HasCoproducts.{v} C] (A : Set C) : C :=
  ∐ fun x : lowerFamily A => x.val

private noncomputable def toBound [HasCoproducts.{v} C] (A : Set C) (x : C)
    (hx : ∀ a ∈ A, Nonempty (x ⟶ a)) : x ⟶ boundObj A :=
  Sigma.ι (fun z : lowerFamily A => z.val) ⟨x, hx⟩

private noncomputable def fromBound [HasCoproducts.{v} C] {A : Set C} {a : C} (ha : a ∈ A) : boundObj A ⟶ a :=
  Sigma.desc (fun (z : lowerFamily A) => Classical.choice (z.property a ha))

private structure Constraint (C : Type v) [Category.{v} C] where
  family : Set C
  lower : C
  below : ∀ x ∈ family, Nonempty (lower ⟶ x)
  greatest : ∀ x : C, (∀ a ∈ family, Nonempty (x ⟶ a)) → Nonempty (x ⟶ lower)

private noncomputable def chosenConstraint [HasCoproducts.{v} C] (A : Set C) : Constraint C where
  family := A
  lower := boundObj A
  below := fun _ h => ⟨fromBound h⟩
  greatest := fun x h => ⟨toBound A x h⟩

private def fiberCat (j : Node (Constraint C)) : Cat.{v, v} :=
  match j with
  | .base => Cat.of (Set C)
  | .test _ => Cat.of (Set PUnit.{v + 1})

private def edgeMap {i j : Node (Constraint C)} : Edge i j → (fiberCat i ⟶ fiberCat j)
  | .id _ => 𝟙 _
  | .existsHit A => (hitFunctor A.family).toCatHom
  | .infHit A => (hitFunctor {A.lower}).toCatHom

private def comparison : Node (Constraint C) ⥤ Cat.{v, v} where
  obj := fiberCat
  map := edgeMap
  map_id := by intro; rfl
  map_comp := by
    intro i j k f g
    change edgeMap (edgeComp f g) = edgeMap f ≫ edgeMap g
    change Edge i j at f
    change Edge j k at g
    cases f <;> cases g <;> rfl

private theorem categoryDiagram :
    OMA.S_mo_307561.IsDiagramInPrLOmega (comparison (C := C)) := by
  constructor
  · intro j
    cases j with
    | base => exact powerset_lfp C
    | test _ => exact powerset_lfp PUnit.{v + 1}
  · intro i j f
    change Edge i j at f
    cases f with
    | id =>
      cases i <;> exact ⟨(Adjunction.id).isLeftAdjoint, fun _ h => h⟩
    | existsHit A => exact hit_finitary A.family
    | infHit A => exact hit_finitary {A.lower}

private def ClosedSet (S : Set C) : Prop :=
  ∀ A : Constraint C, hit A.family S = hit {A.lower} S

private abbrev ClosedSets (C : Type v) [Category.{v} C] :=
  {S : Set C // ClosedSet S}

private def predSet (x : C) : Set C :=
  {y | ¬ Nonempty (x ⟶ y)}

private theorem predSet_closed (x : C) : ClosedSet (predSet x) := by
  classical
  intro A
  ext z
  simp only [hit, Set.mem_ofPred_eq, Set.Nonempty, Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha, hA⟩
    refine ⟨A.lower, ?_, rfl⟩
    rintro ⟨f⟩
    obtain ⟨g⟩ := A.below a hA
    exact ha ⟨f ≫ g⟩
  · rintro ⟨_, h, rfl⟩
    by_contra hn
    apply h (A.greatest x fun a ha => ?_)
    by_contra ha'
    exact hn ⟨a, ha', ha⟩

private theorem representation [HasCoproducts.{v} C] (S : ClosedSets C) :
    predSet (boundObj S.valᶜ) = S.val := by
  classical
  let A : Set C := S.valᶜ
  apply Set.Subset.antisymm
  · intro c hc
    by_contra h
    exact hc ⟨fromBound h⟩
  · intro c hc
    rintro ⟨f⟩
    let B : Constraint C :=
      { family := insert c A
        lower := boundObj A
        below := fun d hd => by
          rcases hd with rfl | hd
          · exact ⟨f⟩
          · exact ⟨fromBound hd⟩
        greatest := fun x h => ⟨toBound A x fun d hd => h d (Set.mem_insert_of_mem _ hd)⟩ }
    have hitB : PUnit.unit ∈ hit B.family S.val := ⟨c, hc, Set.mem_insert _ _⟩
    rw [S.property B] at hitB
    have hitA : PUnit.unit ∈ hit {(chosenConstraint A).lower} S.val := hitB
    rw [← S.property (chosenConstraint A)] at hitA
    obtain ⟨y, hy, hy'⟩ := hitA
    exact hy' hy

private theorem catHom_ext_of_obj {W : Cat.{v, v}} {T : Type v} [Preorder T]
    {F G : W ⟶ Cat.of T} (h : ∀ x : W, F.toFunctor.obj x = G.toFunctor.obj x) : F = G :=
  Cat.Hom.ext (CategoryTheory.Functor.ext h (fun x y _ =>
    (Preorder.subsingleton_hom (α := T) (F.toFunctor.obj x) (F.toFunctor.obj y)).elim _ _))

private def setProjection : ClosedSets C ⥤ Set C where
  obj := Subtype.val
  map := fun f => homOfLE (leOfHom f)

private def legByNode (j : Node (Constraint C)) : Cat.of (ClosedSets C) ⟶ fiberCat j :=
  match j with
  | .base => (setProjection (C := C)).toCatHom
  | .test A => ((setProjection (C := C)) ⋙ hitFunctor A.family).toCatHom

private def comparisonCone : Cone (comparison (C := C)) where
  pt := Cat.of (ClosedSets C)
  π :=
    { app := legByNode
      naturality := by
        intro j k f
        change Edge j k at f
        simp only [Functor.const_obj_map]
        change legByNode k = legByNode j ≫ edgeMap f
        cases f with
        | id => simp [edgeMap]
        | existsHit A => rfl
        | infHit A =>
          apply @catHom_ext_of_obj _ (Set PUnit.{v + 1}) inferInstance
          intro S
          exact S.property A }

private theorem other_leg (s : Cone (comparison (C := C))) (A : Constraint C) (x : s.pt) :
    hit A.family ((s.π.app Node.base).toFunctor.obj x) =
      (s.π.app (Node.test A)).toFunctor.obj x := by
  have h := congrArg (fun f : s.pt ⟶ comparison.obj (Node.test A) => f.toFunctor.obj x)
    (s.w (Edge.existsHit A))
  exact h

private theorem other_base_closed (s : Cone (comparison (C := C))) (x : s.pt) :
    ClosedSet ((s.π.app Node.base).toFunctor.obj x) := by
  intro A
  have h := congrArg (fun f : s.pt ⟶ comparison.obj (Node.test A) => f.toFunctor.obj x)
    (s.w (Edge.infHit A))
  exact (other_leg s A x).trans h.symm

private def liftCone (s : Cone (comparison (C := C))) : s.pt ⥤ ClosedSets C where
  obj x := ⟨(s.π.app Node.base).toFunctor.obj x, other_base_closed s x⟩
  map f := homOfLE (leOfHom ((s.π.app Node.base).toFunctor.map f))

private def comparisonLimit : IsLimit (comparisonCone (C := C)) where
  lift s := (liftCone s).toCatHom
  fac s j := by
    cases j with
    | base =>
      apply @catHom_ext_of_obj _ (Set C) inferInstance
      intro x
      rfl
    | test A =>
      apply @catHom_ext_of_obj _ (Set PUnit.{v + 1}) inferInstance
      intro x
      exact other_leg s A x
  uniq s f hf := by
    apply @catHom_ext_of_obj _ (ClosedSets C) inferInstance
    intro x
    apply Subtype.ext
    have h := congrArg (fun g : s.pt ⟶ comparison.obj Node.base => g.toFunctor.obj x)
      (hf Node.base)
    exact h

private def encoding : C ⥤ ClosedSets C where
  obj x := ⟨predSet x, predSet_closed x⟩
  map f := homOfLE (fun _ hx ⟨g⟩ => hx ⟨f ≫ g⟩)

private noncomputable def encodingEquiv [HasCoproducts.{v} C] [Quiver.IsThin C] :
    C ≌ ClosedSets C := by
  let F := encoding (C := C)
  let : F.Full := by
    constructor
    intro x y f
    have hxy : Nonempty (x ⟶ y) := by
      by_contra hn
      have hx : y ∈ predSet x := hn
      have hsub : predSet x ⊆ predSet y := leOfHom f
      exact (hsub hx) ⟨𝟙 y⟩
    obtain ⟨g⟩ := hxy
    exact ⟨g, Subsingleton.elim _ _⟩
  let : F.Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  let : F.EssSurj := Functor.essSurj_of_surj (fun S =>
    ⟨boundObj S.valᶜ, Subtype.ext (representation S)⟩)
  let : F.IsEquivalence := ⟨inferInstance, inferInstance, inferInstance⟩
  exact F.asEquivalence

end Category
end SmallPresentability

open SmallPresentability in
theorem OMA.solution : type_of% @OMA.S_mo_307561.main := by
  intro C hC h
  obtain ⟨κ, hκ, hk⟩ := @IsLocallyPresentable.exists_cardinal C hC h
  let : HasColimitsOfSize C := hk.toHasColimitsOfSize
  let : HasProducts Cᵒᵖ := inferInstance
  let : Quiver.IsThin C := fun X Y => ⟨fun f g => Quiver.Hom.op_inj (Subsingleton.elim f.op g.op)⟩
  let D := comparison (C := C)
  let hD : HasLimit D := ⟨⟨comparisonCone, comparisonLimit⟩⟩
  exact ⟨Node (Constraint C), inferInstance, D, hD, categoryDiagram,
    ⟨encodingEquiv.trans (Cat.equivOfIso
      (comparisonLimit.conePointUniqueUpToIso (limit.isLimit D)))⟩⟩
