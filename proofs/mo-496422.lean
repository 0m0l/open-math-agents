import OMAStatements.S_mo_496422

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped AlgebraicGeometry

namespace OMA.S_mo_496422

universe u

@[simp] private lemma pullUnits_id (T : Scheme.{u}) (x : Γ(T, ⊤)ˣ) :
    pullUnits (𝟙 T) x = x := by
  apply Units.ext
  rfl

private lemma pullUnits_comp {T U V : Scheme.{u}} (f : T ⟶ U) (g : U ⟶ V)
    (x : Γ(V, ⊤)ˣ) : pullUnits (f ≫ g) x = pullUnits f (pullUnits g x) := by
  apply Units.ext
  rfl

private abbrev globalUnitsGroup : Scheme.{u}ᵒᵖ ⥤ CommGrpCat.{u} :=
  Scheme.Γ ⋙ forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units

private abbrev globalUnits : Scheme.{u}ᵒᵖ ⥤ Type u :=
  globalUnitsGroup ⋙ forget CommGrpCat

private lemma globalUnits_isSheaf :
    Presieve.IsSheaf Scheme.zariskiTopology (globalUnits.{u}) := by
  let V := (forget CommGrpCat.{u}).corepresentableBy
  let adj := Adjunction.ofIsRightAdjoint (globalUnitsGroup.{u})
  let R : globalUnits.{u}.RepresentableBy
      (globalUnitsGroup.{u}.leftAdjoint.obj (forget CommGrpCat.{u}).coreprX).unop :=
    { homEquiv := Quiver.Hom.opEquiv.trans ((adj.homEquiv _ _).trans V.homEquiv)
      homEquiv_comp := by
        intro T U f g
        change V.homEquiv (adj.homEquiv _ _ (g.op ≫ f.op)) = _
        rw [adj.homEquiv_naturality_right, V.homEquiv_comp]
        rfl }
  let := R.isRepresentable
  exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _

private abbrev testPoint {X : SimplicialObject Scheme.{u}} (a : Test X) :
    a.left ⟶ X.obj a.right := a.hom

/-- A multiplicative cocycle with respect to a global frame in each degree. -/
private structure FrameCocycle (X : SimplicialObject Scheme.{u}) where
  scalar {n m} (α : n ⟶ m) : Γ(X.obj n, ⊤)ˣ
  scalar_id (n) : scalar (𝟙 n) = 1
  scalar_comp {n m k} (α : n ⟶ m) (β : m ⟶ k) :
    scalar (α ≫ β) = scalar α * pullUnits (X.map α) (scalar β)

private abbrev FrameCocycle.presheaf {X : SimplicialObject Scheme.{u}} (c : FrameCocycle X) :
    (Test X)ᵒᵖ ⥤ Type u where
  obj a := Γ(a.unop.left, ⊤)ˣ
  map {a b} f := TypeCat.ofHom fun x ↦
    pullUnits f.unop.left x * pullUnits (testPoint b.unop) (c.scalar f.unop.right)
  map_id a := by
    apply ConcreteCategory.hom_ext
    intro x
    change pullUnits (𝟙 a.unop.left) x * pullUnits (testPoint a.unop) (c.scalar (𝟙 _)) = x
    simp [c.scalar_id]
  map_comp {a b d} f g := by
    apply ConcreteCategory.hom_ext
    intro x
    change pullUnits (g.unop.left ≫ f.unop.left) x *
      pullUnits _ (c.scalar (g.unop.right ≫ f.unop.right)) =
      pullUnits g.unop.left (pullUnits f.unop.left x *
        pullUnits (testPoint b.unop) (c.scalar f.unop.right)) *
        pullUnits _ (c.scalar g.unop.right)
    have eq := g.unop.w
    change g.unop.left ≫ b.unop.hom = d.unop.hom ≫ X.map g.unop.right at eq
    simp only [pullUnits_comp, c.scalar_comp, map_mul]
    rw [← pullUnits_comp d.unop.hom (X.map g.unop.right), ← eq, pullUnits_comp]
    ac_rfl

private def FrameCocycle.toFrames {X : SimplicialObject Scheme.{u}} (c : FrameCocycle X) :
    Frames X where
  presheaf := c.presheaf
  act _ s x := s * x
  act_one _ x := one_mul x
  act_mul _ s t x := mul_assoc s t x
  simply_transitive _ x y :=
    ⟨y * x⁻¹, by simp, fun s hs ↦ eq_mul_inv_of_mul_eq hs⟩
  equivariant := by
    intro a b f s x
    change pullUnits f.left (s * x) * _ = pullUnits f.left s * (pullUnits f.left x * _)
    rw [map_mul, mul_assoc]
  sheaf n := by
    let baseSheaf : Sheaf Scheme.zariskiTopology (Type u) :=
      ⟨globalUnits, (isSheaf_iff_isSheaf_of_type _ _).mpr globalUnits_isSheaf⟩
    have hs := (Over.forget (X.obj n)).op_comp_isSheaf_of_types
      (Scheme.zariskiTopology.over (X.obj n)) Scheme.zariskiTopology baseSheaf
    let iso : (Test.atDegree X n).op ⋙ c.presheaf ≅ (Over.forget (X.obj n)).op ⋙ globalUnits :=
      NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
        intro a b f
        apply ConcreteCategory.hom_ext
        intro x
        change (pullUnits f.unop.left x * pullUnits _ (c.scalar (𝟙 n))) =
          pullUnits f.unop.left x
        simp [c.scalar_id])
    exact Presieve.isSheaf_iso _ iso.symm hs
  locally_nonempty _ x := ⟨⊤, trivial, ⟨1⟩⟩
  cartesian := by
    intro a n α
    change Function.Bijective (fun x : Γ(a.left, ⊤)ˣ ↦
      pullUnits (𝟙 a.left) x * pullUnits (testPoint a) (c.scalar α))
    simp only [pullUnits_id]
    exact (Equiv.mulRight (pullUnits (testPoint a) (c.scalar α))).bijective

/-- The n-simplices of Delta[1] with both constant simplices identified. -/
private def Circle (n : SimplexCategoryᵒᵖ) :=
  {f : Fin (n.unop.len + 1) →o ℕ // f 0 = 0 ∧ ∀ i, f i ≤ 1}

private instance (n : SimplexCategoryᵒᵖ) : Finite (Circle n) :=
  Finite.of_injective
    (fun (s : Circle n) i ↦ (⟨s.val i, Nat.lt_succ_of_le (s.property.2 i)⟩ : Fin 2))
    (fun _ _ h ↦ Subtype.ext (OrderHom.ext _ _ (funext fun i ↦
      congrArg Fin.val (congrFun h i))))

private def circleMap {n m : SimplexCategoryᵒᵖ} (a : n ⟶ m) (s : Circle n) : Circle m :=
  ⟨{ toFun := fun i ↦ s.val (a.unop.toOrderHom i) - s.val (a.unop.toOrderHom 0)
     monotone' := fun _ _ h ↦ Nat.sub_le_sub_right
       (s.val.monotone (a.unop.toOrderHom.monotone h)) _ },
    Nat.sub_self _, fun _ ↦ (Nat.sub_le ..).trans (s.property.2 _)⟩

private def turn {n m : SimplexCategoryᵒᵖ} (a : n ⟶ m) (s : Circle n) : ℕ :=
  s.val (a.unop.toOrderHom 0)

private lemma circleMap_id {n : SimplexCategoryᵒᵖ} (s : Circle n) :
    circleMap (𝟙 n) s = s := by
  apply Subtype.ext
  ext i
  change s.val i - s.val 0 = s.val i
  rw [s.property.1, Nat.sub_zero]

private lemma circleMap_comp {n m k : SimplexCategoryᵒᵖ}
    (a : n ⟶ m) (b : m ⟶ k) (s : Circle n) :
    circleMap (a ≫ b) s = circleMap b (circleMap a s) := by
  apply Subtype.ext
  ext i
  change s.val (a.unop.toOrderHom (b.unop.toOrderHom i)) -
      s.val (a.unop.toOrderHom (b.unop.toOrderHom 0)) =
    (s.val (a.unop.toOrderHom (b.unop.toOrderHom i)) - turn a s) -
      (s.val (a.unop.toOrderHom (b.unop.toOrderHom 0)) - turn a s)
  have h := s.val.monotone (a.unop.toOrderHom.monotone
    (Fin.zero_le (b.unop.toOrderHom 0)))
  dsimp [turn]
  omega

private lemma turn_comp {n m k : SimplexCategoryᵒᵖ} (a : n ⟶ m) (b : m ⟶ k)
    (s : Circle n) : turn (a ≫ b) s = turn a s + turn b (circleMap a s) := by
  change s.val (a.unop.toOrderHom (b.unop.toOrderHom 0)) =
    s.val (a.unop.toOrderHom 0) +
      (s.val (a.unop.toOrderHom (b.unop.toOrderHom 0)) - s.val (a.unop.toOrderHom 0))
  have h := s.val.monotone (a.unop.toOrderHom.monotone
    (Fin.zero_le (b.unop.toOrderHom 0)))
  omega

private abbrev circleRing (R : Type u) [CommRing R] (n : SimplexCategoryᵒᵖ) :=
  ULift.{u} (Circle n) → R

private def circleRingMap (R : Type u) [CommRing R] {n m : SimplexCategoryᵒᵖ}
    (a : n ⟶ m) : circleRing R m →+* circleRing R n :=
  RingHom.pi fun s ↦ Pi.evalRingHom _ ⟨circleMap a s.down⟩

private noncomputable abbrev circleOver (R : Type u) [CommRing R] :
    SimplicialObject (Over (Spec (.of R))) where
  obj n := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R (circleRing R n))))
  map a := Over.homMk (Spec.map (CommRingCat.ofHom (circleRingMap R a))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    rfl)
  map_id n := by
    apply Over.OverMorphism.ext
    change Spec.map _ = 𝟙 _
    rw [← Spec.map_id]
    congr 1
    ext x s
    exact congrArg (fun i ↦ x ⟨i⟩) (circleMap_id s.down)
  map_comp a b := by
    apply Over.OverMorphism.ext
    change Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext x s
    exact congrArg (fun i ↦ x ⟨i⟩) (circleMap_comp a b s.down)

private noncomputable abbrev component (R : Type u) [CommRing R] {n : SimplexCategoryᵒᵖ}
    (s : Circle n) : Spec (.of R) ⟶ Spec (.of (circleRing R n)) :=
  Spec.map (CommRingCat.ofHom (Pi.evalRingHom _ ⟨s⟩))

@[simp] private lemma component_over (R : Type u) [CommRing R] {n : SimplexCategoryᵒᵖ}
    (s : Circle n) : component R s ≫ ((circleOver R).obj n).hom = 𝟙 _ := by
  change Spec.map _ ≫ Spec.map _ = 𝟙 _
  rw [← Spec.map_comp, ← Spec.map_id]
  rfl

private lemma component_map (R : Type u) [CommRing R] {n m : SimplexCategoryᵒᵖ}
    (a : n ⟶ m) (s : Circle n) :
    component R s ≫ ((circleOver R).map a).left = component R (circleMap a s) := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  rfl

private lemma circle_proper (R : Type u) [CommRing R] (n : SimplexCategoryᵒᵖ) :
    IsProper ((circleOver R).obj n).hom := by
  have : IsFinite ((circleOver R).obj n).hom := by
    change IsFinite (Spec.map _)
    rw [IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
    infer_instance
  infer_instance

private lemma circle_smooth (R : Type u) [CommRing R] (n : SimplexCategoryᵒᵖ) :
    Smooth ((circleOver R).obj n).hom := by
  change Smooth (Spec.map _)
  rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom, RingHom.smooth_algebraMap]
  have : Algebra.Etale R (circleRing R n) := inferInstance
  infer_instance


private noncomputable abbrev circleBase (R : Type u) [CommRing R] [IsDomain R] :=
  genericFiber (circleOver R)

private noncomputable abbrev circleProjection (R : Type u) [CommRing R] [IsDomain R] :=
  genericProjection (circleOver R)

private noncomputable def baseProjection (R : Type u) [CommRing R] [IsDomain R]
    (n : SimplexCategoryᵒᵖ) : (circleBase R).obj n ⟶ Spec (.of (FractionRing R)) :=
  pullback.snd _ (genericPoint R)

@[simp] private lemma baseProjection_map (R : Type u) [CommRing R] [IsDomain R]
    {n m : SimplexCategoryᵒᵖ} (a : n ⟶ m) :
    (circleBase R).map a ≫ baseProjection R m = baseProjection R n :=
  pullback.lift_snd _ _ _

private noncomputable def componentK (R : Type u) [CommRing R] [IsDomain R]
    {n : SimplexCategoryᵒᵖ} (s : Circle n) :
    Spec (.of (FractionRing R)) ⟶ (circleBase R).obj n :=
  pullback.lift (genericPoint R ≫ component R s) (𝟙 _) (by
    rw [Category.assoc, component_over, Category.comp_id, Category.id_comp])

@[simp] private lemma componentK_projection (R : Type u) [CommRing R] [IsDomain R]
    {n : SimplexCategoryᵒᵖ} (s : Circle n) :
    componentK R s ≫ (circleProjection R).app n = genericPoint R ≫ component R s :=
  pullback.lift_fst _ _ _

@[simp] private lemma componentK_base (R : Type u) [CommRing R] [IsDomain R]
    {n : SimplexCategoryᵒᵖ} (s : Circle n) :
    componentK R s ≫ baseProjection R n = 𝟙 _ :=
  pullback.lift_snd _ _ _

private lemma componentK_map (R : Type u) [CommRing R] [IsDomain R]
    {n m : SimplexCategoryᵒᵖ} (a : n ⟶ m) (s : Circle n) :
    componentK R s ≫ (circleBase R).map a = componentK R (circleMap a s) := by
  apply pullback.hom_ext
  · change (componentK R s ≫ (circleBase R).map a) ≫ (circleProjection R).app m =
      componentK R (circleMap a s) ≫ (circleProjection R).app m
    rw [Category.assoc, (circleProjection R).naturality, ← Category.assoc,
      componentK_projection, componentK_projection]
    change (genericPoint R ≫ component R s) ≫ ((circleOver R).map a).left =
      genericPoint R ≫ component R (circleMap a s)
    rw [Category.assoc, component_map]
  · change (componentK R s ≫ (circleBase R).map a) ≫ baseProjection R m =
      componentK R (circleMap a s) ≫ baseProjection R m
    rw [Category.assoc, baseProjection_map, componentK_base, componentK_base]

private def markRing (R : Type u) [CommRing R] {n m : SimplexCategoryᵒᵖ}
    (a : n ⟶ m) : circleRing R n := fun s ↦ (turn a s.down : R)

private lemma markRing_comp (R : Type u) [CommRing R] {n m k : SimplexCategoryᵒᵖ}
    (a : n ⟶ m) (b : m ⟶ k) :
    markRing R (a ≫ b) = markRing R a + circleRingMap R a (markRing R b) := by
  funext index
  let s := index.down
  change (turn (a ≫ b) s : R) = (turn a s : R) + (turn b (circleMap a s) : R)
  rw [turn_comp, Nat.cast_add]

private lemma markRing_orthogonal (R : Type u) [CommRing R] {n m k : SimplexCategoryᵒᵖ}
    (a : n ⟶ m) (b : m ⟶ k) :
    markRing R a * circleRingMap R a (markRing R b) = 0 := by
  funext index
  let s := index.down
  change (turn a s : R) * (turn b (circleMap a s) : R) = 0
  have hb : turn (a ≫ b) s ≤ 1 := s.property.2 _
  rw [turn_comp] at hb
  rcases show turn a s = 0 ∨ turn b (circleMap a s) = 0 by omega with h | h <;> simp [h]

/-- The first projection, with its target written as an affine scheme. -/
private noncomputable def projectionToSpec (R : Type u) [CommRing R] [IsDomain R]
    (n : SimplexCategoryᵒᵖ) : (circleBase R).obj n ⟶ Spec (.of (circleRing R n)) :=
  (circleProjection R).app n

private noncomputable def genericSections (R : Type u) [CommRing R] [IsDomain R]
    (n : SimplexCategoryᵒᵖ) : circleRing R n →+* Γ((circleBase R).obj n, ⊤) :=
  (projectionToSpec R n).appTop.hom.comp (Scheme.ΓSpecIso (.of (circleRing R n))).inv.hom

private lemma genericSections_map (R : Type u) [CommRing R] [IsDomain R]
    {n m : SimplexCategoryᵒᵖ} (a : n ⟶ m) (f : circleRing R m) :
    ((circleBase R).map a).appTop.hom (genericSections R m f) =
      genericSections R n (circleRingMap R a f) := by
  let ψ := CommRingCat.ofHom (circleRingMap R a)
  have h : (circleBase R).map a ≫ projectionToSpec R m =
      projectionToSpec R n ≫ Spec.map ψ := (circleProjection R).naturality a
  have hn := congrArg Scheme.Hom.appTop h
  simp only [Scheme.Hom.comp_appTop] at hn
  have hs := Scheme.ΓSpecIso_inv_naturality ψ
  change ((Scheme.ΓSpecIso _).inv ≫
      (projectionToSpec R m).appTop ≫ ((circleBase R).map a).appTop) f =
    (ψ ≫ (Scheme.ΓSpecIso _).inv ≫ (projectionToSpec R n).appTop) f
  rw [hn, ← Category.assoc, ← hs, Category.assoc]

private noncomputable def marker (R : Type u) [CommRing R] [IsDomain R]
    {n m : SimplexCategoryᵒᵖ} (a : n ⟶ m) : Γ((circleBase R).obj n, ⊤) :=
  genericSections R n (markRing R a)

private lemma marker_id (R : Type u) [CommRing R] [IsDomain R] (n : SimplexCategoryᵒᵖ) :
    marker R (𝟙 n) = 0 := by
  have h : markRing R (𝟙 n) = 0 := by
    funext index
    let s := index.down
    change (s.val 0 : R) = 0
    simp [s.property.1]
  simp [marker, h]

private lemma marker_idempotent (R : Type u) [CommRing R] [IsDomain R]
    {n m : SimplexCategoryᵒᵖ} (a : n ⟶ m) :
    marker R a * marker R a = marker R a := by
  have h : markRing R a * markRing R a = markRing R a := by
    funext index
    let s := index.down
    change (turn a s : R) * (turn a s : R) = (turn a s : R)
    have hb : turn a s ≤ 1 := s.property.2 _
    rcases show turn a s = 0 ∨ turn a s = 1 by omega with h | h <;> simp [h]
  rw [marker, ← map_mul, h]

private lemma marker_on_component (R : Type u) [CommRing R] [IsDomain R]
    {n m : SimplexCategoryᵒᵖ} (a : n ⟶ m) (s : Circle n) :
    (componentK R s).appTop.hom (marker R a) = (turn a s : Γ(Spec (.of (FractionRing R)), ⊤)) := by
  have hp : componentK R s ≫ projectionToSpec R n = genericPoint R ≫ component R s :=
    componentK_projection R s
  have h := congrArg Scheme.Hom.appTop hp
  simp only [Scheme.Hom.comp_appTop] at h
  have H := Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (Pi.evalRingHom (fun _ : ULift.{u} (Circle n) ↦ R) ⟨s⟩))
  change ((Scheme.ΓSpecIso _).inv ≫
      (projectionToSpec R n).appTop ≫ (componentK R s).appTop) (markRing R a) = _
  rw [h, ← Category.assoc, ← H, Category.assoc]
  change ((Scheme.ΓSpecIso (.of R)).inv ≫ (genericPoint R).appTop) (turn a s : R) = _
  exact map_natCast _ _

private def interpolate {A : Type u} [CommRing A] (e : A) (he : e * e = e) (z : Aˣ) : Aˣ :=
  let a := 1 - e + e * (z : A)
  let b := 1 - e + e * (↑z⁻¹ : A)
  have hab : a * b = 1 := by
    have horth : e * (1 - e) = 0 := by linear_combination -he
    have hcomp : (1 - e) * (1 - e) = 1 - e := by linear_combination he
    calc
      a * b = (1 - e) * (1 - e) + e * (1 - e) * (z : A) +
          e * (1 - e) * (↑z⁻¹ : A) + (e * e) * ((z : A) * (↑z⁻¹ : A)) := by
        dsimp [a, b]
        ring
      _ = 1 := by rw [horth, hcomp, he, z.mul_inv]; ring
  ⟨a, b, hab, (mul_comm b a).trans hab⟩

private noncomputable def circleCocycle (R : Type u) [CommRing R] [IsDomain R]
    (z : Γ(Spec (.of (FractionRing R)), ⊤)ˣ) : FrameCocycle (circleBase R) where
  scalar {n m} a := interpolate (marker R a) (marker_idempotent R a)
    (pullUnits (baseProjection R n) z)
  scalar_id n := by
    apply Units.ext
    change 1 - marker R (𝟙 n) + marker R (𝟙 n) * _ = 1
    rw [marker_id]
    ring
  scalar_comp {n m k} a b := by
    apply Units.ext
    let e := marker R a
    let f := ((circleBase R).map a).appTop.hom (marker R b)
    let q := (pullUnits (baseProjection R n) z : Γ((circleBase R).obj n, ⊤))
    have hz : pullUnits ((circleBase R).map a) (pullUnits (baseProjection R m) z) =
        pullUnits (baseProjection R n) z := by
      rw [← pullUnits_comp, baseProjection_map]
    have hadd : marker R (a ≫ b) = e + f := by
      simp only [marker, markRing_comp, map_add, e, f, genericSections_map]
    have hmul : e * f = 0 := by
      simp only [e, f, marker, genericSections_map, ← map_mul, markRing_orthogonal, map_zero]
    change 1 - marker R (a ≫ b) + marker R (a ≫ b) * q =
      (1 - e + e * q) * (((circleBase R).map a).appTop.hom
        (1 - marker R b + marker R b * (pullUnits (baseProjection R m) z : _)))
    have hz' := congrArg Units.val hz
    change ((circleBase R).map a).appTop.hom (↑(pullUnits (baseProjection R m) z)) = q at hz'
    simp only [map_add, map_sub, map_one, map_mul, hadd, hz']
    change 1 - (e + f) + (e + f) * q = (1 - e + e * q) * (1 - f + f * q)
    linear_combination -(q - 1)^2 * hmul

private lemma componentK_cocycle (R : Type u) [CommRing R] [IsDomain R]
    (z : Γ(Spec (.of (FractionRing R)), ⊤)ˣ) {n m : SimplexCategoryᵒᵖ}
    (a : n ⟶ m) (s : Circle n) :
    pullUnits (componentK R s) ((circleCocycle R z).scalar a) = z ^ turn a s := by
  apply Units.ext
  have h := pullUnits_comp (componentK R s) (baseProjection R n) z
  rw [componentK_base, pullUnits_id] at h
  have h' := congrArg Units.val h
  change (z : Γ(Spec (.of (FractionRing R)), ⊤)) =
    (componentK R s).appTop.hom (↑(pullUnits (baseProjection R n) z)) at h'
  change (componentK R s).appTop.hom
    (1 - marker R a + marker R a * (pullUnits (baseProjection R n) z : _)) = _
  rw [map_add, map_sub, map_one, map_mul, ← h', marker_on_component]
  have hb : turn a s ≤ 1 := s.property.2 _
  rcases show turn a s = 0 ∨ turn a s = 1 by omega with h | h <;> simp [h]


private abbrev vertexDegree := op (SimplexCategory.mk 0)
private abbrev edgeDegree := op (SimplexCategory.mk 1)

private def vertex : Circle vertexDegree :=
  ⟨OrderHom.const _ 0, rfl, fun _ ↦ Nat.zero_le _⟩

private def edge : Circle edgeDegree :=
  ⟨⟨Fin.val, fun _ _ h ↦ h⟩, rfl, fun i ↦ Nat.le_of_lt_succ i.isLt⟩

private def face (i : Fin 2) : edgeDegree ⟶ vertexDegree :=
  (SimplexCategory.const vertexDegree.unop edgeDegree.unop i).op

private lemma circleMap_face (i : Fin 2) : circleMap (face i) edge = vertex := by
  apply Subtype.ext
  ext j
  have hj : j = 0 := Fin.eq_zero j
  subst j
  exact (circleMap (face i) edge).property.1

private noncomputable def rTest (R : Type u) [CommRing R]
    {n : SimplexCategoryᵒᵖ} (s : Circle n) : Test (circleOver R ⋙ Over.forget _) :=
  ⟨Spec (.of R), n, component R s⟩

private noncomputable def kTest (R : Type u) [CommRing R] [IsDomain R]
    {n : SimplexCategoryᵒᵖ} (s : Circle n) : Test (circleBase R) :=
  ⟨Spec (.of (FractionRing R)), n, componentK R s⟩

private noncomputable def rFace (R : Type u) [CommRing R] (i : Fin 2) :
    rTest R edge ⟶ rTest R vertex :=
  ⟨𝟙 _, face i, by
    change 𝟙 _ ≫ component R vertex = component R edge ≫ ((circleOver R).map (face i)).left
    rw [Category.id_comp, component_map, circleMap_face]⟩

private noncomputable def kFace (R : Type u) [CommRing R] [IsDomain R] (i : Fin 2) :
    kTest R edge ⟶ kTest R vertex :=
  ⟨𝟙 _, face i, by
    change 𝟙 _ ≫ componentK R vertex = componentK R edge ≫ (circleBase R).map (face i)
    rw [Category.id_comp, componentK_map, circleMap_face]⟩

private noncomputable abbrev restrictTests (R : Type u) [CommRing R] [IsDomain R] :=
  Comma.mapRight (𝟭 Scheme.{u}) (circleProjection R)

private noncomputable def restrictComponent (R : Type u) [CommRing R] [IsDomain R]
    {n : SimplexCategoryᵒᵖ} (s : Circle n) :
    (restrictTests R).obj (kTest R s) ⟶ rTest R s :=
  ⟨genericPoint R, 𝟙 _, by
    change genericPoint R ≫ component R s = (componentK R s ≫ (circleProjection R).app n) ≫ (circleOver R ⋙ Over.forget _).map (𝟙 n)
    rw [CategoryTheory.Functor.map_id, Category.comp_id, componentK_projection]⟩

private lemma restrictFace (R : Type u) [CommRing R] [IsDomain R] (i : Fin 2) :
    (restrictTests R).map (kFace R i) ≫ restrictComponent R vertex =
      restrictComponent R edge ≫ rFace R i := by
  apply Comma.hom_ext
  · change 𝟙 _ ≫ genericPoint R = genericPoint R ≫ 𝟙 _
    simp
  · change face i ≫ 𝟙 _ = 𝟙 _ ≫ face i
    simp

private lemma frame_on_local_spec {R : Type u} [CommRing R] [IsLocalRing R]
    {X : SimplicialObject Scheme.{u}} (L : Frames X) (a : Test X)
    (e : a.left = Spec (.of R)) : Nonempty (L.presheaf.obj (op a)) := by
  rcases a with ⟨T, n, h⟩
  change T = Spec (.of R) at e
  subst T
  obtain ⟨U, hU, ⟨x⟩⟩ := L.locally_nonempty ⟨Spec (.of R), n, h⟩ (IsLocalRing.closedPoint R)
  have ht : U = ⊤ := (IsLocalRing.closedPoint_mem_iff U).mp hU
  subst U
  let f : (⟨Spec (.of R), n, h⟩ : Test X) ⟶
      ⟨(⊤ : (Spec (.of R)).Opens).toScheme, n, (⊤ : (Spec (.of R)).Opens).ι ≫ h⟩ :=
    ⟨(Spec (.of R)).topIso.inv, 𝟙 _, by
      change (Spec (.of R)).topIso.inv ≫ (⊤ : (Spec (.of R)).Opens).ι ≫ h =
        h ≫ X.map (𝟙 _)
      rw [← Category.assoc, Scheme.toIso_inv_ι, Category.id_comp, X.map_id, Category.comp_id]⟩
  exact ⟨L.presheaf.map f.op x⟩

private lemma kFace_act (R : Type u) [CommRing R] [IsDomain R]
    (z : Γ(Spec (.of (FractionRing R)), ⊤)ˣ) (i : Fin 2)
    (w : Γ(Spec (.of (FractionRing R)), ⊤)ˣ) :
    (circleCocycle R z).presheaf.map (kFace R i).op w = w * z ^ i.val := by
  change pullUnits (𝟙 _) w * pullUnits (componentK R edge)
    ((circleCocycle R z).scalar (face i)) = _
  rw [pullUnits_id, componentK_cocycle]
  rfl

private lemma monodromy_lifts (R : Type u) [CommRing R] [IsDomain R] [IsLocalRing R]
    (z : Γ(Spec (.of (FractionRing R)), ⊤)ˣ)
    (L : Frames (circleOver R ⋙ Over.forget _))
    (h : RestrictsTo (circleProjection R) L (circleCocycle R z).toFrames) :
    ∃ v : Γ(Spec (.of R), ⊤)ˣ, pullUnits (genericPoint R) v = z := by
  obtain ⟨e, he⟩ := h
  obtain ⟨x⟩ := frame_on_local_spec L (rTest R vertex) rfl
  let M := (circleCocycle R z).toFrames
  obtain ⟨v, hv, _⟩ := L.simply_transitive (rTest R edge)
    (L.presheaf.map (rFace R 0).op x) (L.presheaf.map (rFace R 1).op x)
  let w : Γ(Spec (.of (FractionRing R)), ⊤)ˣ :=
    e.hom.app (op (kTest R vertex))
      (L.presheaf.map (restrictComponent R vertex).op x)
  have commute (i : Fin 2) :
      e.hom.app (op (kTest R edge))
        (L.presheaf.map (restrictComponent R edge).op (L.presheaf.map (rFace R i).op x)) =
      M.presheaf.map (kFace R i).op w := by
    have hres :
        L.presheaf.map (restrictComponent R edge).op (L.presheaf.map (rFace R i).op x) =
        L.presheaf.map ((restrictTests R).map (kFace R i)).op
          (L.presheaf.map (restrictComponent R vertex).op x) := by
      simpa only [op_comp, Functor.map_comp, types_comp_apply] using
        congrArg (fun f ↦ L.presheaf.map f.op x) (restrictFace R i).symm
    rw [hres]
    exact ConcreteCategory.congr_hom (e.hom.naturality (kFace R i).op)
      (L.presheaf.map (restrictComponent R vertex).op x)
  have hcomm := congrArg
    (fun y ↦ e.hom.app (op (kTest R edge)) (L.presheaf.map (restrictComponent R edge).op y))
    hv
  change e.hom.app (op (kTest R edge)) (L.presheaf.map (restrictComponent R edge).op
      (L.act (rTest R edge) v (L.presheaf.map (rFace R 0).op x))) =
    e.hom.app (op (kTest R edge)) (L.presheaf.map (restrictComponent R edge).op
      (L.presheaf.map (rFace R 1).op x)) at hcomm
  rw [L.equivariant, he, commute, commute] at hcomm
  change pullUnits (genericPoint R) v * (show Γ(Spec (.of (FractionRing R)), ⊤)ˣ from
      (circleCocycle R z).presheaf.map (kFace R 0).op w) =
    (circleCocycle R z).presheaf.map (kFace R 1).op w at hcomm
  rw [kFace_act, kFace_act] at hcomm
  change pullUnits (genericPoint R) v * (w * z ^ (0 : ℕ)) = w * z ^ (1 : ℕ) at hcomm
  rw [pow_zero, pow_one, mul_one, mul_comm w z] at hcomm
  exact ⟨v, mul_right_cancel hcomm⟩

private lemma uniformizer_obstruction (R : Type u) [CommRing R] [IsDomain R]
    (t : R) (ht : t ≠ 0) (hnt : ¬ IsUnit t) :
    ∃ z : Γ(Spec (.of (FractionRing R)), ⊤)ˣ,
      ∀ v : Γ(Spec (.of R), ⊤)ˣ, pullUnits (genericPoint R) v ≠ z := by
  let K := FractionRing R
  have hi : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  let z0 : Kˣ := Units.mk0 (algebraMap R K t) ((map_eq_zero_iff (algebraMap R K) hi).not.mpr ht)
  let z : Γ(Spec (.of K), ⊤)ˣ :=
    Units.map (M := K) (Scheme.ΓSpecIso (.of K)).inv.hom.toMonoidHom z0
  refine ⟨z, fun v hv ↦ ?_⟩
  have eq := congrArg (fun x : Γ(Spec (.of K), ⊤)ˣ ↦ (Scheme.ΓSpecIso (.of K)).hom x.val) hv
  change ((genericPoint R).appTop ≫ (Scheme.ΓSpecIso (.of K)).hom) v.val =
    ((Scheme.ΓSpecIso (.of K)).inv ≫ (Scheme.ΓSpecIso (.of K)).hom) z0.val at eq
  rw [genericPoint, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id] at eq
  change algebraMap R K ((Scheme.ΓSpecIso (.of R)).hom v.val) = algebraMap R K t at eq
  exact hnt ((hi eq) ▸ (Units.map (N := R) (Scheme.ΓSpecIso (.of R)).hom.hom.toMonoidHom v).isUnit)

end OMA.S_mo_496422

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496422.main) := by
  intro h
  let R := PowerSeries (ULift (ZMod 2))
  let t : R := PowerSeries.X
  obtain ⟨z, hz⟩ := OMA.S_mo_496422.uniformizer_obstruction R t
    PowerSeries.X_ne_zero PowerSeries.X_irreducible.not_isUnit
  obtain ⟨L, hL⟩ := h R (OMA.S_mo_496422.circleOver R)
    (OMA.S_mo_496422.circle_smooth R) (OMA.S_mo_496422.circle_proper R)
    ((OMA.S_mo_496422.circleCocycle R z).toFrames)
  obtain ⟨v, hv⟩ := OMA.S_mo_496422.monodromy_lifts R z L hL
  exact hz v hv
