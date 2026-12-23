import Mathlib

/-!
# Images of spherical regular classes

Source: https://mathoverflow.net/questions/217681

For every dominant pivotal tensor functor F : C → D of spherical fusion
categories over the complex numbers, the induced map of complexified
Grothendieck groups satisfies
F(Ω_C) = (dim(Ω_C) / dim(Ω_D)) Ω_D, where
Ω_E = ∑_i dim(i) [i] over the simple isomorphism classes of E.

The equation below gives the coefficient at each target simple j. The
multiplicity of j in Y is dim_ℂ Hom(Y,j), by semisimplicity and Schur's lemma.

We use the finite semisimple trace presentation. The categorical trace on an
object is the ordinary trace on each of its multiplicity spaces, weighted by
the real simple dimensions. The law trace_close records evaluation of a
partial trace by closing one more strand. The two pivotal traces are required
to have the same scalar, as in the definition of sphericality. The pivotal
structure follows the double-dual presentation of MO 466781
(https://mathoverflow.net/questions/466781). The unit is among the simple
representatives, with weight one. Thus the denominator, a sum of squares
of real weights, is nonzero.

We record the part of the pivotal and functor coherence data used by the
trace argument. A linear tensor functor between finite semisimple categories
has an enriched right adjoint R. The multiplicity space at i in R(Y) is
Hom(F(i),Y). Rigidity gives the canonical projection isomorphism
R(F(X) ⊗ Y) ≅ X ⊗ R(Y). Iterating it and using the dual comparison gives
pairProj. The projection formula is a strong module structure on R.
Its naturality and coherence give proj_cup, proj_cap and proj_whisker,
since a pivotal functor transports the cup and cap through its tensorators
and dual comparison (Bruguières and Natale, arXiv:1006.0569, §5.1;
Schaumann, arXiv:1206.5716, Lemma 3.6). These diagrams concern individual maps before taking
any trace. Dominance says every target object is a retract of some F(X).
-/

namespace OMA.S_mo_217681

open CategoryTheory MonoidalCategory

section Traces
variable {C : Type} [Category C] [Preadditive C] [Linear ℂ C]

/-- Weighted trace on the spaces of simple multiplicities. -/
noncomputable def weightedTrace {n : ℕ} (S : Fin n → C) (d : Fin n → ℝ)
    {Y : C} (f : Y ⟶ Y) : ℂ :=
  ∑ i, (d i : ℂ) * LinearMap.trace ℂ (S i ⟶ Y) (Linear.rightComp ℂ (S i) f)

end Traces

section Closing
variable {C : Type} [Category C] [MonoidalCategory C]

/-- Insert a dual pair to the left of an object. -/
def insertPair {A X : C} (cup : 𝟙_ C ⟶ A ⊗ X) (Y : C) :
    Y ⟶ A ⊗ (X ⊗ Y) :=
  (λ_ Y).inv ≫ cup ▷ Y ≫ (α_ A X Y).hom

/-- Remove a dual pair from the left of an object. -/
def removePair {A X : C} (cap : A ⊗ X ⟶ 𝟙_ C) (Y : C) :
    A ⊗ (X ⊗ Y) ⟶ Y :=
  (α_ A X Y).inv ≫ cap ▷ Y ≫ (λ_ Y).hom

/-- Partial pivotal trace over the left tensor factor. -/
def closePair {A X Y : C} (cup : 𝟙_ C ⟶ A ⊗ X) (cap : A ⊗ X ⟶ 𝟙_ C)
    (f : X ⊗ Y ⟶ X ⊗ Y) : Y ⟶ Y :=
  insertPair cup Y ≫ A ◁ f ≫ removePair cap Y

end Closing

local instance {C : Type} [Category C] [Abelian C] : Limits.HasFiniteBiproducts C :=
  Abelian.hasFiniteBiproducts

section Pivotal
variable {C : Type} [Category C] [MonoidalCategory C] [RigidCategory C]

abbrev chosenDual (X : C) : C := Xᘁ

abbrev doubleDual (X : C) : C := chosenDual (chosenDual X)

noncomputable def doubleMate {X Y : C} (f : X ⟶ Y) : doubleDual X ⟶ doubleDual Y :=
  rightAdjointMate (rightAdjointMate f)

noncomputable def dualUnitIso : chosenDual (𝟙_ C) ≅ 𝟙_ C :=
  rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit

noncomputable def doubleDualUnitHom : doubleDual (𝟙_ C) ⟶ 𝟙_ C :=
  @rightAdjointMate C _ _ (𝟙_ C) (chosenDual (𝟙_ C)) (RightRigidCategory.rightDual _)
      (RightRigidCategory.rightDual _) (dualUnitIso (C := C)).inv ≫ dualUnitIso.hom

noncomputable def doubleDualTensorHom (X Y : C) :
    doubleDual (X ⊗ Y) ⟶ doubleDual X ⊗ doubleDual Y :=
  rightAdjointMate (rightDualTensorIso X Y).inv ≫ (rightDualTensorIso (chosenDual Y) (chosenDual X)).hom

/-- A pivotal structure is a monoidal natural isomorphism to the double dual. -/
structure PivotalStructure where
  j : ∀ X : C, X ≅ doubleDual X
  naturality : ∀ (X Y : C) (f : X ⟶ Y), f ≫ (j Y).hom = (j X).hom ≫ doubleMate f
  tensor : ∀ X Y, (j (X ⊗ Y)).hom ≫ doubleDualTensorHom X Y = (j X).hom ⊗ₘ (j Y).hom
  unit : (j (𝟙_ C)).hom ≫ doubleDualUnitHom = 𝟙 (𝟙_ C)

noncomputable def pivotalCup (p : PivotalStructure (C := C)) (X : C) :
    𝟙_ C ⟶ chosenDual X ⊗ X :=
  η_ (chosenDual X) (doubleDual X) ≫ chosenDual X ◁ (p.j X).inv

noncomputable def pivotalCap (X : C) : chosenDual X ⊗ X ⟶ 𝟙_ C :=
  ε_ X (chosenDual X)

noncomputable def oppositePivotalTrace (p : PivotalStructure (C := C)) {X : C}
    (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X (chosenDual X) ≫ (f ≫ (p.j X).hom) ▷ chosenDual X ≫ ε_ (chosenDual X) (doubleDual X)

end Pivotal

/-- Finite semisimple spherical trace data over the complex numbers. -/
structure SphericalFusion (C : Type) [Category C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [RigidCategory C] where
  count : ℕ
  simple : Fin count → C
  simple_complete : ∀ X : C, Simple X ↔ ∃ i, Nonempty (X ≅ simple i)
  simple_distinct : ∀ i j, Nonempty (simple i ≅ simple j) → i = j
  semisimple : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C),
    (∀ i, Simple (S i)) ∧ Nonempty (X ≅ Limits.biproduct S)
  finiteHom : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)
  simpleHom : ∀ i j, Module.finrank ℂ (simple i ⟶ simple j) = if i = j then 1 else 0
  unitIndex : Fin count
  unitIso : simple unitIndex ≅ 𝟙_ C
  weight : Fin count → ℝ
  unit_weight : weight unitIndex = 1
  pivotal : PivotalStructure (C := C)
  unit_scalar : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ a : ℂ, f = a • 𝟙 (𝟙_ C)
  trace_pivotal : ∀ (X : C) (f : X ⟶ X),
    pivotalCup pivotal X ≫ chosenDual X ◁ f ≫ pivotalCap X =
      weightedTrace simple weight f • 𝟙 (𝟙_ C)
  trace_spherical : ∀ (X : C) (f : X ⟶ X),
    oppositePivotalTrace pivotal f = weightedTrace simple weight f • 𝟙 (𝟙_ C)
  trace_close : ∀ (X Y : C) (f : X ⊗ Y ⟶ X ⊗ Y),
    weightedTrace simple weight f =
      weightedTrace simple weight (closePair (pivotalCup pivotal X) (pivotalCap X) f)

section
variable {C : Type} [Category C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]

abbrev SphericalFusion.dual (_ : SphericalFusion C) (X : C) := chosenDual X

noncomputable abbrev SphericalFusion.cup (c : SphericalFusion C) (X : C) :=
  pivotalCup c.pivotal X

noncomputable abbrev SphericalFusion.cap (_ : SphericalFusion C) (X : C) :=
  pivotalCap X

end

section
variable {C D : Type} [Category C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [Category D] [Abelian D] [Linear ℂ D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D]

/-- Pivotal tensor functor in projection-formula data. -/
structure PivotalTensor (c : SphericalFusion C) (d : SphericalFusion D) where
  F : C ⥤ D
  monoidal : F.Monoidal
  linear : F.Linear ℂ
  dualIso : ∀ X, F.obj (c.dual X) ≅ d.dual (F.obj X)
  map_cup :
    letI := monoidal
    ∀ X, Functor.LaxMonoidal.ε F ≫ F.map (c.cup X) ≫
      Functor.OplaxMonoidal.δ F (c.dual X) X ≫ (dualIso X).hom ▷ F.obj X = d.cup (F.obj X)
  map_cap :
    letI := monoidal
    ∀ X, (dualIso X).hom ▷ F.obj X ≫ d.cap (F.obj X) =
      Functor.LaxMonoidal.μ F (c.dual X) X ≫ F.map (c.cap X) ≫ Functor.OplaxMonoidal.η F
  R : D ⥤ C
  rightLinear : R.Linear ℂ
  adj : ∀ X Y, (F.obj X ⟶ Y) ≃ₗ[ℂ] (X ⟶ R.obj Y)
  adj_left : ∀ {X X' Y} (f : X' ⟶ X) (g : F.obj X ⟶ Y),
    adj X' Y (F.map f ≫ g) = f ≫ adj X Y g
  adj_right : ∀ {X Y Y'} (f : F.obj X ⟶ Y) (g : Y ⟶ Y'),
    adj X Y' (f ≫ g) = adj X Y f ≫ R.map g
  proj : ∀ X Y, R.obj (F.obj X ⊗ Y) ≅ X ⊗ R.obj Y
  pairProj : ∀ X Y,
    R.obj (d.dual (F.obj X) ⊗ (F.obj X ⊗ Y)) ≅ c.dual X ⊗ (X ⊗ R.obj Y)
  proj_cup : ∀ X Y,
    R.map (insertPair (d.cup (F.obj X)) Y) ≫ (pairProj X Y).hom =
      insertPair (c.cup X) (R.obj Y)
  proj_cap : ∀ X Y,
    (pairProj X Y).hom ≫ removePair (c.cap X) (R.obj Y) =
      R.map (removePair (d.cap (F.obj X)) Y)
  proj_whisker : ∀ X Y (f : F.obj X ⊗ Y ⟶ F.obj X ⊗ Y),
    R.map (d.dual (F.obj X) ◁ f) ≫ (pairProj X Y).hom =
      (pairProj X Y).hom ≫ c.dual X ◁ ((proj X Y).inv ≫ R.map f ≫ (proj X Y).hom)

/-- The complex dimension of the spherical regular class. -/
noncomputable def globalDim (c : SphericalFusion C) : ℂ :=
  ∑ i, (c.weight i : ℂ) ^ 2

/-- Dominance in a semisimple category is the retract form of the subobject condition. -/
def Dominant {c : SphericalFusion C} {d : SphericalFusion D} (P : PivotalTensor c d) : Prop :=
  ∀ Y, ∃ (X : C) (i : Y ⟶ P.F.obj X) (p : P.F.obj X ⟶ Y), i ≫ p = 𝟙 Y

theorem main : ∀ (C D : Type) [Category.{0} C] [Abelian C] [Linear ℂ C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
    [Category.{0} D] [Abelian D] [Linear ℂ D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D]
    (c : SphericalFusion C) (d : SphericalFusion D) (P : PivotalTensor c d)
    (hP : Dominant P) (j : Fin d.count),
    (∑ i, (c.weight i : ℂ) * (Module.finrank ℂ (P.F.obj (c.simple i) ⟶ d.simple j) : ℂ)) =
      (globalDim c / globalDim d) * (d.weight j : ℂ) := by
  sorry

end

end OMA.S_mo_217681
