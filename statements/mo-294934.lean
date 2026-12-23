import Mathlib

/-!
# Derived invariance of the dg algebra induced by a dg module map `M → A`

Source: https://mathoverflow.net/questions/294934

Let `A` be an associative (not necessarily unital) differential graded algebra over a
commutative ring `R`, and let `M` be a right dg `A`-module. Given a morphism of right
dg `A`-modules `f : M → A`, `M` becomes an associative (not necessarily unital) dg
`R`-algebra with multiplication `m₁ * m₂ := m₁ ◁ f m₂`.

If `f, g : M → A` are two morphisms of right dg `A`-modules that become equal in the
derived category of right dg `A`-modules (the localization of right dg `A`-modules at
quasi-isomorphisms), then the resulting dg algebra structures on `M` are
quasi-isomorphic (connected by a finite zig-zag of quasi-isomorphisms of dg algebras).
-/

namespace OMA.S_mo_294934

open CategoryTheory

universe u

/-- A cochain complex of `R`-modules represented as an internally `ℤ`-graded `R`-module
equipped with a degree `+1` differential `d` satisfying `d ∘ d = 0`. -/
structure DGComplex (R : Type u) [CommRing R] where
  carrier : Type u
  addCommGroup : AddCommGroup carrier
  module : Module R carrier
  piece : ℤ → Submodule R carrier
  isInternal : DirectSum.IsInternal piece
  d : carrier →ₗ[R] carrier
  d_mem : ∀ (n : ℤ) (x : carrier), x ∈ piece n → d x ∈ piece (n + 1)
  d_d : ∀ x : carrier, d (d x) = 0

instance instAddCommGroupDGComplex {R : Type u} [CommRing R] (C : DGComplex R) :
    AddCommGroup C.carrier :=
  C.addCommGroup

instance instModuleDGComplex {R : Type u} [CommRing R] (C : DGComplex R) :
    Module R C.carrier :=
  C.module

/-- The submodule of degree-`n` cocycles of a cochain complex `C`. -/
def cocycles {R : Type u} [CommRing R] (C : DGComplex R) (n : ℤ) :
    Submodule R C.carrier where
  carrier := {x | x ∈ C.piece n ∧ C.d x = 0}
  add_mem' := fun hx hy => ⟨(C.piece n).add_mem hx.1 hy.1, by simp [hx.2, hy.2]⟩
  zero_mem' := ⟨(C.piece n).zero_mem, map_zero C.d⟩
  smul_mem' := fun r _ hx => ⟨(C.piece n).smul_mem r hx.1, by simp [hx.2]⟩

/-- The submodule of degree-`n` coboundaries inside `cocycles C n`. -/
def coboundaries {R : Type u} [CommRing R] (C : DGComplex R) (n : ℤ) :
    Submodule R (cocycles C n) where
  carrier := {x | ∃ y ∈ C.piece (n - 1), C.d y = x.1}
  add_mem' := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨y₁, hy₁, h₁⟩ ⟨y₂, hy₂, h₂⟩
    exact ⟨y₁ + y₂, (C.piece (n - 1)).add_mem hy₁ hy₂, by simp [h₁, h₂]⟩
  zero_mem' := ⟨0, (C.piece (n - 1)).zero_mem, map_zero C.d⟩
  smul_mem' := by
    rintro r ⟨a, ha⟩ ⟨y, hy, h⟩
    exact ⟨r • y, (C.piece (n - 1)).smul_mem r hy, by simp [h]⟩

/-- The `n`-th cohomology `R`-module of `C`. -/
abbrev Cohomology {R : Type u} [CommRing R] (C : DGComplex R) (n : ℤ) : Type u :=
  cocycles C n ⧸ coboundaries C n

/-- The map induced on degree-`n` cocycles by a degree-`0` chain map. -/
def cocyclesMap {R : Type u} [CommRing R] {C D : DGComplex R}
    (f : C.carrier →ₗ[R] D.carrier)
    (hf_piece : ∀ (n : ℤ) (x : C.carrier), x ∈ C.piece n → f x ∈ D.piece n)
    (hf_d : ∀ x : C.carrier, f (C.d x) = D.d (f x)) (n : ℤ) :
    cocycles C n →ₗ[R] cocycles D n where
  toFun x := ⟨f x.1, hf_piece n x.1 x.2.1, by rw [← hf_d, x.2.2, map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add f _ _)
  map_smul' _ _ := Subtype.ext (map_smul f _ _)

/-- The map induced on degree-`n` cohomology by a degree-`0` chain map. -/
def cohomologyMap {R : Type u} [CommRing R] {C D : DGComplex R}
    (f : C.carrier →ₗ[R] D.carrier)
    (hf_piece : ∀ (n : ℤ) (x : C.carrier), x ∈ C.piece n → f x ∈ D.piece n)
    (hf_d : ∀ x : C.carrier, f (C.d x) = D.d (f x)) (n : ℤ) :
    Cohomology C n →ₗ[R] Cohomology D n :=
  Submodule.mapQ (coboundaries C n) (coboundaries D n)
    (cocyclesMap f hf_piece hf_d n) (by
      rintro ⟨x, hx⟩ ⟨y, hy, hxy⟩
      exact ⟨f y, hf_piece (n - 1) y hy, by rw [← hf_d, hxy]; rfl⟩)

/-- A degree-`0` chain map is a quasi-isomorphism if it induces a bijection on `Cohomology _ n`
for every `n : ℤ`. -/
def IsQuasiIsoMap {R : Type u} [CommRing R] {C D : DGComplex R}
    (f : C.carrier →ₗ[R] D.carrier)
    (hf_piece : ∀ (n : ℤ) (x : C.carrier), x ∈ C.piece n → f x ∈ D.piece n)
    (hf_d : ∀ x : C.carrier, f (C.d x) = D.d (f x)) : Prop :=
  ∀ n : ℤ, Function.Bijective (cohomologyMap f hf_piece hf_d n)

/-- An associative (not necessarily unital) differential graded `R`-algebra. -/
structure DGAlgebra (R : Type u) [CommRing R] extends DGComplex R where
  mul : carrier →ₗ[R] carrier →ₗ[R] carrier
  mul_assoc : ∀ a b c : carrier, mul (mul a b) c = mul a (mul b c)
  mul_mem : ∀ (p q : ℤ) (a b : carrier), a ∈ piece p → b ∈ piece q → mul a b ∈ piece (p + q)
  d_mul : ∀ (p : ℤ) (a b : carrier), a ∈ piece p →
    d (mul a b) = mul (d a) b + (p.negOnePow : ℤ) • mul a (d b)

/-- A morphism of differential graded `R`-algebras. -/
structure DGAlgHom {R : Type u} [CommRing R] (A B : DGAlgebra R) where
  toLinearMap : A.carrier →ₗ[R] B.carrier
  map_piece : ∀ (n : ℤ) (x : A.carrier), x ∈ A.piece n → toLinearMap x ∈ B.piece n
  map_d : ∀ x : A.carrier, toLinearMap (A.d x) = B.d (toLinearMap x)
  map_mul : ∀ x y : A.carrier,
    toLinearMap (A.mul x y) = B.mul (toLinearMap x) (toLinearMap y)

/-- A morphism of dg algebras is a quasi-isomorphism if its underlying chain map is. -/
def DGAlgHom.IsQuasiIso {R : Type u} [CommRing R] {A B : DGAlgebra R}
    (f : DGAlgHom A B) : Prop :=
  IsQuasiIsoMap (C := A.toDGComplex) (D := B.toDGComplex)
    f.toLinearMap f.map_piece f.map_d

/-- Two dg algebras are quasi-isomorphic if they are connected by a finite zig-zag of
quasi-isomorphisms of dg algebras. -/
def DGAlgebra.QuasiIsomorphic {R : Type u} [CommRing R] :
    DGAlgebra R → DGAlgebra R → Prop :=
  Relation.EqvGen fun A B => ∃ f : DGAlgHom A B, f.IsQuasiIso

/-- A right differential graded module over a dg `R`-algebra `A`. -/
structure RightDGModule {R : Type u} [CommRing R] (A : DGAlgebra R) extends DGComplex R where
  act : carrier →ₗ[R] A.carrier →ₗ[R] carrier
  act_assoc : ∀ (m : carrier) (a b : A.carrier), act (act m a) b = act m (A.mul a b)
  act_mem : ∀ (p q : ℤ) (m : carrier) (a : A.carrier),
    m ∈ piece p → a ∈ A.piece q → act m a ∈ piece (p + q)
  d_act : ∀ (p : ℤ) (m : carrier) (a : A.carrier), m ∈ piece p →
    d (act m a) = act (d m) a + (p.negOnePow : ℤ) • act m (A.d a)

/-- A dg algebra `A` viewed as a right dg `A`-module via its multiplication. -/
abbrev DGAlgebra.asRightModule {R : Type u} [CommRing R] (A : DGAlgebra R) :
    RightDGModule A where
  toDGComplex := A.toDGComplex
  act := A.mul
  act_assoc := A.mul_assoc
  act_mem := A.mul_mem
  d_act := A.d_mul

/-- A morphism of right dg `A`-modules. -/
structure RightDGModHom {R : Type u} [CommRing R] {A : DGAlgebra R}
    (M N : RightDGModule A) where
  toLinearMap : M.carrier →ₗ[R] N.carrier
  map_piece : ∀ (n : ℤ) (x : M.carrier), x ∈ M.piece n → toLinearMap x ∈ N.piece n
  map_d : ∀ x : M.carrier, toLinearMap (M.d x) = N.d (toLinearMap x)
  map_act : ∀ (x : M.carrier) (a : A.carrier),
    toLinearMap (M.act x a) = N.act (toLinearMap x) a

instance instCategoryRightDGModule {R : Type u} [CommRing R] (A : DGAlgebra R) :
    Category.{u, u + 1} (RightDGModule A) where
  Hom M N := RightDGModHom M N
  id M :=
    { toLinearMap := LinearMap.id
      map_piece := fun _ _ hx => hx
      map_d := fun _ => rfl
      map_act := fun _ _ => rfl }
  comp f g :=
    { toLinearMap := g.toLinearMap.comp f.toLinearMap
      map_piece := fun n x hx => g.map_piece n (f.toLinearMap x) (f.map_piece n x hx)
      map_d := fun x => by simp [f.map_d, g.map_d]
      map_act := fun x a => by simp [f.map_act, g.map_act] }
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  assoc _ _ _ := rfl

/-- The class of quasi-isomorphisms in the category of right dg `A`-modules. -/
def quasiIsos {R : Type u} [CommRing R] (A : DGAlgebra R) :
    MorphismProperty (RightDGModule A) :=
  fun M N f => IsQuasiIsoMap (C := M.toDGComplex) (D := N.toDGComplex)
    f.toLinearMap f.map_piece f.map_d

/-- The derived category of right dg `A`-modules, defined as the localization of
`RightDGModule A` at `quasiIsos A`. -/
abbrev DerivedCategory {R : Type u} [CommRing R] (A : DGAlgebra R) :=
  (quasiIsos A).Localization

/-- The canonical localization functor from right dg `A`-modules to `DerivedCategory A`. -/
noncomputable abbrev toDerived {R : Type u} [CommRing R] (A : DGAlgebra R) :
    RightDGModule A ⥤ DerivedCategory A :=
  (quasiIsos A).Q

/-- Given a right dg `A`-module morphism `f : M ⟶ A.asRightModule`, the induced associative
dg `R`-algebra structure on `M` with multiplication `m₁ * m₂ := m₁ ◁ f m₂`. -/
def inducedDGAlgebra {R : Type u} [CommRing R] {A : DGAlgebra R}
    {M : RightDGModule A} (f : M ⟶ A.asRightModule) : DGAlgebra R where
  toDGComplex := M.toDGComplex
  mul :=
    { toFun := fun x =>
        { toFun := fun y => M.act x (f.toLinearMap y)
          map_add' := fun y₁ y₂ => by simp
          map_smul' := fun r y => by simp }
      map_add' := fun x₁ x₂ => by ext y; simp
      map_smul' := fun r x => by ext y; simp }
  mul_assoc := fun x y z => by
    change M.act (M.act x (f.toLinearMap y)) (f.toLinearMap z) =
      M.act x (f.toLinearMap (M.act y (f.toLinearMap z)))
    rw [M.act_assoc, f.map_act]
  mul_mem := fun p q x y hx hy =>
    M.act_mem p q x (f.toLinearMap y) hx (f.map_piece q y hy)
  d_mul := fun p x y hx => by
    change M.d (M.act x (f.toLinearMap y)) =
      M.act (M.d x) (f.toLinearMap y) + (p.negOnePow : ℤ) • M.act x (f.toLinearMap (M.d y))
    rw [M.d_act p x (f.toLinearMap y) hx, f.map_d]

theorem main :
    ∀ (R : Type u) [CommRing R] (A : DGAlgebra R) (M : RightDGModule A)
      (f g : M ⟶ A.asRightModule),
      (toDerived A).map f = (toDerived A).map g →
      DGAlgebra.QuasiIsomorphic (inducedDGAlgebra f) (inducedDGAlgebra g) := by
  sorry

end OMA.S_mo_294934
