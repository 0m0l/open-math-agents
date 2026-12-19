import Mathlib

/-!
# Bounded representatives of differential graded modules

Source: https://mathoverflow.net/questions/50236

Let S be a commutative local Noetherian ring, A a unital graded-commutative
differential graded S-algebra, and M a bounded-above dg A-module with bounded
cohomology. Does there exist a bounded dg A-module N isomorphic to M in the
derived category? If S is regular and M is free over S, can N be chosen free
over S? The post asks these questions also for bounded, S-free A.

The differential raises degree, as specified in the comments. We use right
modules. The signed conversion identifies left and right modules over a
graded-commutative algebra. Freeness refers to the underlying S-module.
-/

namespace OMA.S_mo_50236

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

/-- A unital graded-commutative differential graded algebra. -/
structure DGAlgebra (R : Type u) [CommRing R] extends DGComplex R where
  one : carrier
  one_mem : one ∈ piece 0
  mul : carrier →ₗ[R] carrier →ₗ[R] carrier
  one_mul : ∀ a : carrier, mul one a = a
  mul_one : ∀ a : carrier, mul a one = a
  mul_assoc : ∀ a b c : carrier, mul (mul a b) c = mul a (mul b c)
  mul_mem : ∀ (p q : ℤ) (a b : carrier), a ∈ piece p → b ∈ piece q → mul a b ∈ piece (p + q)
  mul_comm : ∀ (p q : ℤ) (a b : carrier), a ∈ piece p → b ∈ piece q →
    mul a b = (p * q).negOnePow • mul b a
  d_mul : ∀ (p : ℤ) (a b : carrier), a ∈ piece p →
    d (mul a b) = mul (d a) b + p.negOnePow • mul a (d b)

/-- A right differential graded module over a dg `R`-algebra `A`. -/
structure RightDGModule {R : Type u} [CommRing R] (A : DGAlgebra R) extends DGComplex R where
  act : carrier →ₗ[R] A.carrier →ₗ[R] carrier
  act_one : ∀ m : carrier, act m A.one = m
  act_assoc : ∀ (m : carrier) (a b : A.carrier), act (act m a) b = act m (A.mul a b)
  act_mem : ∀ (p q : ℤ) (m : carrier) (a : A.carrier),
    m ∈ piece p → a ∈ A.piece q → act m a ∈ piece (p + q)
  d_act : ∀ (p : ℤ) (m : carrier) (a : A.carrier), m ∈ piece p →
    d (act m a) = act (d m) a + (p.negOnePow : ℤ) • act m (A.d a)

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

def DGComplex.BoundedAbove {R : Type u} [CommRing R] (C : DGComplex R) : Prop :=
  ∃ b : ℤ, ∀ n > b, C.piece n = ⊥

def DGComplex.Bounded {R : Type u} [CommRing R] (C : DGComplex R) : Prop :=
  ∃ a b : ℤ, ∀ n, n < a ∨ b < n → C.piece n = ⊥

def DGComplex.BoundedCohomology {R : Type u} [CommRing R] (C : DGComplex R) : Prop :=
  ∃ a b : ℤ, ∀ n, n < a ∨ b < n → Subsingleton (Cohomology C n)

theorem main :
    ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
      (A : DGAlgebra R) (M : RightDGModule A),
      M.toDGComplex.BoundedAbove → M.toDGComplex.BoundedCohomology →
      ∃ N : RightDGModule A, N.toDGComplex.Bounded ∧
        Nonempty ((toDerived A).obj M ≅ (toDerived A).obj N) ∧
        (IsRegularLocalRing R → Module.Free R M.carrier → Module.Free R N.carrier) := by
  sorry

end OMA.S_mo_50236
