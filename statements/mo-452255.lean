import Mathlib

namespace OMA.S_mo_452255

open CategoryTheory
open scoped MonoidalCategory

/-- A finite (C_2)-set with a (C_2)-invariant weight in (C_2).
The two group elements are encoded by Booleans, with multiplication given by xor. -/
structure Crossed where
  carrier : Type
  finite : Finite carrier
  flip : carrier ≃ carrier
  flip_flip : ∀ x, flip (flip x) = x
  grade : carrier → Bool
  grade_flip : ∀ x, grade (flip x) = grade x

namespace Crossed

instance : CoeSort Crossed Type := ⟨Crossed.carrier⟩

instance (X : Crossed) : Finite X := X.finite

structure Hom (X Y : Crossed) where
  toFun : X → Y
  map_flip : ∀ x, toFun (X.flip x) = Y.flip (toFun x)
  map_grade : ∀ x, Y.grade (toFun x) = X.grade x

instance {X Y : Crossed} : CoeFun (Hom X Y) (fun _ => X → Y) := ⟨Hom.toFun⟩

instance : Category Crossed where
  Hom := Hom
  id X := ⟨id, fun _ => rfl, fun _ => rfl⟩
  comp f g := ⟨fun x => g (f x),
    fun x => (congrArg g (f.map_flip x)).trans (g.map_flip (f x)),
    fun x => (g.map_grade (f x)).trans (f.map_grade x)⟩
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  assoc f g h := by cases f; cases g; cases h; rfl

instance categoryHomCoeFun {X Y : Crossed} : CoeFun (X ⟶ Y) (fun _ => X → Y) :=
  ⟨fun f => f.toFun⟩

def tensorObj (X Y : Crossed) : Crossed where
  carrier := X × Y
  finite := inferInstance
  flip := X.flip.prodCongr Y.flip
  flip_flip p := Prod.ext (X.flip_flip p.1) (Y.flip_flip p.2)
  grade p := (X.grade p.1).xor (Y.grade p.2)
  grade_flip p := congrArg₂ Bool.xor (X.grade_flip p.1) (Y.grade_flip p.2)

end Crossed
end OMA.S_mo_452255

namespace OMA.S_mo_452255

open CategoryTheory

/-- A finite commutative function algebra with an involution of its spectrum
and a projection invariant under the induced action. -/
structure Decorated where
  spectrum : Crossed

namespace Decorated

abbrev Algebra (A : Decorated) := A.spectrum → ℂ

/-- Pullback by the involution of the character space. -/
def involution (A : Decorated) (f : A.Algebra) : A.Algebra :=
  fun x => f (A.spectrum.flip x)

/-- The distinguished central projection, as a function on the character space. -/
def projection (A : Decorated) : A.Algebra :=
  fun x => if A.spectrum.grade x then 1 else 0

/-- The morphisms are unital complex star-algebra maps intertwining the
actions and preserving the distinguished projections. -/
structure Hom (A B : Decorated) where
  alg : A.Algebra →⋆ₐ[ℂ] B.Algebra
  map_involution : ∀ f, alg (A.involution f) = B.involution (alg f)
  map_projection : alg A.projection = B.projection

instance : Category Decorated where
  Hom := Hom
  id A := ⟨StarAlgHom.id ℂ A.Algebra, fun _ => rfl, rfl⟩
  comp f g :=
    ⟨g.alg.comp f.alg, fun k => by
      change g.alg (f.alg (_)) = _
      rw [f.map_involution, g.map_involution] <;> rfl,
      by
        change g.alg (f.alg (_)) = _
        rw [f.map_projection, g.map_projection]⟩
  id_comp := by
    intro A B f
    cases f
    rfl
  comp_id := by
    intro A B f
    cases f
    rfl
  assoc := by
    intro A B C D f g h
    cases f
    cases g
    cases h
    rfl

/-- The decoration on the tensor product is the diagonal action and
multiplication of the two pointwise signs. -/
def tensor (A B : Decorated) : Decorated :=
  ⟨Crossed.tensorObj A.spectrum B.spectrum⟩

end Decorated
end OMA.S_mo_452255

namespace OMA.S_mo_452255

open CategoryTheory
open scoped TensorProduct MonoidalCategory

/--
The question asks whether enriching operator algebras can give a braided
monoidal category whose braiding is not symmetric. Finite commutative
C*-algebras of functions with an involutive automorphism and an invariant
projection furnish an example. Their maps are genuine equivariant unital
star-algebra homomorphisms preserving the projection.
-/
theorem main :
    (∀ A : Decorated, Nonempty (CommCStarAlgebra A.Algebra)) ∧
    (∀ A : Decorated,
      letI := Fintype.ofFinite A.spectrum
      ∃ ρ : A.Algebra →⋆ₐ[ℂ]
          (EuclideanSpace ℂ A.spectrum →L[ℂ] EuclideanSpace ℂ A.spectrum),
        Function.Injective ρ ∧ Isometry ρ ∧
          ∀ (a : A.Algebra) (z : EuclideanSpace ℂ A.spectrum) (x : A.spectrum),
            (ρ a z).ofLp x = a x * z.ofLp x) ∧
    (∀ A : Decorated, ∃ σ : A.Algebra ≃⋆ₐ[ℂ] A.Algebra,
      (∀ a, σ a = A.involution a) ∧
      (∀ a, σ (σ a) = a) ∧
      star A.projection = A.projection ∧
      A.projection * A.projection = A.projection ∧
      σ A.projection = A.projection) ∧
    (∀ (A B : Decorated) (f : A ⟶ B), ∃! q : B.spectrum ⟶ A.spectrum,
      ∀ (a : A.Algebra) (x : B.spectrum), f.alg a x = a (q.toFun x)) ∧
    ∃ m : MonoidalCategory Decorated, ∃ b : @BraidedCategory Decorated _ m,
      letI : MonoidalCategory Decorated := m
      letI : BraidedCategory Decorated := b
      (∀ A B : Decorated, A ⊗ B = A.tensor B) ∧
      (∀ A B : Decorated,
        ∃ e : (A.Algebra ⊗[ℂ] B.Algebra) ≃⋆ₐ[ℂ] (A.tensor B).Algebra,
          ∀ (a : A.Algebra) (b : B.Algebra) (x : A.spectrum) (y : B.spectrum),
            e (a ⊗ₜ[ℂ] b) (x, y) = a x * b y) ∧
      (∃ A B : Decorated, Nontrivial A.spectrum ∧ Nontrivial B.spectrum ∧
        (β_ A B).hom ≫ (β_ B A).hom ≠ 𝟙 (A ⊗ B)) := by
  sorry

end OMA.S_mo_452255

