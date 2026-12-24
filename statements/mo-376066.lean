import Mathlib

/-!
Source: https://mathoverflow.net/questions/376066

Scope: the question's explicit universal-coefficient comparison for the
underived, termwise covariant Hom complex. For the actual mapped chain complex,
the comparison sends a cycle to its homology class in the original complex.
The two obstruction groups are specified by exactness and by liftability.
-/

open CategoryTheory CategoryTheory.Limits Opposite

namespace OMA.S_mo_376066

universe u v

abbrev HomInto {A : Type u} [Category.{v} A] [Preadditive A] (G : A) :
    A ⥤ AddCommGrpCat.{v} := preadditiveCoyoneda.obj (op G)

abbrev termwiseHom {A : Type u} [Category.{v} A] [Abelian A]
    (G : A) (K : ChainComplex A ℕ) : ChainComplex AddCommGrpCat.{v} ℕ :=
  ((HomInto G).mapHomologicalComplex _).obj K

def Comparison {A : Type u} [Category.{v} A] [Abelian A]
    (G : A) (K : ChainComplex A ℕ) (n : ℕ) : Prop :=
  let F := HomInto G
  let original := K.sc n
  let mapped := (termwiseHom G K).sc n
  ∃ (e : mapped.cycles ≅ F.obj original.cycles)
    (compare : mapped.homology ⟶ F.obj original.homology)
    (fromBoundaries : F.obj (kernel original.homologyπ) ⟶ mapped.homology),
    e.hom ≫ F.map original.iCycles = mapped.iCycles ∧
    mapped.homologyπ ≫ compare = e.hom ≫ F.map original.homologyπ ∧
    fromBoundaries = F.map (kernel.ι original.homologyπ) ≫ e.inv ≫ mapped.homologyπ ∧
    (∀ x : mapped.homology, compare x = 0 ↔
      ∃ y : F.obj (kernel original.homologyπ), fromBoundaries y = x) ∧
    (∀ y : F.obj (kernel original.homologyπ), fromBoundaries y = 0 ↔
      ∃ a : F.obj original.X₁,
        F.map original.toCycles a = F.map (kernel.ι original.homologyπ) y) ∧
    (∀ x : F.obj original.homology, (∃ h : mapped.homology, compare h = x) ↔
      ∃ z : F.obj original.cycles, F.map original.homologyπ z = x)


theorem main : ∀ (A : Type u) [Category.{v} A] [Abelian A]
    (G : A) (K : ChainComplex A ℕ) (n : ℕ), Comparison G K n := by
  sorry

end OMA.S_mo_376066
