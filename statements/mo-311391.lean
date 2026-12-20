import Mathlib

/-!
# The Ext sequence of the two-term complex of a stable map

Source: https://mathoverflow.net/questions/311391

Let `f : C → Y` be a stable map with marked nodal source, and put
`D = p₁ + ⋯ + pₙ`, `A = f^*Ω_Y`, and `B = Ω_C(D)`. The question asks how the
bracket `[A → B]` gives the displayed long exact Ext sequence.
For the natural arrow `d : A → B`, the bracket is the cone of `d` between
degree-zero complexes. It has `A` in degree `-1` and `B` in degree `0`.
The cone gives a distinguished triangle `A → B → [A → B] → A[1]`.
The contravariant Ext sequence with coefficients in `𝒪_C` starts with
`0 → Ext⁰([A → B], 𝒪_C) → Ext⁰(B, 𝒪_C) → Ext⁰(A, 𝒪_C) → Ext¹([A → B], 𝒪_C)`.
The same twisted complex and the same coefficient sheaf occur in every degree.

The construction works for any scheme morphism and any such arrow of module sheaves.
We take the target differential sheaf, the twisted source differential sheaf, and
the arrow as inputs. The pullback and the coefficient sheaf are those of the schemes.
-/

open AlgebraicGeometry CategoryTheory Opposite Pretriangulated
open CategoryTheory.Pretriangulated.Opposite

namespace OMA.S_mo_311391

universe u

noncomputable local instance (C : Scheme.{u}) : HasDerivedCategory C.Modules :=
  HasDerivedCategory.standard C.Modules

/-- The cone triangle of an arrow of sheaves placed in degree zero. -/
noncomputable def coneTriangle {C : Scheme.{u}} {A B : C.Modules} (d : A ⟶ B) :
    Triangle (DerivedCategory C.Modules) :=
  DerivedCategory.Q.mapTriangle.obj
    (CochainComplex.mappingCone.triangle ((CochainComplex.singleFunctor C.Modules 0).map d))

/-- Hyper-Ext into the structure sheaf is obtained by shifting the target of this functor. -/
noncomputable abbrev extToStructureSheaf (C : Scheme.{u}) :=
  preadditiveYoneda.obj ((DerivedCategory.singleFunctor C.Modules 0).obj
    (SheafOfModules.unit C.ringCatSheaf))

theorem main :
    ∀ {C Y : Scheme.{u}} (f : C ⟶ Y) (omegaY : Y.Modules) (omegaCD : C.Modules)
    (d : (Scheme.Modules.pullback f).obj omegaY ⟶ omegaCD),
    let T := coneTriangle d
    let U := (triangleOpEquivalence _).functor.obj (op T)
    let F := extToStructureSheaf C
    T ∈ distTriang _ ∧
      Mono ((F.shift (0 : ℤ)).map U.mor₁) ∧
      ∀ n : ℤ, (F.homologySequenceComposableArrows₅ U n (n + 1) rfl).Exact := by
  sorry

end OMA.S_mo_311391
