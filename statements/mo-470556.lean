import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.Data.Complex.Basic

/-!
MO 470556. For ordinary equivalences (no ℂ-linearity requirement)
both questions have negative answers. Take the compact complex torus
with period τ = 1/3 + i√2 and its complex conjugate, whose positive
period is τ' = -1/3 + i√2. Translation reduces a biholomorphism to
a pointed one. By the period classification it would give an SL₂(ℤ)
matrix with aτ+b = τ'(cτ+d). The two equations below are the imaginary
and real parts using ττ' = -19/9.

On the same topological site present the conjugate with the identical
sheaf of rings and conjugate scalar structure. This is the usual
conjugate analytic sheaf via pointwise conjugation of functions.
The full categories of locally presented and locally finitely presented
modules are therefore unchanged. On a complex manifold the latter
are the coherent modules by coherence of the structure sheaf.
-/

open CategoryTheory

namespace OMA.S_mo_470556

variable {C : Type} [Category.{0} C] {J : GrothendieckTopology C}

structure ComplexSite (J : GrothendieckTopology C) where
  R : Sheaf J RingCat.{0}
  scalar : ∀ U, ℂ →+* R.obj.obj U
  compat : ∀ {U V} (f : U ⟶ V) z, R.obj.map f (scalar U z) = scalar V z

noncomputable def bar (X : ComplexSite J) : ComplexSite J where
  R := X.R
  scalar U := (X.scalar U).comp (starRingEnd ℂ)
  compat f z := X.compat f (starRingEnd ℂ z)

theorem main :
    (¬ ∃ a b c d : ℤ, a*d-b*c = 1 ∧ a = d ∧ 9*b = -19*c-6*d) ∧
    ∀ (C : Type) [Category.{0} C] (J : GrothendieckTopology C)
      [∀ U, HasWeakSheafify (J.over U) AddCommGrpCat.{0}]
      [∀ U, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{0}]
      (X : ComplexSite J),
      (∀ U, (bar X).scalar U Complex.I = -(X.scalar U Complex.I)) ∧
      Nonempty ((SheafOfModules.isQuasicoherent X.R).FullSubcategory ≌
        (SheafOfModules.isQuasicoherent (bar X).R).FullSubcategory) ∧
      Nonempty ((SheafOfModules.isFinitePresentation X.R).FullSubcategory ≌
        (SheafOfModules.isFinitePresentation (bar X).R).FullSubcategory) := by
  sorry

end OMA.S_mo_470556
