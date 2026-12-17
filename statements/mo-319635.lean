import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Polar data and Clifford module categories

Source: https://mathoverflow.net/questions/319635
Credit: @kent234535

The question asks how the polarization determines Clifford modules and whether
the induced transformation by itself suffices. The same polarization in
characteristic two can give inequivalent module categories. When two is
invertible the action is specified by the one bilinear polarization relation.
Mathlib uses the relation v² = q(v), so the formula in the question is encoded
by using -q in the positive construction.
-/

noncomputable section

open CategoryTheory Polynomial

namespace OMA.S_mo_319635

def rankOne (K : Type*) [Field K] (a : K) : QuadraticForm K K :=
  a • QuadraticMap.sq

abbrev K := RatFunc (ZMod 2)

def parameter : K := RatFunc.X

def PolarAction {F V M : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup M] [Module F M] (q : QuadraticForm F V) : Type _ :=
  {c : V →ₗ[F] Module.End F M //
    (LinearMap.mul F (Module.End F M)).compl₂ c ∘ₗ c +
      (LinearMap.mul F (Module.End F M)).flip.compl₂ c ∘ₗ c =
    q.polarBilin.compr₂ (Algebra.linearMap F (Module.End F M))}

theorem main :
    ((rankOne K 0).polarBilin = (rankOne K parameter).polarBilin ∧
      IsEmpty (ModuleCat.{0} (CliffordAlgebra (rankOne K 0)) ≌
        ModuleCat.{0} (CliffordAlgebra (rankOne K parameter)))) ∧
    (∀ (F V M : Type) [Field F] [AddCommGroup V] [Module F V]
      [AddCommGroup M] [Module F M] (q : QuadraticForm F V),
      IsUnit (2 : Module.End F M) →
      Nonempty ((CliffordAlgebra (-q) →ₐ[F] Module.End F M) ≃ PolarAction (M := M) (-q))) := by
  sorry

end OMA.S_mo_319635
