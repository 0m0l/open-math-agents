import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Necessary and sufficient conditions for duality of a three-term complex

Source: https://mathoverflow.net/questions/228879
Credit: @kent234535

The question explicitly asks for necessary and/or sufficient conditions on
\`A → B → C\` and requires the three reversed (co)homology pairs to be isomorphic
as modules. The endpoints of ordinary homology are the kernel of the first
map and the cokernel of the second. Cohomology uses the ordinary \`R\`-linear
dual of each term, with differentials given by precomposition.

We prove a necessary condition for arbitrary chain modules. We also give a
sufficient test over every PID when the finite complex has free middle and
last terms and both boundary images are saturated. Within that family the test
is necessary as well. Here saturation is expressed by torsion-freeness of
the two cokernels. No duality map is required in the hypothesis.
-/

open CategoryTheory LinearMap
open Module (Dual)

namespace OMA.S_mo_228879

universe u

variable {R A B C : Type u} [CommRing R]
  [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]

def toCycles (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : g.comp f = 0) :
    A →ₗ[R] ker g :=
  f.codRestrict _ fun x => LinearMap.congr_fun h x

abbrev Middle (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : g.comp f = 0) :=
  ker g ⧸ range (toCycles f g h)

def Poincare (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : g.comp f = 0) : Prop :=
  Nonempty ((C ⧸ range g) ≃ₗ[R] (Dual R A ⧸ range f.dualMap)) ∧
  Nonempty (Middle f g h ≃ₗ[R] Middle g.dualMap f.dualMap (by
    ext φ x
    change φ (g (f x)) = 0
    rw [show g (f x) = 0 from LinearMap.congr_fun h x, map_zero])) ∧
  Nonempty (ker f ≃ₗ[R] ker g.dualMap)


theorem main :
    ∀ {R A B C : Type u} [CommRing R]
      [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
      [AddCommGroup C] [Module R C]
      (f : A →ₗ[R] B) (g : B →ₗ[R] C) (h : g.comp f = 0),
      (Poincare f g h → ∀ x : ker f, x ≠ 0 → ∃ φ : Dual R (ker f), φ x ≠ 0) ∧
      (∀ [IsDomain R] [IsPrincipalIdealRing R]
        [Module.Finite R A] [Module.Finite R B] [Module.Finite R C]
        [Module.Free R B] [Module.Free R C]
        [Module.IsTorsionFree R (B ⧸ range f)] [Module.IsTorsionFree R (C ⧸ range g)],
        Poincare f g h ↔ Module.IsTorsionFree R (ker f) ∧
          Module.finrank R (C ⧸ range g) = Module.finrank R (ker f)) := by
  sorry

end OMA.S_mo_228879
