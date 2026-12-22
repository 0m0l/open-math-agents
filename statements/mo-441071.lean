import Mathlib.Algebra.FreeAlgebra
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.SimpleRing.Defs

/-!
# Classification of simple modules for the free algebra

Source: https://mathoverflow.net/questions/441071

For every field $K$, the finite-dimensional simple left modules over
$A = K\langle x,y\rangle$ are classified, up to $A$-linear isomorphism, by their
annihilators. The parameters are exactly the two-sided ideals $I$ for which $A/I$
is a finite-dimensional simple ring. Every such ideal occurs. In particular the
zero quotient is excluded by the definition of a simple ring.

For the question about deciding isomorphism, the statement also gives a finite
linear test. In any bases, the two generator actions give matrices $X_M,Y_M$
and $X_N,Y_N$. Two simple modules are isomorphic exactly when the homogeneous
system $FX_M=X_NF$, $FY_M=Y_NF$ has a nonzero solution. The equalities in the
formal statement are imposed on a basis of the source.
-/

namespace OMA.S_mo_441071

universe u v w

/-- The free associative algebra on two generators. -/
abbrev TwoGeneratorAlgebra (K : Type u) [Field K] := FreeAlgebra K Bool

/-- A parameter for a finite-dimensional simple module is a two-sided ideal
whose quotient is a finite-dimensional simple ring. -/
def IsParameter {K : Type u} [Field K] (I : Ideal (TwoGeneratorAlgebra K)) : Prop :=
  ∃ hI : I.IsTwoSided, letI := hI
    IsSimpleRing (TwoGeneratorAlgebra K ⧸ I) ∧ Module.Finite K (TwoGeneratorAlgebra K ⧸ I)

/-- The annihilator classification and the finite isomorphism test. -/
theorem main : ∀ (K : Type u) [Field K],
    (∀ (M : Type v) [AddCommGroup M] [Module K M] [Module (TwoGeneratorAlgebra K) M]
      [IsScalarTower K (TwoGeneratorAlgebra K) M] [Module.Finite K M]
      [IsSimpleModule (TwoGeneratorAlgebra K) M],
      IsParameter (Module.annihilator (TwoGeneratorAlgebra K) M)) ∧
    (∀ (I : Ideal (TwoGeneratorAlgebra K)), IsParameter I →
      ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module K M) (_ : Module (TwoGeneratorAlgebra K) M)
        (_ : IsScalarTower K (TwoGeneratorAlgebra K) M),
        Module.Finite K M ∧ IsSimpleModule (TwoGeneratorAlgebra K) M ∧
          Module.annihilator (TwoGeneratorAlgebra K) M = I) ∧
    (∀ (M : Type v) (N : Type w) [AddCommGroup M] [AddCommGroup N]
      [Module K M] [Module K N] [Module (TwoGeneratorAlgebra K) M] [Module (TwoGeneratorAlgebra K) N]
      [IsScalarTower K (TwoGeneratorAlgebra K) M] [IsScalarTower K (TwoGeneratorAlgebra K) N]
      [Module.Finite K M] [Module.Finite K N] [IsSimpleModule (TwoGeneratorAlgebra K) M]
      [IsSimpleModule (TwoGeneratorAlgebra K) N],
      (Nonempty (M ≃ₗ[TwoGeneratorAlgebra K] N) ↔
        Module.annihilator (TwoGeneratorAlgebra K) M = Module.annihilator (TwoGeneratorAlgebra K) N) ∧
      (Nonempty (M ≃ₗ[TwoGeneratorAlgebra K] N) ↔
        ∃ f : M →ₗ[K] N, f ≠ 0 ∧
          ∀ (i : Bool) (j : Fin (Module.finrank K M)),
            f (FreeAlgebra.ι K i • Module.finBasis K M j) =
              FreeAlgebra.ι K i • f (Module.finBasis K M j))) := by
  sorry

end OMA.S_mo_441071
