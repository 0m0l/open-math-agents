import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.Module.PID
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.IsPrincipal

/-!
# Finite dimensional algebras where syzygies preserve indecomposability
Source: https://mathoverflow.net/questions/507272
Credit: @titxue

For the first question we give a characterization by endomorphisms on finite
projectives. Right modules are left modules over the opposite ring. Write
a minimal projective cover as P onto P/N, so N is superfluous. Modules over
finite-dimensional algebras have projective covers. A nonzero module is
indecomposable precisely when all its idempotent endomorphisms are trivial.
On a zero module the same endomorphism condition also holds. Since a syzygy
of zero is zero, the condition for all positive degrees is equivalent to the
first-syzygy condition for every indecomposable finite module.

The test quantifies over decomposable superfluous submodules of finite
projectives. It asks for an endomorphism of the projective preserving the
submodule, idempotent modulo it, and inducing neither zero nor the identity.
This supplies a module-theoretic criterion, without requiring a list of all
algebras up to isomorphism.

For the second question we take commutative discrete valuation rings. We
assert existence of minimal covers and give the first and second syzygies
for every choice of covers. The examples follow from the classical structure
theorem for finitely generated modules over a principal ideal domain.
-/

namespace OMA.S_mo_507272

section

variable {R P : Type} [Ring R] [AddCommGroup P] [Module R P]

def unsplit (R M : Type) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ e : Module.End R M, e * e = e → e = 0 ∨ e = 1

def small (N : Submodule R P) : Prop :=
  ∀ U : Submodule R P, U ⊔ N = ⊤ → U = ⊤

def preservesSyzygies (R : Type) [Ring R] : Prop :=
  ∀ (P : Type) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (N : Submodule R P), small N → N ≠ ⊤ → unsplit R (P ⧸ N) → unsplit R N

def separates (N : Submodule R P) (t : Module.End R P) : Prop :=
  (∀ x ∈ N, t x ∈ N) ∧ (∀ x, t (t x) - t x ∈ N) ∧
    (∃ x, t x ∉ N) ∧ ∃ x, t x - x ∉ N

def projectiveTest (R : Type) [Ring R] : Prop :=
  ∀ (P : Type) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (N : Submodule R P), small N → N ≠ ⊤ → ¬unsplit R N →
    ∃ t : Module.End R P, separates N t

end

section

open LinearMap
open scoped DirectSum

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- A nonzero module with no internal direct sum of two nonzero submodules. -/
def Indecomposable : Prop :=
  Nontrivial M ∧ ∀ S T : Submodule R M, IsCompl S T → S = ⊥ ∨ T = ⊥

variable {R M} {P N : Type*} [AddCommGroup P] [Module R P] [AddCommGroup N] [Module R N]

/-- A projective surjection for which no proper submodule maps onto the target.
For a surjection this last condition says exactly that its kernel is superfluous. -/
structure IsProjectiveCover (f : P →ₗ[R] M) : Prop where
  projective : Module.Projective R P
  surjective : Function.Surjective f
  minimal : ∀ S : Submodule R P, S.map f = ⊤ → S = ⊤

end

theorem main :
    (∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A],
      preservesSyzygies Aᵐᵒᵖ ↔ projectiveTest Aᵐᵒᵖ) ∧
    (∀ (R M : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      [AddCommGroup M] [Module R M] [Module.Finite R M], Indecomposable R M →
      (∃ f : R →ₗ[R] M, IsProjectiveCover f) ∧
      ∀ (P : Type) [AddCommGroup P] [Module R P] (f : P →ₗ[R] M), IsProjectiveCover f →
        (LinearMap.ker f = ⊥ ∨ Nonempty (LinearMap.ker f ≃ₗ[R] R)) ∧
        (LinearMap.ker f = ⊥ ∨ Indecomposable R (LinearMap.ker f)) ∧
        ∀ (Q : Type) [AddCommGroup Q] [Module R Q] (g : Q →ₗ[R] LinearMap.ker f),
          IsProjectiveCover g → LinearMap.ker g = ⊥) := by
  sorry

end OMA.S_mo_507272
