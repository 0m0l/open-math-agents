import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Prod

/-!
MO 455962: why is the tangent space a symmetric square?

We use the classical period-domain description over C, locally with a marking
(or on the moduli stack, not the singular coarse quotient). The Hodge subspace
V = H⁰(A, Ω¹) is Lagrangian in H¹, with positivity an open condition.
In any Lagrangian splitting the ambient symplectic space becomes V ⊕ V*.
A lift of the moving subspace over the dual numbers has the form
x ↦ (x,0) + ε X(x). Its isotropy condition is the coefficient of ε
in the symplectic pairing. Reparametrizing by 1 + ε A changes X by (A,0).

The result identifies these lifts modulo reparametrization with symmetric
bilinear forms on V (equivalently Sym² V* in finite dimension over C),
linearly and independently of the splitting. The last clause proves naturality
for any symplectic change carrying the Hodge space by e.
-/

namespace OMA.S_mo_455962

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

abbrev Ambient (K V : Type) [Field K] [AddCommGroup V] [Module K V] := V × Module.Dual K V

def pairing (x y : Ambient K V) : K := x.2 y.1 - y.2 x.1

def isotropicLift (X : V →ₗ[K] Ambient K V) : Prop :=
  ∀ x y : V, pairing (X x) (y, 0) + pairing (x, 0) (X y) = 0

def sameDeformation (X Y : V →ₗ[K] Ambient K V) : Prop :=
  ∃ A : V →ₗ[K] V, ∀ x : V, X x = Y x + (A x, 0)

def symbol (X : V →ₗ[K] Ambient K V) : V →ₗ[K] Module.Dual K V :=
  (LinearMap.snd K V (Module.Dual K V)).comp X

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V],
    (∀ X : V →ₗ[K] Ambient K V, isotropicLift X ↔ ∀ x y, symbol X x y = symbol X y x) ∧
    (∀ B : V →ₗ[K] Module.Dual K V, (∀ x y, B x y = B y x) →
      ∃ X : V →ₗ[K] Ambient K V, isotropicLift X ∧ symbol X = B) ∧
    (∀ X Y : V →ₗ[K] Ambient K V, symbol X = symbol Y ↔ sameDeformation X Y) ∧
    (∀ (X Y : V →ₗ[K] Ambient K V) (a : K), symbol (X + a • Y) = symbol X + a • symbol Y) ∧
    (∀ (T : Ambient K V ≃ₗ[K] Ambient K V) (e : V ≃ₗ[K] V),
      (∀ u v, pairing (T u) (T v) = pairing u v) →
      (∀ x, T (x,0) = (e x,0)) →
      ∀ (X Y : V →ₗ[K] Ambient K V), (∀ x, Y (e x) = T (X x)) →
      ∀ x y, symbol Y (e x) (e y) = symbol X x y) := by
  sorry

end OMA.S_mo_455962
