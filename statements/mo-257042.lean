import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Injective
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Logic.Relation

/-!
# Characterisation of certain quiver algebras
Source: https://mathoverflow.net/questions/257042
Credit: @titxue

The source asks for another characterization of the property that the basic
projective-injective corner is Nakayama. We give an image and kernel criterion
in the original module category. A split basic bound-quiver algebra is
presented by its vertex idempotents and its quotient by the radical.

For a right module M = eA its endomorphism algebra is eAe via left
multiplication. In an Artinian ring the indecomposable left and right
projectives are precisely the principal ideals of primitive idempotents up to
isomorphism. Nakayama means these ideals are uniserial on both sides. This
includes products of connected Nakayama algebras and the empty corner.

For a primitive projection p of M, maps with p*f=f are maps into its summand,
and maps with f*p=f are maps out of that summand extended by zero. The test
compares their images and kernels as submodules over the original algebra.
-/

namespace OMA.S_mo_257042

def quiverPresentation {K A : Type} [Field K] [Ring A] [Algebra K A]
    {n : ℕ} (e : Fin n → A) (q : A →ₐ[K] (Fin n → K)) : Prop :=
  CompleteOrthogonalIdempotents e ∧ Function.Surjective q ∧
    (∀ x, q x = 0 → IsNilpotent x) ∧ (∃ x : A, q x = 0 ∧ x ≠ 0) ∧
    (∀ i j, q (e i) j = if i = j then 1 else 0) ∧
    ∀ i j, Relation.EqvGen (fun a b => ∃ x : A, e a * x * e b ≠ 0) i j

abbrev vertexModule {A : Type} [Ring A] (a : A) :=
  ↥(LinearMap.range (LinearMap.mulRight Aᵐᵒᵖ (MulOpposite.op a)))

abbrev chosen {A : Type} [Ring A] {n : ℕ} (e : Fin n → A) :=
  {i : Fin n // Module.Injective Aᵐᵒᵖ (vertexModule (e i))}

abbrev basicSum {A : Type} [Ring A] {n : ℕ} (e : Fin n → A) :=
  (i : chosen e) → vertexModule (e i.val)

def primitive {B : Type} [Ring B] (p : B) : Prop :=
  p ≠ 0 ∧ p * p = p ∧ ∀ a b : B, a*a = a → b*b = b → a*b = 0 → b*a = 0 →
    a+b = p → a = 0 ∨ b = 0

def idealChain {B : Type} [Ring B] (p : B) : Prop :=
  ∀ I J : Ideal B, I ≤ Ideal.span {p} → J ≤ Ideal.span {p} → I ≤ J ∨ J ≤ I

def nakayama (B : Type) [Ring B] : Prop :=
  ∀ p : B, primitive p → idealChain p ∧ idealChain (MulOpposite.op p)

def imageKernelTest (R M : Type) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ p : Module.End R M, primitive p →
    (∀ f g : Module.End R M, p*f = f → p*g = g →
      LinearMap.range f ≤ LinearMap.range g ∨ LinearMap.range g ≤ LinearMap.range f) ∧
    (∀ f g : Module.End R M, f*p = f → g*p = g →
      LinearMap.ker f ≤ LinearMap.ker g ∨ LinearMap.ker g ≤ LinearMap.ker f)

theorem main : ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A]
    (n : ℕ) (e : Fin n → A) (q : A →ₐ[K] (Fin n → K)), quiverPresentation e q →
    (nakayama (Module.End Aᵐᵒᵖ (basicSum e)) ↔ imageKernelTest Aᵐᵒᵖ (basicSum e)) := by
  sorry

end OMA.S_mo_257042
