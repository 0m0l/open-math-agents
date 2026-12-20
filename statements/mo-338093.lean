import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Detecting minimal components in a crossed product
Source: https://mathoverflow.net/questions/338093
Ali Taghavi, second question. Credit: @PianothShaveck

Example for every positive finite count. Use n copies of the translation on
the one-point compactification of the integers. This action has periodic
points, so the no-periodic-points criterion in Ruy's comment does not apply.
The invariant uses the algebra alone, with no designated diagonal or action:
the space of unital star characters, with pointwise convergence, is exactly
a disjoint union of n circles.

We use the standard universal-property definition of the full crossed product
by Z. A covariant pair consists of a unital star homomorphism and an
implementing unitary. Universality is among all unital complex C*-algebras,
not just scalar representations. The convention for the generator is
pullback by the homeomorphism. As usual the result is for any model of the
crossed product, and does not require choosing a particular completion.
-/

noncomputable section
namespace OMA.S_mo_338093

abbrev X (n : ℕ) := Fin n × OnePoint ℤ

def shift (n : ℕ) : X n ≃ₜ X n :=
  (Homeomorph.refl _).prodCongr (Homeomorph.addRight (1 : ℤ)).onePointCongr

def Subsystem {n : ℕ} (S : Set (X n)) : Prop :=
  S.Nonempty ∧ IsClosed S ∧ ∀ x, shift n x ∈ S ↔ x ∈ S

def MinSystem {n : ℕ} (S : Set (X n)) : Prop :=
  Subsystem S ∧ ∀ T, Subsystem T → T ⊆ S → S ⊆ T

def Cov {n : ℕ} {A : Type} [CStarAlgebra A] (j : C(X n, ℂ) →⋆ₐ[ℂ] A) (u : A) : Prop :=
  u ∈ unitary A ∧ ∀ f, u * j f * star u = j (f.comp (shift n : C(X n, X n)))

def Crossed {n : ℕ} {A : Type} [CStarAlgebra A] (j : C(X n, ℂ) →⋆ₐ[ℂ] A) (u : A) : Prop :=
  Cov j u ∧ ∀ (B : Type) [CStarAlgebra B] (π : C(X n, ℂ) →⋆ₐ[ℂ] B) (v : B),
    Cov π v → ∃! F : A →⋆ₐ[ℂ] B, (∀ f, F (j f) = π f) ∧ F u = v

def Chars (A : Type) [CStarAlgebra A] : Set (A → ℂ) :=
  Set.range fun χ : A →⋆ₐ[ℂ] ℂ => fun a => χ a

theorem main : ∀ (n : ℕ), 0 < n →
    Nonempty ({S : Set (X n) // MinSystem S} ≃ Fin n) ∧
    ∀ (A : Type) [CStarAlgebra A] (j : C(X n, ℂ) →⋆ₐ[ℂ] A) (u : A), Crossed j u →
      Nonempty ((Fin n × Circle) ≃ₜ ↥(Chars A)) ∧
      Nonempty (ConnectedComponents ↥(Chars A) ≃ Fin n) := by
  sorry

end OMA.S_mo_338093
