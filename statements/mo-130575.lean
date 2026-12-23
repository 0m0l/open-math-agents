import Mathlib

/-!
Source: https://mathoverflow.net/questions/130575

Let K be a number field. Let f : X ⟶ Y be a generically finite morphism over
Spec 𝒪_K between normal two-dimensional schemes projective and flat over Spec 𝒪_K.
Suppose the generic fibers are smooth projective curves and the generic fiber
morphism is finite of degree n. Then for all but finitely many nonzero primes
p of 𝒪_K, the fiber morphism is finite of degree n.

Degree is the rank of the pushforward of the structure sheaf, as in the source
comment. A finite map of smooth integral curves is finite flat. The constant
rank convention also allows a disconnected smooth target when the degree is
the same on each component. The generic point is the prime ideal (0).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_130575

noncomputable section
universe u

def Normal (X : Scheme.{u}) : Prop :=
  ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)

def ProjectiveOver {R : Type u} [CommRing R] {X : Scheme.{u}}
    (a : X ⟶ Spec (CommRingCat.of R)) : Prop :=
  ∃ (m : ℕ),
    letI := MvPolynomial.gradedAlgebra (σ := Fin (m + 1)) (R := R)
    let A := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R
    ∃ i : X ⟶ Proj A, IsClosedImmersion i ∧
      i ≫ Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap R (A 0))) = a

def GenericallyFinite {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∃ U : Y.Opens, Dense (U : Set Y) ∧ Dense ((f ⁻¹ᵁ U : X.Opens) : Set X) ∧
    IsFinite (f ∣_ U)

def fiberMap {S X Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S) (f : X ⟶ Y)
    (h : f ≫ b = a) (p : S) : a.fiber p ⟶ b.fiber p :=
  pullback.map _ _ _ _ f (𝟙 _) (𝟙 _) (by simpa using h.symm) (by simp)

def FiniteDegree {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) : Prop :=
  IsFinite f ∧ Flat f ∧ ∀ y : Y, f.finrank y = n

def zeroPrime (R : Type u) [CommRing R] [IsDomain R] : PrimeSpectrum R := ⊥

theorem main :
    ∀ (K : Type u) [Field K] [NumberField K]
    {X Y : Scheme.{u}} (a : X ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers K)))
    (b : Y ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers K)))
    (f : X ⟶ Y) (h : f ≫ b = a) (n : ℕ)
    [Flat a] [Flat b],
    ProjectiveOver a → ProjectiveOver b →
    Normal X → Normal Y →
    topologicalKrullDim X = 2 → topologicalKrullDim Y = 2 →
    GenericallyFinite f →
    SmoothOfRelativeDimension 1 (a.fiberToSpecResidueField (zeroPrime (NumberField.RingOfIntegers K))) →
    SmoothOfRelativeDimension 1 (b.fiberToSpecResidueField (zeroPrime (NumberField.RingOfIntegers K))) →
    FiniteDegree (fiberMap a b f h (zeroPrime (NumberField.RingOfIntegers K))) n →
    {p : PrimeSpectrum (NumberField.RingOfIntegers K) |
      p ≠ ⊥ ∧ ¬ FiniteDegree (fiberMap a b f h p) n}.Finite := by
  sorry

end

end OMA.S_mo_130575
