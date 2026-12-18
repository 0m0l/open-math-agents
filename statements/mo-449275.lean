import Mathlib

namespace OMA.S_mo_449275

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

-- The empty product covers points off the special fiber.
def Crossings {A : Type u} [CommRing A] [IsLocalRing A] (a : A) : Prop :=
  IsRegularLocalRing A ∧
  ∃ (n : ℕ) (p : Fin n → A) (s : Finset (Fin n)),
    n = (IsLocalRing.maximalIdeal A).spanFinrank ∧
    Ideal.span (Set.range p) = IsLocalRing.maximalIdeal A ∧
    Associated a (∏ i ∈ s, p i)

def RegularModel {A : Type u} [CommRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of A)) (π : A) : Prop :=
  Flat f ∧ ∀ x : X, Crossings
    ((StructureSheaf.toStalk A (f x) ≫ f.stalkMap x).hom π)

variable (R K : Type u) [CommRing R] [IsDomain R] [Field K] [Algebra R K]

abbrev SubExt := IntermediateField K (AlgebraicClosure K)

-- The integral closure is a DVR and the ramification index is the full degree.
def FiniteTotallyRamified (E : SubExt K) : Prop :=
  FiniteDimensional K E ∧
  IsDiscreteValuationRing (integralClosure R E) ∧
  ∃ (t : R) (π : integralClosure R E), Irreducible t ∧ Irreducible π ∧
    Associated (algebraMap R (integralClosure R E) t) (π ^ Module.finrank K E)

-- For an algebraic extension test every finite subextension.
def TotallyRamified (L : SubExt K) : Prop :=
  ∀ E : SubExt K, E ≤ L → FiniteDimensional K E → FiniteTotallyRamified R K E

variable {K} {V : Scheme.{u}}

def HasModel (v : V ⟶ Spec (CommRingCat.of K)) (E : SubExt K) : Prop :=
  let A := integralClosure R E
  let i := Spec.map (CommRingCat.ofHom (algebraMap A E))
  let j := Spec.map (CommRingCat.ofHom (algebraMap K E))
  ∃ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of A)) (π : A),
    Irreducible π ∧ RegularModel f π ∧
    ∃ e : pullback f i ≅ pullback v j,
      e.hom ≫ pullback.snd v j = pullback.snd f i

theorem main : ∀ (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CharZero (IsLocalRing.ResidueField R)] [Field K] [Algebra R K] [IsFractionRing R K]
    (V : Scheme.{u}) (v : V ⟶ Spec (CommRingCat.of K)), Smooth v →
    (∃ E : SubExt K, FiniteTotallyRamified R K E ∧ HasModel R v E) ∧
    ∀ L : SubExt K, Maximal (TotallyRamified R K) L →
      ∃ E : SubExt K, E ≤ L ∧ FiniteTotallyRamified R K E ∧ HasModel R v E := by sorry

end OMA.S_mo_449275
