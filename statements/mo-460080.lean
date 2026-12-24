import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.TeichmullerSeries
import Mathlib.RingTheory.WittVector.Truncated

/-!
# Ideals of length-two Witt vectors of a perfect valuation ring

Source: https://mathoverflow.net/questions/460080

This is the explicit question about all ideals of the length-two Witt vectors.
The valuation ring of a perfectoid tilt is a perfect valuation ring of
characteristic p, so allowing all perfect valuation rings includes the requested
ring. The coordinates below are the actual truncated Teichmüller expansion.
-/

namespace OMA.S_mo_460080

noncomputable def teich (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    (a : R) : TruncatedWittVector p 2 R :=
  WittVector.truncate 2 (WittVector.teichmuller p a)

noncomputable def layer (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    (b : R) : TruncatedWittVector p 2 R :=
  teich p b * p

noncomputable def digits (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    (a b : R) : TruncatedWittVector p 2 R :=
  teich p a + layer p b

structure IdealData (R : Type*) [CommRing R] where
  residueIdeal : Ideal R
  layerIdeal : Ideal R
  le : residueIdeal ≤ layerIdeal
  secondDigit : residueIdeal →ₗ[R] R ⧸ layerIdeal

def Represents (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R]
    (data : IdealData R) (K : Ideal (TruncatedWittVector p 2 R)) : Prop :=
  ∀ a b : R, digits p a b ∈ K ↔
    ∃ ha : a ∈ data.residueIdeal,
      Ideal.Quotient.mk data.layerIdeal b = data.secondDigit ⟨a, ha⟩

def Classifies (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] : Prop :=
    (∀ K : Ideal (TruncatedWittVector p 2 R), ∃! data : IdealData R, Represents p data K) ∧
    (∀ data : IdealData R, ∃! K : Ideal (TruncatedWittVector p 2 R), Represents p data K)

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    (∀ (R : Type*) [CommRing R] [IsDomain R] [ValuationRing R]
      [CharP R p] [PerfectRing R p], Classifies p R) ∧
    (∀ (F : Type*) [Field F] [CharP F p] [PerfectRing F p]
      (Γ : Type*) [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ),
      Classifies p v.valuationSubring) := by
  sorry

end OMA.S_mo_460080
