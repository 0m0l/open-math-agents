import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Regular.RegularSequence

/-!
# Embedding an affine scheme as a divisor

Source: https://mathoverflow.net/questions/306718
Question by Lisa S. Formalization by @deepqntm.

This is the Cohen–Macaulay question with the Serre `S₂` hypothesis from the
edited post. Cohen–Macaulayness and `S₂` are stated through regular sequences
in the local rings at all prime ideals.
-/

namespace OMA.S_mo_306718

open scoped ENat

/-- Local depth at least `n` means that the maximal ideal contains a
regular sequence of length `n`. -/
def DepthAtLeast (R : Type*) [CommRing R] [IsLocalRing R] (n : ℕ) : Prop :=
  ∃ xs : List R, xs.length = n ∧
    (∀ x ∈ xs, x ∈ IsLocalRing.maximalIdeal R) ∧ RingTheory.Sequence.IsRegular R xs

def IsS2 (R : Type*) [CommRing R] : Prop :=
  ∀ (P : Ideal R) [P.IsPrime] (n : ℕ),
    n ≤ 2 → ((n : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime P) →
      DepthAtLeast (Localization.AtPrime P) n

def IsCohenMacaulay (R : Type*) [CommRing R] : Prop :=
  ∀ (P : Ideal R) [P.IsPrime] (n : ℕ),
    ((n : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime P) →
      DepthAtLeast (Localization.AtPrime P) n

universe u

theorem main :
    ∀ (A : Type u) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A], IsS2 A →
      ∃ (B : Type u) (ringStructure : CommRing B),
        letI := ringStructure
        ∃ algebraStructure : Algebra ℂ B,
          letI := algebraStructure
          Algebra.FiniteType ℂ B ∧
            ∃ b : B, b ≠ 0 ∧ b ∈ nonZeroDivisors B ∧
              Nonempty ((B ⧸ Ideal.span ({b} : Set B)) ≃ₐ[ℂ] A) ∧
              IsCohenMacaulay (Localization.Away b) := by
  sorry

end OMA.S_mo_306718
