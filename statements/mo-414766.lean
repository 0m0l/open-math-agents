import Mathlib

/-!
# Ring-theoretic characterization of a homeomorphism on prime spectra
Source: https://mathoverflow.net/questions/414766

QUESTION: Can one characterize the commutative ring maps that induce
homeomorphisms on prime spectra using only ring elements and arithmetic,
with natural numbers and finite data allowed?
ANSWER: Yes. Reflect finite radical relations and require that every target
element generate the same radical as the images of some finite source tuple.
HOW THE LEAN STATEMENT ENCODES IT: The two conditions express these radical
relations by power and finite linear combination identities. They quantify
over natural numbers, ring elements, and tuples of specified finite lengths.
There are no ideal or set quantifiers on the ring-theoretic side. The supplied
answer concerns variants involving subintegral extensions. The theorem
addresses homeomorphisms on prime spectra as asked in the main question.
-/

namespace OMA.S_mo_414766

open scoped BigOperators
open Topology

universe u v

def ReflectsPowerRelations {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    (f : A →+* B) : Prop :=
  ∀ (n : ℕ) (a : A) (x : Fin n → A),
    (∃ (k : ℕ) (b : Fin n → B), f a ^ k = ∑ i, b i * f (x i)) →
      ∃ (k : ℕ) (c : Fin n → A), a ^ k = ∑ i, c i * x i

def GeneratesPowerRelations {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    (f : A →+* B) : Prop :=
  ∀ b : B, ∃ (n : ℕ) (x : Fin n → A),
    (∃ (k : ℕ) (c : Fin n → B), b ^ k = ∑ i, c i * f (x i)) ∧
    (∀ i, ∃ (k : ℕ) (d : B), f (x i) ^ k = d * b)

theorem main :
    ∀ {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B),
      IsHomeomorph (PrimeSpectrum.comap f) ↔
        ReflectsPowerRelations f ∧ GeneratesPowerRelations f := by
  sorry

end OMA.S_mo_414766
