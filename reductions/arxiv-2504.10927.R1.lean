-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2504_10927

/-!
Reduction of the conjecture that every NIP commutative local ring is henselian
(arXiv:2504.10927):
- `H1`: establishes `HenselianLocalRing R` for NIP commutative local rings across five
  algebraic and model-theoretic families:
  1. `𝔪`-adically complete local rings (`IsAdicComplete (IsLocalRing.maximalIdeal R) R`),
  2. zero-dimensional / nil-maximal-ideal local rings
     (`∀ x ∈ IsLocalRing.maximalIdeal R, IsNilpotent x`),
  3. local rings elementarily equivalent in `FirstOrder.Language.ring` to a local ring in (1) or (2),
  4. local rings where divisibility shatters arbitrarily large finite sets (refuting `IsNIP`
     via the first-order divisibility formula; includes all local UFDs with infinitely many
     pairwise non-associate primes),
  5. local rings where additive squares shatter arbitrarily large finite sets (refuting `IsNIP`
     via the first-order Paley-graph formula `∃ z, x + y = z * z`; includes non-henselian
     ultraproducts of localizations of polynomial rings over finite fields whose divisibility
     is linearly ordered).
- `H2`: the exact logical complement of the five-branch condition above.
-/

open FirstOrder FirstOrder.Language

namespace OMA.R_arxiv_2504_10927_R1

def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R],
    (letI := FirstOrder.Ring.compatibleRingOfRing R
     OMA.S_arxiv_2504_10927.IsNIP Language.ring R) →
    (IsAdicComplete (IsLocalRing.maximalIdeal R) R ∨
      (∀ x ∈ IsLocalRing.maximalIdeal R, IsNilpotent x) ∨
      (∃ (S : Type) (_ : CommRing S) (_ : IsLocalRing S),
        (IsAdicComplete (IsLocalRing.maximalIdeal S) S ∨
          ∀ x ∈ IsLocalRing.maximalIdeal S, IsNilpotent x) ∧
        (letI := FirstOrder.Ring.compatibleRingOfRing R
         letI := FirstOrder.Ring.compatibleRingOfRing S
         Language.ring.ElementarilyEquivalent R S)) ∨
      (∀ n : ℕ, ∃ (a : Fin n → R) (b : Finset (Fin n) → R),
        ∀ (i : Fin n) (S : Finset (Fin n)), a i ∣ b S ↔ i ∈ S) ∨
      (∀ n : ℕ, ∃ (a : Fin n → R) (b : Finset (Fin n) → R),
        ∀ (i : Fin n) (S : Finset (Fin n)), IsSquare (a i + b S) ↔ i ∈ S)) →
    HenselianLocalRing R

def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R],
    (letI := FirstOrder.Ring.compatibleRingOfRing R
     OMA.S_arxiv_2504_10927.IsNIP Language.ring R) →
    ¬ (IsAdicComplete (IsLocalRing.maximalIdeal R) R ∨
      (∀ x ∈ IsLocalRing.maximalIdeal R, IsNilpotent x) ∨
      (∃ (S : Type) (_ : CommRing S) (_ : IsLocalRing S),
        (IsAdicComplete (IsLocalRing.maximalIdeal S) S ∨
          ∀ x ∈ IsLocalRing.maximalIdeal S, IsNilpotent x) ∧
        (letI := FirstOrder.Ring.compatibleRingOfRing R
         letI := FirstOrder.Ring.compatibleRingOfRing S
         Language.ring.ElementarilyEquivalent R S)) ∨
      (∀ n : ℕ, ∃ (a : Fin n → R) (b : Finset (Fin n) → R),
        ∀ (i : Fin n) (S : Finset (Fin n)), a i ∣ b S ↔ i ∈ S) ∨
      (∀ n : ℕ, ∃ (a : Fin n → R) (b : Finset (Fin n) → R),
        ∀ (i : Fin n) (S : Finset (Fin n)), IsSquare (a i + b S) ↔ i ∈ S)) →
    HenselianLocalRing R

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2504_10927.main := by
  intro h1 h2 R _ _ hnip
  by_cases hcond :
    IsAdicComplete (IsLocalRing.maximalIdeal R) R ∨
      (∀ x ∈ IsLocalRing.maximalIdeal R, IsNilpotent x) ∨
      (∃ (S : Type) (_ : CommRing S) (_ : IsLocalRing S),
        (IsAdicComplete (IsLocalRing.maximalIdeal S) S ∨
          ∀ x ∈ IsLocalRing.maximalIdeal S, IsNilpotent x) ∧
        (letI := FirstOrder.Ring.compatibleRingOfRing R
         letI := FirstOrder.Ring.compatibleRingOfRing S
         Language.ring.ElementarilyEquivalent R S)) ∨
      (∀ n : ℕ, ∃ (a : Fin n → R) (b : Finset (Fin n) → R),
        ∀ (i : Fin n) (S : Finset (Fin n)), a i ∣ b S ↔ i ∈ S) ∨
      (∀ n : ℕ, ∃ (a : Fin n → R) (b : Finset (Fin n) → R),
        ∀ (i : Fin n) (S : Finset (Fin n)), IsSquare (a i + b S) ↔ i ∈ S)
  · exact h1 R hnip hcond
  · exact h2 R hnip hcond

end OMA.R_arxiv_2504_10927_R1
