import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# The tallest possible Knörr lattice

Source: https://mathoverflow.net/questions/159657/the-tallest-possible-lattice
Formalization: accorneroluca, with Codex (gpt-6).

A choice of basis identifies a free lattice of finite rank with a matrix
representation. Its equivariant endomorphisms are the commuting matrices.
The defect of a block is the exponent of the largest order of a p-subgroup
on which its Brauer image is nonzero (Linckelmann, “Varieties for modules
over a block”, p. 331). That image keeps the coefficients in the centralizer
of the subgroup after reduction to the residue field.

The final question asks for the bound for all Knörr lattices. We write it as
`h + 2 ≤ d`, which retains the integer inequality even at defects zero and
one. The preceding discussion singles out positive heights. Requiring
`0 < h` would give a different question at those small defects.
-/

namespace OMA.S_mo_159657

abbrev Mat (O : Type*) (r : ℕ) := Matrix (Fin r) (Fin r) O

/-- Trace ideal of the equivariant endomorphisms satisfying a predicate. -/
def traceIdeal {O G : Type*} [CommRing O] [Group G] {r : ℕ}
    (ρ : G →* Mat O r) (test : Mat O r → Prop) : Ideal O :=
  Ideal.span {t | ∃ A : Mat O r, (∀ g, A * ρ g = ρ g * A) ∧ test A ∧ A.trace = t}

def isKnorr {O G : Type*} [CommRing O] [Group G] {r : ℕ} (ρ : G →* Mat O r) : Prop :=
  traceIdeal ρ (fun A => ¬ IsUnit A) < traceIdeal ρ IsUnit

def centralIdempotent {A : Type*} [Ring A] (b : A) : Prop :=
  b * b = b ∧ ∀ x : A, b * x = x * b

/-- A primitive central idempotent of the integral group algebra. -/
def blockIdem {O G : Type*} [CommRing O] [Group G] (b : MonoidAlgebra O G) : Prop :=
  b ≠ 0 ∧ centralIdempotent b ∧
    ∀ c, centralIdempotent c → b * c = c → c = 0 ∨ c = b

/-- The block acts as the identity on the lattice. -/
def belongs {O G : Type*} [CommRing O] [Group G] [Fintype G] {r : ℕ}
    (ρ : G →* Mat O r) (b : MonoidAlgebra O G) : Prop :=
  ∑ g : G, b.coeff g • ρ g = 1

def brauerNonzero {O G : Type*} [CommRing O] [IsLocalRing O] [Group G]
    (b : MonoidAlgebra O G) (P : Subgroup G) : Prop :=
  ∃ g : G, b.coeff g ∉ IsLocalRing.maximalIdeal O ∧ ∀ x ∈ P, x * g = g * x

def hasDefect {O G : Type*} [CommRing O] [IsLocalRing O] [Group G]
    (b : MonoidAlgebra O G) (p d : ℕ) : Prop :=
  (∃ P : Subgroup G, Nat.card P = p ^ d ∧ brauerNonzero b P) ∧
    ∀ (P : Subgroup G) (k : ℕ), Nat.card P = p ^ k → brauerNonzero b P → k ≤ d

def exactPower (p a m : ℕ) : Prop := p ^ a ∣ m ∧ ¬ p ^ (a + 1) ∣ m

/-- The prime p has zero image in the residue field, so it is its characteristic. -/
def heightBound : Prop :=
  ∀ (O G : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Group G] [Fintype G]
    (p : ℕ), p.Prime → (p : O) ∈ IsLocalRing.maximalIdeal O →
    ∀ (r : ℕ) (ρ : G →* Mat O r) (b : MonoidAlgebra O G) (a d h : ℕ),
      0 < r → isKnorr ρ → blockIdem b → belongs ρ b → hasDefect b p d →
      exactPower p a (Nat.card G) → exactPower p (a - d + h) r → h + 2 ≤ d

theorem main : heightBound := by
  sorry

end OMA.S_mo_159657
