import Mathlib.RepresentationTheory.Character
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.GroupTheory.PGroup
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Real characters in nilpotent blocks

Source: Benjamin Sambale, https://arxiv.org/abs/2301.13440v1, Conjectures B and C.
Credit: @samuelmichelich

We use a complete splitting 2-modular system for the finite group. The field of fractions
contains a primitive root of unity of order `|G|` and the residue field is algebraically
closed of characteristic 2. Ordinary characters are their trace functions over this
splitting field. Their values and Frobenius–Schur indicators represent the usual complex
characters and indicators.

A block is a primitive central idempotent. Its ordinary characters are those on whose
representations the lifted block idempotent acts as the identity. The Brauer map at a
2-subgroup retains precisely the coefficients in its centralizer. For nilpotence we
use the Broué–Puig condition on every Brauer pair of the block.

In Proposition 6 and Definition 7, the central character of the block takes a nonzero
value on the sum of a defect class. We express this by requiring that the class sum acts
nontrivially on a simple module in the block. The center acts by the block's central
character on every such module. For Conjecture C, the character of a projective
indecomposable lattice is the trace after extending scalars to the field of fractions.
-/

namespace OMA.S_arxiv_2301_13440

open Classical

noncomputable section

/-- A central idempotent is primitive when its only central idempotent summands
are zero and itself. -/
def IsBlockIdempotent {R : Type*} [Ring R] (b : R) : Prop :=
  b ≠ 0 ∧ b * b = b ∧ (∀ z : R, Commute b z) ∧
    ∀ a : R, a * a = a → (∀ z : R, Commute a z) → a * b = a → a = 0 ∨ a = b

variable {G : Type*} [Group G] [Fintype G]

/-- A real block is fixed by the inversion of the group elements in its idempotent. -/
def IsRealBlock {F : Type*} [Field F] (b : MonoidAlgebra F G) : Prop :=
  ∀ g : G, b.coeff g⁻¹ = b.coeff g

/-- The Brauer map on elements invariant under conjugation by `Q`, expressed by
retaining the coefficients of the centralizer of `Q`. -/
def brauerImage {F : Type*} [Field F] (Q : Subgroup G) (b : MonoidAlgebra F G) :
    MonoidAlgebra F (Subgroup.centralizer (Q : Set G)) :=
  ∑ x : Subgroup.centralizer (Q : Set G), MonoidAlgebra.single x (b.coeff (x : G))

/-- The stabilizer of a Brauer pair inside the normalizer of its subgroup. -/
def brauerPairNormalizer {F : Type*} [Field F] (Q : Subgroup G)
    (e : MonoidAlgebra F (Subgroup.centralizer (Q : Set G))) : Set G :=
  {g | g ∈ Subgroup.normalizer (Q : Set G) ∧
    ∀ x y : Subgroup.centralizer (Q : Set G), (y : G) = g * (x : G) * g⁻¹ →
      e.coeff y = e.coeff x}

/-- The Broué–Puig nilpotence condition at every Brauer pair of the block.
The normalizer modulo the centralizer has order a power of two. -/
def IsNilpotentBlock {F : Type*} [Field F] (b : MonoidAlgebra F G) : Prop :=
  ∀ (Q : Subgroup G), IsPGroup 2 Q →
    ∀ e : MonoidAlgebra F (Subgroup.centralizer (Q : Set G)),
      IsBlockIdempotent e → brauerImage Q b * e ≠ 0 →
      ∃ j : ℕ, Nat.card (brauerPairNormalizer Q e) =
        Nat.card (Subgroup.centralizer (Q : Set G)) * 2 ^ j

/-- The elements which conjugate `x` to `x` or to its inverse. -/
def extendedCentralizer (x : G) : Set G :=
  {g | g * x * g⁻¹ = x ∨ g * x * g⁻¹ = x⁻¹}

/-- The central character of the block is nonzero on the class sum of `x`. -/
def ClassSumActsNontrivially {F : Type*} [Field F] (b : MonoidAlgebra F G) (x : G) :
    Prop :=
  ∃ (d : ℕ) (ρ : Representation F G (Fin d → F)),
    ρ.IsIrreducible ∧ ρ.asAlgebraHom b = 1 ∧
      (∑ y ∈ Finset.univ.filter (IsConj x), ρ y) ≠ 0

/-- A Gow–Murray defect pair, obtained from a real defect class of the block. -/
def IsDefectPair {F : Type*} [Field F] (b : MonoidAlgebra F G) (D E : Subgroup G) :
    Prop :=
  ∃ x : G, IsConj x x⁻¹ ∧ b.coeff x ≠ 0 ∧ ClassSumActsNontrivially b x ∧
    (E : Set G) ⊆ extendedCentralizer x ∧
    Nat.card E = 2 ^ (Nat.card (extendedCentralizer x)).factorization 2 ∧
    D = E ⊓ Subgroup.centralizer ({x} : Set G)

/-- Irreducible ordinary characters, represented by their trace functions. -/
def irreducibleCharacters (K H : Type*) [Field K] [Group H] : Set (H → K) :=
  {χ | ∃ (d : ℕ) (ρ : Representation K H (Fin d → K)),
    ρ.IsIrreducible ∧ χ = ρ.character}

/-- The irreducible characters in a block of the split group algebra. -/
def blockCharacters {K : Type*} [Field K] (b : MonoidAlgebra K G) : Set (G → K) :=
  {χ | ∃ (d : ℕ) (ρ : Representation K G (Fin d → K)),
    ρ.IsIrreducible ∧ ρ.asAlgebraHom b = 1 ∧ χ = ρ.character}

/-- A character has height `h` when the exponent of 2 in its degree exceeds
the exponent of 2 in the defect index by `h`. -/
def HasHeight {K H : Type*} [Field K] [Group H] (χ : H → K) (index h : ℕ) : Prop :=
  ∃ d : ℕ, χ 1 = (d : K) ∧ d.factorization 2 = index.factorization 2 + h

/-- The Frobenius–Schur indicator, also used linearly on projective characters. -/
def frobeniusSchur {K H : Type*} [Field K] [Group H] [Fintype H] (χ : H → K) : K :=
  (∑ x : H, χ (x ^ 2)) / Fintype.card H

/-- The contribution from the extended defect group in Conjecture B.
For a non-principal real block, the defect group has index two in the extended
defect group, so each term from `E \ D` has its square in `D`. -/
def gowIndicator {K : Type*} [Field K] (D E : Subgroup G) (χ : D → K) : K :=
  (∑ x : E, if (x : G) ∈ D then 0 else
    ∑ y ∈ Finset.univ.filter (fun y : D => (y : G) = (x : G) ^ 2), χ y) / Nat.card D

/-- The ordinary characters of the projective indecomposable lattices in the block.
A nonzero lattice is indecomposable when its commuting idempotent endomorphisms
are zero or the identity. -/
def projectiveIndecomposableCharacters {O K : Type*} [CommRing O] [Field K] [Algebra O K]
    (b : MonoidAlgebra O G) : Set (G → K) :=
  {Φ | ∃ (d : ℕ) (ρ : Representation O G (Fin d → O)), 0 < d ∧
    Module.Projective (MonoidAlgebra O G) ρ.asModule ∧
    ρ.asAlgebraHom b = 1 ∧
    (∀ a : Module.End O (Fin d → O), a * a = a →
      (∀ g : G, Commute a (ρ g)) → a = 0 ∨ a = 1) ∧
    Φ = fun g => algebraMap O K (LinearMap.trace O (Fin d → O) (ρ g))}

/-- Sambale's Conjectures B and C. -/
theorem main :
    ∀ (G : Type*) [Group G] [Fintype G]
      (O : Type*) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
      [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
      [CharP (IsLocalRing.ResidueField O) 2] [IsAlgClosed (IsLocalRing.ResidueField O)]
      (K : Type*) [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K],
      (∃ z : K, IsPrimitiveRoot z (Fintype.card G)) →
      ∀ (e : MonoidAlgebra O G),
        let b := MonoidAlgebra.mapRingHom G (IsLocalRing.residue O) e
        let bK := MonoidAlgebra.mapRingHom G (algebraMap O K) e
        IsBlockIdempotent e → IsBlockIdempotent b → IsRealBlock b →
        (∑ g : G, e.coeff g) = 0 →
        ∀ D E : Subgroup G, IsDefectPair b D E →
          (IsNilpotentBlock b →
            ∃ Γ : irreducibleCharacters K D ≃ blockCharacters bK,
              ∀ χ : irreducibleCharacters K D,
                (∃ h : ℕ, HasHeight χ.1 1 h ∧
                  HasHeight (Γ χ).1 (Nat.card G / Nat.card D) h) ∧
                frobeniusSchur (Γ χ).1 = gowIndicator D E χ.1) ∧
          (∀ Φ : G → K, Φ ∈ projectiveIndecomposableCharacters e →
            (∀ Ψ ∈ projectiveIndecomposableCharacters e, Ψ = Φ) →
            frobeniusSchur Φ =
              ((Finset.univ.filter (fun x : E => (x : G) ∉ D ∧ (x : G) ^ 2 = 1)).card : K)) := by
  sorry

end

end OMA.S_arxiv_2301_13440
