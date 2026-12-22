import Mathlib

/-!
# A Result of Anders Bjorner: Matchings in countably infinite geometric lattices of finite height

Source: https://mathoverflow.net/questions/203288/a-result-of-anders-bjorner-matchings-in-countably-infinite-geometric-lattices-o
Credit: @agi2029

Let L be a countably infinite geometric lattice of finite height r >= 3 (an atomistic,
upper semimodular lattice in which every maximal chain has r + 1 elements). Let A be the
set of atoms (rank 1 elements), let a in A, let B = A \ {a}, and let H be the set of
coatoms / hyperplanes (rank r - 1 elements). Assume there exists an injective map
m : B -> H with b <= m b for all b in B, and assume that every injective map n : B -> H
satisfying b <= n b for all b in B is surjective (so (B, H, <=) is a critical society).
Claim: this situation is impossible (False).

Conventions:
- Every geometric lattice of finite height is automatically a complete lattice (every subset
  has a maximal finite join, which is its supremum, and dually for infima), so working over
  `[CompleteLattice L]` is mathematically equivalent while allowing direct use of Mathlib's
  `IsAtomistic`.
- Upper semimodularity is Birkhoff's standard covering condition:
  `∀ x y : L, (x ⊓ y) ⋖ x → y ⋖ (x ⊔ y)`.
- A maximal chain is a set `C : Set L` satisfying `IsChain (· ≤ ·) C` that is maximal under
  inclusion; requiring `C.encard = ((r + 1 : ℕ) : ENat)` enforces both finiteness and
  cardinality `r + 1`.
- Atoms and coatoms are Mathlib's `IsAtom` (equivalently `⊥ ⋖ x`) and `IsCoatom`
  (equivalently `x ⋖ ⊤`), packaged as `abbrev` subtypes `Atom`, `AtomWithout`, and `Coatom`.
-/

namespace OMA.S_mo_203288

/-- Birkhoff upper semimodularity in a lattice: if `x ⊓ y` is covered by `x`, then `y` is
covered by `x ⊔ y`. -/
def IsUpperSemimodular (L : Type) [Lattice L] : Prop :=
  ∀ x y : L, (x ⊓ y) ⋖ x → y ⋖ (x ⊔ y)

/-- `C` is a maximal chain in `L` under `(· ≤ ·)`. -/
def IsMaximalChain {L : Type} [PartialOrder L] (C : Set L) : Prop :=
  IsChain (· ≤ ·) C ∧ ∀ C' : Set L, IsChain (· ≤ ·) C' → C ⊆ C' → C' = C

/-- A geometric lattice of finite height `r`: atomistic, upper semimodular, and every
maximal chain has exactly `r + 1` elements. -/
def IsGeometricLatticeOfHeight (L : Type) [CompleteLattice L] (r : ℕ) : Prop :=
  IsAtomistic L ∧ IsUpperSemimodular L ∧
    ∀ C : Set L, IsMaximalChain C → C.encard = ((r + 1 : ℕ) : ENat)

/-- The subtype of atoms (rank 1 elements) of `L`. -/
abbrev Atom (L : Type) [PartialOrder L] [OrderBot L] : Type :=
  { x : L // IsAtom x }

/-- The subtype `B = A \ {a}` of atoms other than a fixed atom `a`. -/
abbrev AtomWithout (L : Type) [PartialOrder L] [OrderBot L] (a : Atom L) : Type :=
  { x : L // IsAtom x ∧ x ≠ a.1 }

/-- The subtype of coatoms / hyperplanes (rank `r - 1` elements) of `L`. -/
abbrev Coatom (L : Type) [PartialOrder L] [OrderTop L] : Type :=
  { x : L // IsCoatom x }

/-- In a countably infinite geometric lattice of finite height `r ≥ 3`, deleting one atom `a`
cannot produce a critical society `(A \ {a}, H, ≤)`. -/
theorem main :
    ∀ (L : Type) [CompleteLattice L] [Countable L] [Infinite L] (r : ℕ),
      3 ≤ r →
      IsGeometricLatticeOfHeight L r →
      ∀ (a : Atom L) (m : AtomWithout L a → Coatom L),
        Function.Injective m →
        (∀ b : AtomWithout L a, b.1 ≤ (m b).1) →
        (∀ n : AtomWithout L a → Coatom L,
          Function.Injective n →
          (∀ b : AtomWithout L a, b.1 ≤ (n b).1) →
          Function.Surjective n) →
        False := by
  sorry

end OMA.S_mo_203288
