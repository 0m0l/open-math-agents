import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Topology.Constructions

/-!
# Can one Cohen real add a Kurepa tree?

Source: https://mathoverflow.net/questions/492088
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

We state the indestructibility of the failure of the Kurepa hypothesis under
adding one Cohen real. A tree is coded by predecessor maps between countable
levels, padded by taking countably many disjoint copies if necessary. A name
for a natural number has disjoint open decision sets with dense union in
Cantor space. Coherence is required on common decision sets, and a dense
set of decisions distinguishes every pair of named cofinal branches. Every
basic Cohen condition has a forcing cone isomorphic to the whole forcing.
-/

namespace OMA.S_mo_492088

universe u

abbrev Level := (Cardinal.aleph (1 : Ordinal.{u})).ord.ToType
abbrev BranchIndex := (Cardinal.aleph (2 : Ordinal.{u})).ord.ToType
abbrev CantorSpace := ℕ → Bool

/-- A ground-model tree with countably many nodes on each level. -/
structure TreeCode where
  pred (a b : Level.{u}) (h : a < b) : ℕ → ℕ
  coherent (a b c : Level.{u}) (hab : a < b) (hbc : b < c) (k : ℕ) :
    pred a b hab (pred b c hbc k) = pred a c (lt_trans hab hbc) k

/-- The ground-model Kurepa hypothesis. -/
def HasKurepaTree : Prop :=
  ∃ (T : TreeCode.{u}) (branch : BranchIndex.{u} → Level.{u} → ℕ),
    Function.Injective branch ∧
    ∀ (i : BranchIndex.{u}) (a b : Level.{u}) (h : a < b),
      T.pred a b h (branch i b) = branch i a

/-- Open decision sets for a Cohen name for one natural number. -/
structure CohenNat where
  decides : ℕ → Set CantorSpace
  open_decides (k : ℕ) : IsOpen (decides k)
  dense_decides : Dense (⋃ k, decides k)
  disjoint_decides : Pairwise (fun i j => Disjoint (decides i) (decides j))

/-- A Cohen name for the predecessor maps, forced to form a tree. -/
structure CohenTreeCode where
  pred (a b : Level.{u}) (h : a < b) : ℕ → CohenNat
  coherent (a b c : Level.{u}) (hab : a < b) (hbc : b < c)
      (k j i l : ℕ) (x : CantorSpace) :
    x ∈ (pred b c hbc k).decides j →
    x ∈ (pred a b hab j).decides i →
    x ∈ (pred a c (lt_trans hab hbc) k).decides l → i = l

/-- A tree name with ℵ₂ names for branches forced to be pairwise distinct. -/
def CohenForcesKurepaTree : Prop :=
  ∃ (T : CohenTreeCode.{u}) (branch : BranchIndex.{u} → Level.{u} → CohenNat),
    (∀ (i : BranchIndex.{u}) (a b : Level.{u}) (h : a < b) (j k l : ℕ)
        (x : CantorSpace),
      x ∈ (branch i b).decides k →
      x ∈ (T.pred a b h k).decides j →
      x ∈ (branch i a).decides l → j = l) ∧
    ∀ (i j : BranchIndex.{u}), i ≠ j →
      Dense {x | ∃ (a : Level.{u}) (k l : ℕ), k ≠ l ∧
        x ∈ (branch i a).decides k ∧ x ∈ (branch j a).decides l}

/-- Adding one Cohen real preserves the failure of the Kurepa hypothesis. -/
theorem main : ¬ HasKurepaTree.{u} → ¬ CohenForcesKurepaTree.{u} := by
  sorry

end OMA.S_mo_492088
