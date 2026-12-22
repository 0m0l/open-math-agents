import Mathlib

/-!
# Recursively Pointed Sacks Forcing and Preserving ω₁

Source: https://mathoverflow.net/questions/184346

The question is whether the forcing of recursively pointed perfect subtrees
of the finite binary sequences, ordered by inclusion, preserves the ground
model's first uncountable cardinal. Pointedness says that every infinite
branch computes the membership predicate of its tree.

We express preservation by the absence of a forcing name for a partial
surjection from ℕ onto the ground-model ω₁ below any condition. Here
`D n a` consists of conditions supporting the assignment of value `a`
to input `n`. Different values in one row must be incompatible.
For each `a`, the union of the corresponding column must be dense below
the starting condition. These are the forcing conditions for a partial
function to be onto. A partial surjection from ℕ onto ω₁ exists in an
extension exactly when ω₁ is countable there.
-/

namespace OMA.S_mo_184346

abbrev Node := List Bool
abbrev RealBits := ℕ → Bool

def initial (x : RealBits) (n : ℕ) : Node := (List.range n).map x

def Branch (T : Set Node) (x : RealBits) : Prop := ∀ n, initial x n ∈ T

def bitOracle (x : RealBits) : ℕ →. ℕ := fun n => Part.some (x n).toNat

noncomputable def treeOracle (T : Set Node) : ℕ →. ℕ := by
  classical
  exact fun n => Part.some (if ∃ s ∈ T, Encodable.encode s = n then 1 else 0)

structure Perfect (T : Set Node) : Prop where
  root : [] ∈ T
  closed : ∀ ⦃s t⦄, s <+: t → t ∈ T → s ∈ T
  split : ∀ ⦃s⦄, s ∈ T → ∃ t, s <+: t ∧ t ++ [false] ∈ T ∧ t ++ [true] ∈ T

structure Condition where
  tree : Set Node
  perfect : Perfect tree
  pointed : ∀ x, Branch tree x → TuringReducible (treeOracle tree) (bitOracle x)

instance : LE Condition := ⟨fun p q => p.tree ⊆ q.tree⟩

abbrev OmegaOne := (Cardinal.aleph 1).ord.ToType

def CollapseName (p : Condition) (D : ℕ → OmegaOne → Set Condition) : Prop :=
  (∀ n a q, q ∈ D n a → q ≤ p) ∧
  (∀ n a b q r s, q ∈ D n a → r ∈ D n b → s ≤ q → s ≤ r → a = b) ∧
  (∀ a q, q ≤ p → ∃ n r, r ≤ q ∧ r ∈ D n a)

theorem main : ∀ p D, ¬ CollapseName p D := by
  sorry

end OMA.S_mo_184346
