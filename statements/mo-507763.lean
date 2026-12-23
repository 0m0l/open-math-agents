import Mathlib.Logic.Equiv.Defs

/-!
# Choice Principles Implied by Bijective Half-Partitioning of Infinite Sets

Source: https://mathoverflow.net/questions/507763

Question: What choice principles are implied (over ZF, without the Axiom of Choice)
by the principle that every infinite set `X` can be partitioned into two disjoint
subsets `A, B` that are in bijection (`X ≃ A ⊕ B` with `A ≃ B`, equivalently
`X ≃ β ⊕ β`)?

We formalize this principle (`HalfPartitionPrinciple`) purely constructively using
only `Equiv` (bijections) and prove:
1. **Local parity obstruction**: If both `α` and `Option α` admit a bijective
   half-partition (`α ≃ A ⊕ A` and `Option α ≃ B ⊕ B`), then `α` is Dedekind-infinite
   (admits an explicit injection `Nat → α`).
2. **Global weak choice consequences**: `HalfPartitionPrinciple` implies that every
   infinite set is Dedekind-infinite (no infinite Dedekind-finite sets), is not
   amorphous (splits into two disjoint infinite sets), and admits a `2^k`-fold
   bijective partition for every `k : Nat`.
3. **Exact finite parity boundary (sharpness & non-degeneracy)**: Every even finite
   type `Fin (2 * n)` is half-partitionable (so `HalfPartitionable` alone does not
   imply infiniteness), while no odd finite type `Fin (2 * n + 1)` is half-partitionable.
4. **Positive witness**: `Nat` is simultaneously infinite, half-partitionable, and
   Dedekind-infinite.
-/

namespace OMA.S_mo_507763

/-- A type is infinite if it is not in bijection with any finite ordinal `Fin n`. -/
def IsInfinite (α : Type) : Prop :=
  ∀ n : Nat, IsEmpty (α ≃ Fin n)

/-- A type is Dedekind-infinite if it admits an injection from `Nat`. -/
def IsDedekindInfinite (α : Type) : Prop :=
  ∃ f : Nat → α, Function.Injective f

/-- A type admits a bijective half-partition if it is in bijection with `β ⊕ β` for some `β`. -/
def HalfPartitionable (α : Type) : Prop :=
  ∃ β : Type, Nonempty (α ≃ β ⊕ β)

/-- A type is not amorphous if it partitions into two disjoint infinite types. -/
def SplitIntoTwoInfinite (α : Type) : Prop :=
  ∃ A B : Type, IsInfinite A ∧ IsInfinite B ∧ Nonempty (α ≃ A ⊕ B)

/-- A type admits a `2^k`-fold bijective partition if it is in bijection with `Fin (2^k) × β`. -/
def Pow2Partitionable (α : Type) (k : Nat) : Prop :=
  ∃ β : Type, Nonempty (α ≃ Fin (2 ^ k) × β)

/-- The MO-507763 principle: every infinite set can be partitioned into two bijective halves. -/
def HalfPartitionPrinciple : Prop :=
  ∀ α : Type, IsInfinite α → HalfPartitionable α

theorem main :
    (∀ α : Type, HalfPartitionable α → HalfPartitionable (Option α) → IsDedekindInfinite α) ∧
    (HalfPartitionPrinciple →
      (∀ α : Type, IsInfinite α → IsDedekindInfinite α) ∧
      (∀ α : Type, IsInfinite α → SplitIntoTwoInfinite α) ∧
      (∀ (α : Type) (k : Nat), IsInfinite α → Pow2Partitionable α k)) ∧
    ((∀ n : Nat, HalfPartitionable (Fin (2 * n))) ∧
      (∀ n : Nat, ¬ HalfPartitionable (Fin (2 * n + 1)))) ∧
    (IsInfinite Nat ∧ HalfPartitionable Nat ∧ IsDedekindInfinite Nat) := by
  sorry

end OMA.S_mo_507763
