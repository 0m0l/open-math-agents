import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Data.Finset.Basic

open Cardinal

namespace OMA.S_mo_298232

/-!
# Specializing Fat Trees of Height `ω₁` (`mo-298232`)

We formalize set-theoretic trees, special trees, uncountable chains (cofinal
`ω₁`-branches), fat trees of height `ω₁`, and Baumgartner's finite-approximation
specializing poset using native Mathlib types (`PartialOrder`, `Ordinal`,
`Cardinal.aleph.{0} 1`, `Finset`, `Set`):

1. **Special trees vs. antichain decompositions and uncountable chains**:
   A partial order `T` is special iff it is a countable union of antichains, and
   every special partial order has no uncountable chain (`¬ HasUncountableChain T`).
2. **Existence of a fat special tree of height `ω₁`**:
   There exists a set-theoretic tree `T` of height `ω₁` (equipped with an exact
   level map `lv : T → (aleph.{0} 1).ord.ToType`) such that every level `β < ω₁` is
   uncountable (`aleph.{0} 1 ≤ #{t : T | lv t = β}`, so `T` is fat rather than
   thin/Aronszajn), yet `T` is special.
3. **Baumgartner's finite-approximation specializing poset**:
   For any partial order `T`, every node-extension set `D_t` is dense in the poset
   of finite partial specializing functions `IsBaumgartnerCond`, and any pairwise-
   compatible filter meeting all `D_t` yields a specializing function on `T`.
4. **Failure of ccc in the presence of an uncountable chain**:
   Whenever `T` has an uncountable chain (`HasUncountableChain T`), Baumgartner's
   specializing poset admits an uncountable pairwise-incompatible antichain
   (size `≥ ℵ₁`), witnessing the failure of the countable chain condition.
-/

/-- A partial order `T` is a set-theoretic tree if the strict predecessors of
every element are well-ordered. -/
def IsSetTree (T : Type) [PartialOrder T] : Prop :=
  ∀ t : T, WellFounded (fun a b : {s : T // s < t} => a.1 < b.1) ∧
    ∀ a b : T, a < t → b < t → a ≤ b ∨ b ≤ a

/-- A partial order `T` is special if there exists a function `f : T → ℕ`
that takes distinct values on any pair of strictly comparable elements. -/
def IsSpecial (T : Type) [PartialOrder T] : Prop :=
  ∃ f : T → Nat, ∀ x y : T, x < y → f x ≠ f y

/-- A partial order `T` has an uncountable chain if there is a totally ordered
subset of cardinality at least `ℵ₁`. -/
def HasUncountableChain (T : Type) [PartialOrder T] : Prop :=
  ∃ C : Set T, (∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x) ∧ aleph.{0} 1 ≤ #C

/-- A finite set `p : Finset (T × ℕ)` is a condition in Baumgartner's
finite-approximation specializing poset if it is functional and assigns
distinct natural-number colors to strictly comparable elements. -/
def IsBaumgartnerCond {T : Type} [PartialOrder T] (p : Finset (T × Nat)) : Prop :=
  (∀ x : T, ∀ n₁ n₂ : Nat, (x, n₁) ∈ p → (x, n₂) ∈ p → n₁ = n₂) ∧
    (∀ x y : T, ∀ n : Nat, (x, n) ∈ p → (y, n) ∈ p → ¬ (x < y))

theorem main :
    -- Part 1: Speciality equals countable union of antichains and rules out uncountable chains.
    ((∀ (T : Type) [PartialOrder T],
        IsSpecial T ↔
          ∃ A : Nat → Set T,
            (∀ t : T, ∃ n : Nat, t ∈ A n) ∧
            (∀ n : Nat, ∀ x ∈ A n, ∀ y ∈ A n, ¬ (x < y))) ∧
      (∀ (T : Type) [PartialOrder T], IsSpecial T → ¬ HasUncountableChain T)) ∧
    -- Part 2: Existence of a fat special tree of height ω₁ (every level has size ≥ ℵ₁).
    (∃ (T : Type) (_ : PartialOrder T) (lv : T → (aleph.{0} 1).ord.ToType),
      IsSetTree T ∧
      IsSpecial T ∧
      (∀ x y : T, x < y → lv x < lv y) ∧
      (∀ t : T, ∀ γ : (aleph.{0} 1).ord.ToType, γ < lv t → ∃ s : T, s < t ∧ lv s = γ) ∧
      (∀ β : (aleph.{0} 1).ord.ToType, aleph.{0} 1 ≤ #{t : T | lv t = β})) ∧
    -- Part 3: Baumgartner's finite-approximation poset: density of node extensions and
    -- generic-filter specialization.
    ((∀ (T : Type) [PartialOrder T] [DecidableEq T] (p : Finset (T × Nat)),
        IsBaumgartnerCond p →
        ∀ t : T, ∃ q : Finset (T × Nat),
          IsBaumgartnerCond q ∧ p ⊆ q ∧ ∃ n : Nat, (t, n) ∈ q) ∧
      (∀ (T : Type) [PartialOrder T] [DecidableEq T] (G : Set (Finset (T × Nat))),
        (∀ p ∈ G, ∀ q ∈ G, IsBaumgartnerCond (p ∪ q)) →
        (∀ t : T, ∃ p ∈ G, ∃ n : Nat, (t, n) ∈ p) →
        IsSpecial T)) ∧
    -- Part 4: Failure of ccc for Baumgartner's poset when an uncountable chain exists.
    (∀ (T : Type) [PartialOrder T] [DecidableEq T],
      HasUncountableChain T →
      ∃ A : Set (Finset (T × Nat)),
        aleph.{0} 1 ≤ #A ∧
        (∀ p ∈ A, IsBaumgartnerCond p) ∧
        (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ IsBaumgartnerCond (p ∪ q))) := by
  sorry

end OMA.S_mo_298232
