import Mathlib

/-!
# is 'covering family' order decidable?

Source: https://mathoverflow.net/questions/254994

MathOverflow 254994 asks whether the first-order theory of the covering-family preorder `(M, ≤)`
on a model `(M, ∈)` of set theory — defined by
`X ≤ Y ↔ ∀ x ∈ X, ∃ y ∈ Y, x ⊆ y` — is decidable (as well as how this depends on the underlying
model of set theory, contrasting with Hamkins and Kikuchi's decidability of `(M, ⊆)`).

Reading formalized here:
* Standard first-order logic with equality over the binary relation symbol `≤` is represented by
  `Formula` with atomic formulas `le`, `eq`, negation `neg`, conjunction `conj`, and existential
  quantification `ex`, together with the explicit injective numbering `Formula.code`.
* `coveringLe mem X Y` is the exact covering-family relation
  `∀ x, mem x X → ∃ y, mem y Y ∧ ∀ z, mem z x → mem z y`.
* `IsSetModel M mem` records five elementary axioms satisfied by `ZFSet.{0}` and by every model
  of ZFC: extensionality, empty set, unordered pairing, union, and irreflexivity of membership
  (an immediate consequence of foundation).
* `main` states the affirmative decidability assertion that some set-theoretic model in `Type 1`
  (covering `ZFSet.{0}` as well as every small/countable model `M : Type 0` via `ULift`) has a
  decidable first-order covering-family theory; refuting `main` proves undecidability in
  `ZFSet.{0}` and in every model of ZFC.
-/

namespace OMA.S_mo_254994

/-- First-order formulas in the language of a binary relation `≤` with equality. -/
inductive Formula : Type
  /-- Atomic relation `x ≤ y`. -/
  | le (x y : ℕ) : Formula
  /-- Atomic equality `x = y`. -/
  | eq (x y : ℕ) : Formula
  /-- Negation `¬ φ`. -/
  | neg (φ : Formula) : Formula
  /-- Conjunction `φ ∧ ψ`. -/
  | conj (φ ψ : Formula) : Formula
  /-- Existential quantification `∃ x, φ`. -/
  | ex (x : ℕ) (φ : Formula) : Formula

/-- The finite set of free variables of a formula. -/
def Formula.freeVars : Formula → Finset ℕ
  | .le x y => {x, y}
  | .eq x y => {x, y}
  | .neg φ => φ.freeVars
  | .conj φ ψ => φ.freeVars ∪ ψ.freeVars
  | .ex x φ => φ.freeVars.erase x

/-- A sentence is a formula with no free variables. -/
def Formula.IsSentence (φ : Formula) : Prop :=
  φ.freeVars = ∅

/-- First-order satisfaction in a structure `(M, rel)` under variable assignment `v`. -/
def Formula.Holds {M : Type*} (rel : M → M → Prop) : Formula → (ℕ → M) → Prop
  | .le x y, v => rel (v x) (v y)
  | .eq x y, v => v x = v y
  | .neg φ, v => ¬ φ.Holds rel v
  | .conj φ ψ, v => φ.Holds rel v ∧ ψ.Holds rel v
  | .ex x φ, v => ∃ a : M, φ.Holds rel (Function.update v x a)

/-- Explicit injective Gödel numbering of formulas by natural numbers. -/
def Formula.code : Formula → ℕ
  | .le x y => Nat.pair 0 (Nat.pair x y)
  | .eq x y => Nat.pair 1 (Nat.pair x y)
  | .neg φ => Nat.pair 2 φ.code
  | .conj φ ψ => Nat.pair 3 (Nat.pair φ.code ψ.code)
  | .ex x φ => Nat.pair 4 (Nat.pair x φ.code)

/-- The covering-family preorder `X ≤ Y` on a membership structure `(M, mem)`:
every `x ∈ X` is a subset of some `y ∈ Y`. -/
def coveringLe {M : Type*} (mem : M → M → Prop) (X Y : M) : Prop :=
  ∀ x : M, mem x X → ∃ y : M, mem y Y ∧ ∀ z : M, mem z x → mem z y

/-- The complete first-order theory of `(M, coveringLe mem)`. -/
def CoveringTheory (M : Type*) (mem : M → M → Prop) : Set Formula :=
  {φ | φ.IsSentence ∧ ∀ v : ℕ → M, φ.Holds (coveringLe mem) v}

/-- Decidability of the first-order theory of `(M, coveringLe mem)`: the set of Gödel codes of
true sentences is a computable predicate on `ℕ`. -/
def HasDecidableCoveringTheory (M : Type*) (mem : M → M → Prop) : Prop :=
  ComputablePred (fun n : ℕ => ∃ φ : Formula, φ.code = n ∧ φ ∈ CoveringTheory M mem)

/-- Elementary set-theoretic axioms satisfied by `ZFSet.{0}` and by every model of ZFC:
extensionality, empty set, unordered pairing, union, and irreflexivity of membership. -/
def IsSetModel (M : Type*) (mem : M → M → Prop) : Prop :=
  (∀ x y : M, (∀ z : M, mem z x ↔ mem z y) → x = y) ∧
  (∃ e : M, ∀ z : M, ¬ mem z e) ∧
  (∀ a b : M, ∃ p : M, ∀ z : M, mem z p ↔ z = a ∨ z = b) ∧
  (∀ A : M, ∃ U : M, ∀ z : M, mem z U ↔ ∃ s : M, mem s A ∧ mem z s) ∧
  (∀ x : M, ¬ mem x x)

/-- Affirmative decidability assertion for the covering-family order `(M, ≤)`:
some model `(M, mem)` of set theory in `Type 1` (covering `ZFSet.{0}` and every small model via
`ULift`) has a decidable first-order covering-family theory. -/
theorem main :
    ∃ (M : Type 1) (mem : M → M → Prop),
      IsSetModel M mem ∧ HasDecidableCoveringTheory M mem := by
  sorry

end OMA.S_mo_254994
