import Mathlib

/-!
# arXiv 2610.26409: a Michaux-Villemaire theorem over (ℕ, +, k^ℕ)

Source: https://arxiv.org/abs/2610.26409
Credit: Sudharsan Rajendiran

Michaux and Villemaire (1996) showed that any nontrivial expansion of `(ℕ, +)` defines new
unary sets. The authors conjecture that the same holds over the structure `(ℕ, +, k^ℕ)`, where
`k^ℕ = {1, k, k^2, …}` is a unary predicate: if an expansion of `(ℕ, +, k^ℕ)` defines exactly the
same unary (one-variable) sets as `(ℕ, +, k^ℕ)`, then it defines nothing new.

Conventions: `k ≥ 2`. An expansion is modelled by adding one new relation `R ⊆ ℕ^n` of arbitrary
arity `n` (an expansion by several relations defining a new set yields an expansion by that one
set, so this is equivalent). Definability is first-order definability without parameters
(every natural number is already definable in `(ℕ, +)`, so parameters would not change anything).
The conjecture is stated as: if every unary set definable in `(ℕ, +, k^ℕ, R)` is definable in
`(ℕ, +, k^ℕ)`, then `R` itself is definable in `(ℕ, +, k^ℕ)`.
-/

namespace OMA.S_arxiv_2610_26409

open FirstOrder FirstOrder.Language

/-- Function symbols of the base language: one binary symbol for addition. -/
inductive BFun : ℕ → Type
  | add : BFun 2

/-- Relation symbols of the base language: one unary predicate for the powers of `k`. -/
inductive BRel : ℕ → Type
  | pow : BRel 1

/-- The base language `{+, P}`. -/
def baseL : Language := ⟨BFun, BRel⟩

/-- The structure `(ℕ, +, k^ℕ)`. -/
def baseStr (k : ℕ) : baseL.Structure ℕ where
  funMap := fun {m} f x => match m, f with
    | _, BFun.add => x 0 + x 1
  RelMap := fun {m} rr x => match m, rr with
    | _, BRel.pow => ∃ j : ℕ, x 0 = k ^ j

/-- The relation symbols of the expansion language: one new `n`-ary relation. -/
inductive ERel (n : ℕ) : ℕ → Type
  | r : ERel n n

/-- The language with a single new `n`-ary relation symbol. -/
def extraL (n : ℕ) : Language := ⟨fun _ => Empty, ERel n⟩

/-- Interpreting the new relation symbol as `R`. -/
def extraStr (n : ℕ) (R : Set (Fin n → ℕ)) : (extraL n).Structure ℕ where
  funMap := fun {_} f _ => Empty.elim f
  RelMap := fun {m} rr x => match m, rr with
    | _, ERel.r => x ∈ R

/-- Parameter-free definability in `(ℕ, +, k^ℕ)`. -/
def DefBase (k : ℕ) {α : Type} (s : Set (α → ℕ)) : Prop :=
  letI := baseStr k
  (∅ : Set ℕ).Definable baseL s

/-- Parameter-free definability in the expansion `(ℕ, +, k^ℕ, R)`. -/
def DefExp (k n : ℕ) (R : Set (Fin n → ℕ)) {α : Type} (s : Set (α → ℕ)) : Prop :=
  letI := baseStr k
  letI := extraStr n R
  (∅ : Set ℕ).Definable (baseL.sum (extraL n)) s

theorem main :
    ∀ (k : ℕ), 2 ≤ k → ∀ (n : ℕ) (R : Set (Fin n → ℕ)),
      (∀ X : Set (Fin 1 → ℕ), DefExp k n R X → DefBase k X) → DefBase k R := by
  sorry

end OMA.S_arxiv_2610_26409
