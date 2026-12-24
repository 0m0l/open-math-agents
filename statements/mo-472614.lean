import Mathlib.Data.Fin.Tuple.Basic

/-!
# Does this rule imply axiom of choice?

Source: https://mathoverflow.net/questions/472614

Asked by Zuhair Al-Johar on MathOverflow: if for all infinite Scott cardinals `κ` and `λ`,
`2^κ = 2^λ ↔ (κ ≤ λ < 2^κ ∨ λ ≤ κ < 2^λ)`, does adding this rule to the axioms of `ZF` imply
the axiom of choice `AC`?

We formalize this over all first-order models `(V, E)` of Zermelo-Fraenkel set theory `ZF`
(with the full first-order Separation and Replacement axiom schemas over `{∈}` and Foundation),
defining Scott cardinals via cumulative-hierarchy minimal rank (Scott's trick), cardinal ordering
and base-`2` exponentiation via internal functions, and `AC` via internal choice functions.
-/

namespace OMA.S_mo_472614

universe u

/-- First-order formulas in the language of set theory `{∈}` with `n` free de Bruijn variables. -/
inductive SetFormula : ℕ → Type
  | mem {n : ℕ} : Fin n → Fin n → SetFormula n
  | eq {n : ℕ} : Fin n → Fin n → SetFormula n
  | bot {n : ℕ} : SetFormula n
  | imp {n : ℕ} : SetFormula n → SetFormula n → SetFormula n
  | all {n : ℕ} : SetFormula (n + 1) → SetFormula n

/-- Satisfaction of a first-order `{∈}`-formula in a structure `(V, E)`. -/
def SetFormula.Holds {V : Type u} (E : V → V → Prop) :
    {n : ℕ} → SetFormula n → (Fin n → V) → Prop
  | _, .mem i j, env => E (env i) (env j)
  | _, .eq i j, env => env i = env j
  | _, .bot, _ => False
  | _, .imp φ ψ, env => φ.Holds E env → ψ.Holds E env
  | _, .all φ, env => ∀ x : V, φ.Holds E (Fin.cons x env)

/-- The structure `(V, E)` satisfies the first-order axioms of Zermelo-Fraenkel set theory `ZF`. -/
structure IsZFModel {V : Type u} (E : V → V → Prop) : Prop where
  ext : ∀ x y : V, (∀ z : V, E z x ↔ E z y) → x = y
  empty : ∃ e : V, ∀ z : V, ¬ E z e
  pair : ∀ a b : V, ∃ p : V, ∀ z : V, E z p ↔ z = a ∨ z = b
  union : ∀ x : V, ∃ u : V, ∀ z : V, E z u ↔ ∃ y : V, E z y ∧ E y x
  powerset : ∀ x : V, ∃ p : V, ∀ z : V, E z p ↔ ∀ w : V, E w z → E w x
  infinity :
    ∃ w : V, (∃ e : V, (∀ z : V, ¬ E z e) ∧ E e w) ∧
      ∀ x : V, E x w → ∃ s : V, (∀ z : V, E z s ↔ E z x ∨ z = x) ∧ E s w
  foundation : ∀ x : V, (∃ y : V, E y x) → ∃ y : V, E y x ∧ ∀ z : V, E z y → ¬ E z x
  separation :
    ∀ (k : ℕ) (φ : SetFormula (k + 1)) (env : Fin k → V) (a : V),
      ∃ s : V, ∀ z : V, E z s ↔ E z a ∧ φ.Holds E (Fin.cons z env)
  replacement :
    ∀ (k : ℕ) (φ : SetFormula (k + 2)) (env : Fin k → V) (a : V),
      (∀ x : V, E x a → ∀ y₁ y₂ : V,
        φ.Holds E (Fin.cons y₁ (Fin.cons x env)) →
        φ.Holds E (Fin.cons y₂ (Fin.cons x env)) → y₁ = y₂) →
      ∃ b : V, ∀ y : V, E y b ↔ ∃ x : V, E x a ∧ φ.Holds E (Fin.cons y (Fin.cons x env))

/-- Internal inclusion `a ⊆ b`. -/
def IsSubset {V : Type u} (E : V → V → Prop) (a b : V) : Prop :=
  ∀ z : V, E z a → E z b

/-- Transitive set: every element is a subset. -/
def IsTransitiveSet {V : Type u} (E : V → V → Prop) (x : V) : Prop :=
  ∀ y z : V, E z y → E y x → E z x

/-- Von Neumann ordinal: a transitive set of transitive sets (under Foundation, strictly
well-ordered by `E`). -/
def IsOrdinal {V : Type u} (E : V → V → Prop) (α : V) : Prop :=
  IsTransitiveSet E α ∧ ∀ x : V, E x α → IsTransitiveSet E x

/-- Ordinal successor `s = x ∪ {x}`. -/
def IsSuccSet {V : Type u} (E : V → V → Prop) (x s : V) : Prop :=
  ∀ z : V, E z s ↔ E z x ∨ z = x

/-- Nonzero limit ordinal. -/
def IsLimitOrdinal {V : Type u} (E : V → V → Prop) (α : V) : Prop :=
  IsOrdinal E α ∧ (∃ z : V, E z α) ∧ ∀ x : V, E x α → ∃ s : V, IsSuccSet E x s ∧ E s α

/-- Finite von Neumann ordinal (`n ∈ ω`). -/
def IsNatOrdinal {V : Type u} (E : V → V → Prop) (n : V) : Prop :=
  IsOrdinal E n ∧ ¬ IsLimitOrdinal E n ∧ ∀ β : V, E β n → ¬ IsLimitOrdinal E β

/-- Kuratowski ordered pair `p = {{a}, {a, b}}`. -/
def IsOrderedPair {V : Type u} (E : V → V → Prop) (a b p : V) : Prop :=
  ∀ z : V, E z p ↔ (∀ w : V, E w z ↔ w = a) ∨ (∀ w : V, E w z ↔ w = a ∨ w = b)

/-- Internal function `f : a → b` represented by its graph of Kuratowski pairs. -/
def IsFunc {V : Type u} (E : V → V → Prop) (f a b : V) : Prop :=
  (∀ p : V, E p f → ∃ x y : V, E x a ∧ E y b ∧ IsOrderedPair E x y p) ∧
    ∀ x : V, E x a →
      (∃ y : V, E y b ∧ ∃ p : V, E p f ∧ IsOrderedPair E x y p) ∧
      ∀ y₁ y₂ : V,
        (∃ p : V, E p f ∧ IsOrderedPair E x y₁ p) →
        (∃ p : V, E p f ∧ IsOrderedPair E x y₂ p) → y₁ = y₂

/-- Internal injection `f : a ↪ b`. -/
def IsInj {V : Type u} (E : V → V → Prop) (f a b : V) : Prop :=
  IsFunc E f a b ∧
    ∀ x₁ x₂ y : V, E x₁ a → E x₂ a →
      (∃ p : V, E p f ∧ IsOrderedPair E x₁ y p) →
      (∃ p : V, E p f ∧ IsOrderedPair E x₂ y p) → x₁ = x₂

/-- Internal bijection `f : a ≃ b`. -/
def IsBij {V : Type u} (E : V → V → Prop) (f a b : V) : Prop :=
  IsInj E f a b ∧
    ∀ y : V, E y b → ∃ x : V, E x a ∧ ∃ p : V, E p f ∧ IsOrderedPair E x y p

/-- Internal equinumerosity and cardinal embedding. -/
def Equinumerous {V : Type u} (E : V → V → Prop) (a b : V) : Prop :=
  ∃ f : V, IsBij E f a b

def Embeds {V : Type u} (E : V → V → Prop) (a b : V) : Prop :=
  ∃ f : V, IsInj E f a b

/-- Internal finiteness and infiniteness. -/
def IsFiniteSet {V : Type u} (E : V → V → Prop) (x : V) : Prop :=
  ∃ n : V, IsNatOrdinal E n ∧ Equinumerous E x n

def IsInfiniteSet {V : Type u} (E : V → V → Prop) (x : V) : Prop :=
  ¬ IsFiniteSet E x

/-- Cumulative-hierarchy stage `v = V_α`, given by transfinite recursion
`V_β = ⋃_{γ ∈ β} 𝒫(V_γ)` on `β ∈ α ∪ {α}`. -/
def IsVonNeumannStage {V : Type u} (E : V → V → Prop) (α v : V) : Prop :=
  IsOrdinal E α ∧
    ∃ s rng g : V,
      IsSuccSet E α s ∧
      IsFunc E g s rng ∧
      (∃ p : V, E p g ∧ IsOrderedPair E α v p) ∧
      ∀ β vb : V, E β s → (∃ p : V, E p g ∧ IsOrderedPair E β vb p) →
        ∀ z : V, E z vb ↔
          ∃ γ vg : V, E γ β ∧ (∃ p : V, E p g ∧ IsOrderedPair E γ vg p) ∧ IsSubset E z vg

/-- Minimal-stage rank: `rank(x) = α` when `α` is the least ordinal with `x ⊆ V_α`. -/
def HasRank {V : Type u} (E : V → V → Prop) (x α : V) : Prop :=
  IsOrdinal E α ∧
    (∃ v : V, IsVonNeumannStage E α v ∧ IsSubset E x v) ∧
    ∀ β v : V, E β α → IsVonNeumannStage E β v → ¬ IsSubset E x v

/-- Scott cardinal of `x`: the set of all sets equinumerous with `x` of minimal rank. -/
def IsScottCardinalOf {V : Type u} (E : V → V → Prop) (x κ : V) : Prop :=
  ∀ y : V, E y κ ↔
    Equinumerous E y x ∧
      ∀ z α β : V, Equinumerous E z x → HasRank E y α → HasRank E z β → E α β ∨ α = β

/-- Infinite Scott cardinals. -/
def IsInfiniteScottCardinal {V : Type u} (E : V → V → Prop) (κ : V) : Prop :=
  ∃ x : V, IsInfiniteSet E x ∧ IsScottCardinalOf E x κ

/-- Ordering on Scott cardinals via injections and strict inequality. -/
def ScottLe {V : Type u} (E : V → V → Prop) (κ μ : V) : Prop :=
  ∃ x y : V, E x κ ∧ E y μ ∧ Embeds E x y

def ScottLt {V : Type u} (E : V → V → Prop) (κ μ : V) : Prop :=
  ScottLe E κ μ ∧ κ ≠ μ

/-- Base-`2` exponentiation `p = 2^κ` on Scott cardinals, via the set of functions `x → 2`. -/
def IsTwoOrdinal {V : Type u} (E : V → V → Prop) (two : V) : Prop :=
  ∃ zero one : V, (∀ z : V, ¬ E z zero) ∧ IsSuccSet E zero one ∧ IsSuccSet E one two

def IsScottTwoPow {V : Type u} (E : V → V → Prop) (κ p : V) : Prop :=
  ∃ x two fn : V,
    E x κ ∧
    IsTwoOrdinal E two ∧
    (∀ f : V, E f fn ↔ IsFunc E f x two) ∧
    IsScottCardinalOf E fn p

/-- The cardinal exponentiation rule `2^κ = 2^λ ↔ (κ ≤ λ < 2^κ ∨ λ ≤ κ < 2^λ)` for all infinite
Scott cardinals `κ, λ`. -/
def ScottExpRule {V : Type u} (E : V → V → Prop) : Prop :=
  ∀ κ μ p q : V,
    IsInfiniteScottCardinal E κ →
    IsInfiniteScottCardinal E μ →
    IsScottTwoPow E κ p →
    IsScottTwoPow E μ q →
    (p = q ↔ (ScottLe E κ μ ∧ ScottLt E μ p) ∨ (ScottLe E μ κ ∧ ScottLt E κ q))

/-- The axiom of choice in `(V, E)`: every set of nonempty sets admits a choice function. -/
def AxiomOfChoice {V : Type u} (E : V → V → Prop) : Prop :=
  ∀ x : V,
    (∀ a : V, E a x → ∃ y : V, E y a) →
    ∃ u f : V,
      (∀ z : V, E z u ↔ ∃ a : V, E a x ∧ E z a) ∧
      IsFunc E f x u ∧
      ∀ a y : V, E a x → (∃ p : V, E p f ∧ IsOrderedPair E a y p) → E y a

/-- In `ZF`, the exponential rule on infinite Scott cardinals implies the axiom of choice. -/
theorem main :
    ∀ (V : Type u) (E : V → V → Prop),
      IsZFModel E → ScottExpRule E → AxiomOfChoice E := by
  sorry

end OMA.S_mo_472614
