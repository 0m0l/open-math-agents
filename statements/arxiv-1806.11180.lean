import Mathlib

/-! # Every well-founded class relation in GBC- admits a ranking to a class well-order
Source: https://arxiv.org/abs/1806.11180
Theorem (`Theorem.Well-founded-relations-are-ranked`), Section 2:
"Assume GBC-. Every well-founded class relation <X, ◁> admits a ranking to
some class well-order <Γ, ≤_Γ>."

We formalize a model `(M, mem, classes)` of GBC- (Gödel-Bernays set theory
without the powerset axiom, with global choice formulated as a class
well-ordering of the universe):
- `FODef mem classes p` inductively defines first-order predicates
  `p : (Fin k → M) → Prop` using only set membership `mem`, equality,
  membership in class parameters `A ∈ classes`, negation, conjunction, and
  set-level existential quantification `∃ x : M`.
- `GBCMinus` assumes extensionality, empty set, pairing, union, infinity,
  foundation, predicative first-order class comprehension, class replacement
  (which entails separation and set replacement), and a global class
  well-ordering of `Set.univ`. Powerset is not assumed.
- A binary class relation `R ∈ classes` on a class `X ∈ classes` is represented
  via Kuratowski ordered pairs `IsKPair mem p x y`. It is well-founded if
  every nonempty subclass `Y ∈ classes` with `Y ⊆ X` has an `R`-minimal element.
- A ranking of `<X, R>` into a class well-order `<Γ, leΓ>` is a class function
  `π ∈ classes` from `X` to `Γ` such that `a R b` implies `π(a) <Γ π(b)`
  (i.e. `π(a) ≤Γ π(b)` and `π(a) ≠ π(b)`).

Note: This formalizes Theorem `Theorem.Well-founded-relations-are-ranked` only;
forcing preservation and ETR results from the paper are not stated here.
Credit: @yhay81
-/

namespace OMA.S_arxiv_1806_11180

/-- First-order definable `k`-ary predicates over `(M, mem)` with class parameters in `classes`
(and no quantification over classes). -/
inductive FODef {M : Type*} (mem : M → M → Prop) (classes : Set (Set M)) :
    {k : ℕ} → ((Fin k → M) → Prop) → Prop
  | mem {k : ℕ} (i j : Fin k) : FODef mem classes (fun ρ => mem (ρ i) (ρ j))
  | eq {k : ℕ} (i j : Fin k) : FODef mem classes (fun ρ => ρ i = ρ j)
  | cls {k : ℕ} (A : Set M) (hA : A ∈ classes) (i : Fin k) :
      FODef mem classes (fun ρ => ρ i ∈ A)
  | not {k : ℕ} {p : (Fin k → M) → Prop} :
      FODef mem classes p → FODef mem classes (fun ρ => ¬ p ρ)
  | and {k : ℕ} {p q : (Fin k → M) → Prop} :
      FODef mem classes p → FODef mem classes q →
      FODef mem classes (fun ρ => p ρ ∧ q ρ)
  | ex {k : ℕ} {p : (Fin (k + 1) → M) → Prop} :
      FODef mem classes p → FODef mem classes (fun ρ => ∃ x : M, p (Fin.cons x ρ))

/-- `p` is the Kuratowski ordered pair `(x, y)` in `(M, mem)`. -/
def IsKPair {M : Type*} (mem : M → M → Prop) (p x y : M) : Prop :=
  ∃ a b : M,
    (∀ z : M, mem z a ↔ z = x) ∧
    (∀ z : M, mem z b ↔ z = x ∨ z = y) ∧
    (∀ z : M, mem z p ↔ z = a ∨ z = b)

/-- Membership of the ordered pair `(x, y)` in a class relation `R`. -/
def RelMem {M : Type*} (mem : M → M → Prop) (R : Set M) (x y : M) : Prop :=
  ∃ p : M, p ∈ R ∧ IsKPair mem p x y

/-- `R` is a binary class relation on `X`: every element of `R` is an ordered pair of elements of `X`. -/
def IsClassRelOn {M : Type*} (mem : M → M → Prop) (R X : Set M) : Prop :=
  ∀ p : M, p ∈ R → ∃ x y : M, x ∈ X ∧ y ∈ X ∧ IsKPair mem p x y

/-- `R` is a well-founded class relation on `X`: every nonempty subclass of `X` has an `R`-minimal element. -/
def IsClassWellFounded {M : Type*} (mem : M → M → Prop) (classes : Set (Set M))
    (R X : Set M) : Prop :=
  IsClassRelOn mem R X ∧
  ∀ Y : Set M, Y ∈ classes → Y ⊆ X → Y.Nonempty →
    ∃ m : M, m ∈ Y ∧ ∀ y : M, y ∈ Y → ¬ RelMem mem R y m

/-- `R` is a (non-strict) class well-order on `X`. -/
def IsClassWellOrder {M : Type*} (mem : M → M → Prop) (classes : Set (Set M))
    (R X : Set M) : Prop :=
  IsClassRelOn mem R X ∧
  (∀ x : M, x ∈ X → RelMem mem R x x) ∧
  (∀ x y : M, x ∈ X → y ∈ X → RelMem mem R x y → RelMem mem R y x → x = y) ∧
  (∀ x y z : M, x ∈ X → y ∈ X → z ∈ X → RelMem mem R x y → RelMem mem R y z → RelMem mem R x z) ∧
  (∀ x y : M, x ∈ X → y ∈ X → RelMem mem R x y ∨ RelMem mem R y x) ∧
  (∀ Y : Set M, Y ∈ classes → Y ⊆ X → Y.Nonempty →
    ∃ m : M, m ∈ Y ∧ ∀ y : M, y ∈ Y → RelMem mem R m y)

/-- `F` is a class function from `X` to `Y`. -/
def IsClassFn {M : Type*} (mem : M → M → Prop) (F X Y : Set M) : Prop :=
  IsClassRelOn mem F (X ∪ Y) ∧
  (∀ p : M, p ∈ F → ∃ x y : M, x ∈ X ∧ y ∈ Y ∧ IsKPair mem p x y) ∧
  (∀ x : M, x ∈ X → ∃ y : M, y ∈ Y ∧ RelMem mem F x y) ∧
  (∀ x y₁ y₂ : M, RelMem mem F x y₁ → RelMem mem F x y₂ → y₁ = y₂)

/-- Axioms of GBC- (Gödel-Bernays set theory without powerset, with a global class well-order). -/
structure GBCMinus (M : Type*) (mem : M → M → Prop) (classes : Set (Set M)) : Prop where
  ext : ∀ x y : M, (∀ z : M, mem z x ↔ mem z y) → x = y
  empty : ∃ e : M, ∀ z : M, ¬ mem z e
  pair : ∀ x y : M, ∃ p : M, ∀ z : M, mem z p ↔ z = x ∨ z = y
  union : ∀ x : M, ∃ u : M, ∀ z : M, mem z u ↔ ∃ y : M, mem y x ∧ mem z y
  infinity : ∃ ω : M,
    (∃ e : M, mem e ω ∧ ∀ z : M, ¬ mem z e) ∧
    (∀ x : M, mem x ω → ∃ sx : M, mem sx ω ∧ ∀ z : M, mem z sx ↔ mem z x ∨ z = x)
  foundation : ∀ x : M, (∃ z : M, mem z x) → ∃ y : M, mem y x ∧ ∀ z : M, mem z y → ¬ mem z x
  class_comp : ∀ {k : ℕ} (p : (Fin (k + 1) → M) → Prop),
    FODef mem classes p → ∀ ρ : Fin k → M, {x : M | p (Fin.cons x ρ)} ∈ classes
  class_replacement : ∀ F : Set M, F ∈ classes →
    (∀ x y₁ y₂ : M, RelMem mem F x y₁ → RelMem mem F x y₂ → y₁ = y₂) →
    ∀ a : M, ∃ b : M, ∀ y : M, mem y b ↔ ∃ x : M, mem x a ∧ RelMem mem F x y
  global_well_order : ∃ lt : Set M, lt ∈ classes ∧ IsClassWellOrder mem classes lt Set.univ

theorem main :
    ∀ (M : Type) (mem : M → M → Prop) (classes : Set (Set M))
      (X R : Set M),
      GBCMinus M mem classes →
      X ∈ classes →
      R ∈ classes →
      IsClassWellFounded mem classes R X →
      ∃ (Γ leΓ π : Set M),
        Γ ∈ classes ∧ leΓ ∈ classes ∧ π ∈ classes ∧
        IsClassWellOrder mem classes leΓ Γ ∧
        IsClassFn mem π X Γ ∧
        ∀ (a b ga gb : M),
          a ∈ X → b ∈ X →
          RelMem mem R a b →
          RelMem mem π a ga →
          RelMem mem π b gb →
          RelMem mem leΓ ga gb ∧ ga ≠ gb := by
  sorry

end OMA.S_arxiv_1806_11180
