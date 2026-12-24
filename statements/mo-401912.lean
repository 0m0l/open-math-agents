import Mathlib

/-!
# Is $2^\mathfrak{m}<2^\mathfrak{n}\Rightarrow\mathfrak{m}<\mathfrak{n}$ equivalent to the axiom of choice?

Source: https://mathoverflow.net/questions/401912
Credit: @nlhoahiep

Question, as the source states it: "Note that $2^\mathfrak{m}<2^\mathfrak{n}\Rightarrow\mathfrak{m}<\mathfrak{n}$ follows from the axiom of choice. Is it equivalent to the axiom of choice?"

Conventions (standard readings, none stated otherwise in the source):
* Equivalence with the axiom of choice is over pure first-order Zermelo–Fraenkel set theory
  without Choice (`ZF`, no urelements/atoms), formalized using Mathlib's `FirstOrder.Language`
  with a single binary membership relation symbol `∈` and no function or constant symbols (`LSet`).
* `ZF` consists of Extensionality, Empty Set, Pairing, Union, Power Set, Infinity, Foundation,
  and the full first-order Separation and Replacement schemas (arbitrary formulas with any finite
  number of parameters).
* Functions and choice functions are encoded internally as sets of Kuratowski ordered pairs
  `⟨x, y⟩ = {{x}, {x, y}}`. The Axiom of Choice (`AC`) states that every set of nonempty sets
  admits a choice function.
* Strict cardinal inequality `|a| < |b|` (`cardLt a b`) is encoded as the existence of an internal
  injection `a ↪ b` together with the nonexistence of an internal injection `b ↪ a`, which is
  equivalent in `ZF` to `|a| ≤ |b| ∧ |a| ≠ |b|` by the Cantor–Schröder–Bernstein theorem.
* For any set `a`, the cardinal `2^|a|` is represented by the power set `𝒫(a)` (`isPowerSet p a`),
  which is equipollent in `ZF` to the set of functions `a → 2`. Thus `expStrictMono` states that
  for all sets `m, n` and their power sets `pm, pn`, `|pm| < |pn| → |m| < |n|`.
* Equivalence over `ZF` is stated via Mathlib's semantic entailment `ZF ⊨ᵇ (expStrictMono ⇔ AC)`
  (`FirstOrder.Language.Theory.ModelsBoundedFormula`), quantifying over all nonempty models of
  `ZF` in `Type 0`. Because `LSet` is countable, by Gödel's completeness theorem and the downward
  Löwenheim–Skolem theorem this is equivalent to first-order provability
  `ZF ⊢ (expStrictMono ↔ AC)` and to validity in models of `ZF` in any universe.

`main` states the positive answer.
-/

namespace OMA.S_mo_401912

open FirstOrder FirstOrder.Language

/-- The pure first-order language of set theory, with a single binary relation symbol `∈`
and no function or constant symbols. -/
def LSet : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations := fun
    | 2 => Unit
    | _ => Empty

/-- The binary membership relation symbol `∈` of `LSet`. -/
def memRel : LSet.Relations 2 := ()

/-- Free variable `i` in a bounded formula with free variables indexed by `Fin m`. -/
abbrev fv {m n : ℕ} (i : Fin m) : Fin m ⊕ Fin n := Sum.inl i

/-- Bound variable `i` (de Bruijn level `i`) in a bounded formula. -/
abbrev bv {α : Type*} {n : ℕ} (i : Fin n) : α ⊕ Fin n := Sum.inr i

/-- Atomic membership formula `x ∈ y`. -/
def mem {α : Type*} {n : ℕ} (x y : α ⊕ Fin n) : LSet.BoundedFormula α n :=
  Relations.boundedFormula₂ (L := LSet) memRel (.var x) (.var y)

/-- Atomic equality formula `x = y`. -/
def equal {α : Type*} {n : ℕ} (x y : α ⊕ Fin n) : LSet.BoundedFormula α n :=
  Term.bdEqual (L := LSet) (.var x) (.var y)

/-- `a ⊆ b`: `∀ x, x ∈ a → x ∈ b`. -/
def subsetF : LSet.Formula (Fin 2) :=
  ∀' (mem (bv 0) (fv 0) ⟹ mem (bv 0) (fv 1))

def subset {α : Type*} {n : ℕ} (a b : α ⊕ Fin n) : LSet.BoundedFormula α n :=
  BoundedFormula.relabel ![a, b] subsetF

/-- `a = ∅`: `∀ x, x ∉ a`. -/
def isEmptyF : LSet.Formula (Fin 1) :=
  ∀' ∼(mem (bv 0) (fv 0))

def isEmpty {α : Type*} {n : ℕ} (a : α ⊕ Fin n) : LSet.BoundedFormula α n :=
  BoundedFormula.relabel ![a] isEmptyF

/-- `a ≠ ∅`: `∃ x, x ∈ a`. -/
def isNonemptyF : LSet.Formula (Fin 1) :=
  ∃' mem (bv 0) (fv 0)

def isNonempty {α : Type*} {n : ℕ} (a : α ⊕ Fin n) : LSet.BoundedFormula α n :=
  BoundedFormula.relabel ![a] isNonemptyF

/-- `p = {x, y}`: `∀ z, z ∈ p ↔ z = x ∨ z = y`. -/
def unorderedPairF : LSet.Formula (Fin 3) :=
  ∀' (mem (bv 0) (fv 0) ⇔ (equal (bv 0) (fv 1) ⊔ equal (bv 0) (fv 2)))

def unorderedPair {α : Type*} {n : ℕ} (p x y : α ⊕ Fin n) : LSet.BoundedFormula α n :=
  BoundedFormula.relabel ![p, x, y] unorderedPairF

/-- `s = a ∪ {a}`: `∀ z, z ∈ s ↔ z ∈ a ∨ z = a`. -/
def successorF : LSet.Formula (Fin 2) :=
  ∀' (mem (bv 0) (fv 0) ⇔ (mem (bv 0) (fv 1) ⊔ equal (bv 0) (fv 1)))

def successor {α : Type*} {n : ℕ} (s a : α ⊕ Fin n) : LSet.BoundedFormula α n :=
  BoundedFormula.relabel ![s, a] successorF

/-- Kuratowski ordered pair `p = ⟨x, y⟩ = {{x}, {x, y}}`. -/
def orderedPairF : LSet.Formula (Fin 3) :=
  ∃' ∃' ((unorderedPair (bv 0) (fv 1) (fv 1) ⊓
    unorderedPair (bv 1) (fv 1) (fv 2)) ⊓
    unorderedPair (fv 0) (bv 0) (bv 1))

def orderedPair {α : Type*} {n : ℕ} (p x y : α ⊕ Fin n) : LSet.BoundedFormula α n :=
  BoundedFormula.relabel ![p, x, y] orderedPairF

/-- `⟨x, y⟩ ∈ f`: `∃ p, p ∈ f ∧ p = ⟨x, y⟩`. -/
def pairMemF : LSet.Formula (Fin 3) :=
  ∃' (mem (bv 0) (fv 0) ⊓ orderedPair (bv 0) (fv 1) (fv 2))

def pairMem {α : Type*} {n : ℕ} (f x y : α ⊕ Fin n) : LSet.BoundedFormula α n :=
  BoundedFormula.relabel ![f, x, y] pairMemF

/-- `f` is the graph of a function with domain `d`. -/
def functionOnF : LSet.Formula (Fin 2) :=
  (∀' (mem (bv 0) (fv 0) ⟹
    ∃' ∃' (mem (bv 1) (fv 1) ⊓ orderedPair (bv 0) (bv 1) (bv 2)))) ⊓
  (∀' (mem (bv 0) (fv 1) ⟹
    ∃' (pairMem (fv 0) (bv 0) (bv 1) ⊓
      ∀' (pairMem (fv 0) (bv 0) (bv 2) ⟹ equal (bv 2) (bv 1)))))

def functionOn {α : Type*} {n : ℕ} (f d : α ⊕ Fin n) : LSet.BoundedFormula α n :=
  BoundedFormula.relabel ![f, d] functionOnF

/-- `f` is a function from `d` into `r`. -/
def mapsToF : LSet.Formula (Fin 3) :=
  functionOn (fv 0) (fv 1) ⊓
  ∀' ∀' ((mem (bv 0) (fv 1) ⊓ pairMem (fv 0) (bv 0) (bv 1)) ⟹ mem (bv 1) (fv 2))

def mapsTo {α : Type*} {n : ℕ} (f d r : α ⊕ Fin n) : LSet.BoundedFormula α n :=
  BoundedFormula.relabel ![f, d, r] mapsToF

/-- `f` is an injective function from `d` into `r`. -/
def injectionF : LSet.Formula (Fin 3) :=
  mapsTo (fv 0) (fv 1) (fv 2) ⊓
  ∀' ∀' ∀' ((((mem (bv 0) (fv 1) ⊓ mem (bv 1) (fv 1)) ⊓
    pairMem (fv 0) (bv 0) (bv 2)) ⊓ pairMem (fv 0) (bv 1) (bv 2)) ⟹ equal (bv 0) (bv 1))

def injection {α : Type*} {n : ℕ} (f d r : α ⊕ Fin n) : LSet.BoundedFormula α n :=
  BoundedFormula.relabel ![f, d, r] injectionF

/-- `p = 𝒫(a)`: `∀ x, x ∈ p ↔ x ⊆ a`. -/
def isPowerSetF : LSet.Formula (Fin 2) :=
  ∀' (mem (bv 0) (fv 0) ⇔ subset (bv 0) (fv 1))

def isPowerSet {α : Type*} {n : ℕ} (p a : α ⊕ Fin n) : LSet.BoundedFormula α n :=
  BoundedFormula.relabel ![p, a] isPowerSetF

/-- `|a| < |b|`: there exists an injection `a ↪ b` and no injection `b ↪ a`. -/
def cardLtF : LSet.Formula (Fin 2) :=
  (∃' injection (bv 0) (fv 0) (fv 1)) ⊓ ∼(∃' injection (bv 0) (fv 1) (fv 0))

def cardLt {α : Type*} {n : ℕ} (a b : α ⊕ Fin n) : LSet.BoundedFormula α n :=
  BoundedFormula.relabel ![a, b] cardLtF

/-- `c` is a choice function on `A`. -/
def choiceOnF : LSet.Formula (Fin 2) :=
  functionOn (fv 0) (fv 1) ⊓
  ∀' (mem (bv 0) (fv 1) ⟹ ∃' (pairMem (fv 0) (bv 0) (bv 1) ⊓ mem (bv 1) (bv 0)))

def choiceOn {α : Type*} {n : ℕ} (c A : α ⊕ Fin n) : LSet.BoundedFormula α n :=
  BoundedFormula.relabel ![c, A] choiceOnF

/-- The statement `2^m < 2^n → m < n` for all cardinals `m, n`, expressed via power sets. -/
def expStrictMono : LSet.Sentence :=
  ∀' ∀' ∀' ∀'
    (((isPowerSet (bv 2) (bv 0) ⊓ isPowerSet (bv 3) (bv 1)) ⊓ cardLt (bv 2) (bv 3)) ⟹
      cardLt (bv 0) (bv 1))

/-- The Axiom of Choice: every set of nonempty sets admits a choice function. -/
def AC : LSet.Sentence :=
  ∀' ((∀' (mem (bv 1) (bv 0) ⟹ isNonempty (bv 1))) ⟹ ∃' choiceOn (bv 1) (bv 0))

/-- Axiom of Extensionality. -/
def extensionality : LSet.Sentence :=
  ∀' ∀' ((∀' (mem (bv 2) (bv 0) ⇔ mem (bv 2) (bv 1))) ⟹ equal (bv 0) (bv 1))

/-- Axiom of Empty Set. -/
def emptySet : LSet.Sentence :=
  ∃' isEmpty (bv 0)

/-- Axiom of Pairing. -/
def pairing : LSet.Sentence :=
  ∀' ∀' ∃' unorderedPair (bv 2) (bv 0) (bv 1)

/-- Axiom of Union. -/
def union : LSet.Sentence :=
  ∀' ∃' ∀' (mem (bv 2) (bv 1) ⇔ ∃' (mem (bv 3) (bv 0) ⊓ mem (bv 2) (bv 3)))

/-- Axiom of Power Set. -/
def powerSet : LSet.Sentence :=
  ∀' ∃' isPowerSet (bv 1) (bv 0)

/-- Axiom of Infinity. -/
def infinity : LSet.Sentence :=
  ∃' ((∃' (mem (bv 1) (bv 0) ⊓ isEmpty (bv 1))) ⊓
    (∀' (mem (bv 1) (bv 0) ⟹ ∃' (mem (bv 2) (bv 0) ⊓ successor (bv 2) (bv 1)))))

/-- Axiom of Foundation (Regularity). -/
def foundation : LSet.Sentence :=
  ∀' (isNonempty (bv 0) ⟹
    ∃' (mem (bv 1) (bv 0) ⊓ ∀' (mem (bv 2) (bv 1) ⟹ ∼(mem (bv 2) (bv 0)))))

/-- Instantiate a binary relation formula `φ(p₀, ..., pₙ₋₁, x, y)` in a context with `n + k`
bound variables where the first `n` bound variables are the parameters `p₀, ..., pₙ₋₁`. -/
def appRel (k : ℕ) {n : ℕ} (φ : LSet.Formula (Fin (n + 2))) (x y : Fin (n + k)) :
    LSet.BoundedFormula Empty (n + k) :=
  let g : Fin (n + 2) → Empty ⊕ Fin (n + k) :=
    Fin.lastCases (bv y) (Fin.lastCases (bv x) (fun i => bv (Fin.castAdd k i)))
  BoundedFormula.relabel g φ

/-- Axiom schema of Separation for an arbitrary formula `φ(p₀, ..., pₙ₋₁, x)`. -/
def separation {n : ℕ} (φ : LSet.Formula (Fin (n + 1))) : LSet.Sentence :=
  let a : Fin (n + 3) := (Fin.last n).castSucc.castSucc
  let b : Fin (n + 3) := (Fin.last (n + 1)).castSucc
  let x : Fin (n + 3) := Fin.last (n + 2)
  let g : Fin (n + 1) → Empty ⊕ Fin (n + 3) :=
    Fin.lastCases (bv x) (fun i => bv (Fin.castAdd 3 i))
  (∀' ∃' ∀' (mem (bv x) (bv b) ⇔ (mem (bv x) (bv a) ⊓ BoundedFormula.relabel g φ))).alls

/-- Axiom schema of Replacement for an arbitrary formula `φ(p₀, ..., pₙ₋₁, x, y)`. -/
def replacement {n : ℕ} (φ : LSet.Formula (Fin (n + 2))) : LSet.Sentence :=
  let a₁ : Fin (n + 4) := (Fin.last n).castSucc.castSucc.castSucc
  let x₁ : Fin (n + 4) := (Fin.last (n + 1)).castSucc.castSucc
  let y₁ : Fin (n + 4) := (Fin.last (n + 2)).castSucc
  let y₂ : Fin (n + 4) := Fin.last (n + 3)
  let functional : LSet.BoundedFormula Empty (n + 1) :=
    ∀' ∀' ∀' (((mem (bv x₁) (bv a₁) ⊓ appRel 4 φ x₁ y₁) ⊓ appRel 4 φ x₁ y₂) ⟹
      equal (bv y₁) (bv y₂))
  let b : Fin (n + 3) := (Fin.last (n + 1)).castSucc
  let y : Fin (n + 3) := Fin.last (n + 2)
  let a₂ : Fin (n + 4) := (Fin.last n).castSucc.castSucc.castSucc
  let y' : Fin (n + 4) := (Fin.last (n + 2)).castSucc
  let x' : Fin (n + 4) := Fin.last (n + 3)
  let image : LSet.BoundedFormula Empty (n + 1) :=
    ∃' ∀' (mem (bv y) (bv b) ⇔ ∃' (mem (bv x') (bv a₂) ⊓ appRel 4 φ x' y'))
  (∀' (functional ⟹ image)).alls

/-- The axioms and schema instances of pure first-order ZF (without Choice). -/
inductive IsZFAxiom : LSet.Sentence → Prop where
  | extensionality : IsZFAxiom extensionality
  | emptySet : IsZFAxiom emptySet
  | pairing : IsZFAxiom pairing
  | union : IsZFAxiom union
  | powerSet : IsZFAxiom powerSet
  | infinity : IsZFAxiom infinity
  | foundation : IsZFAxiom foundation
  | separation {n : ℕ} (φ : LSet.Formula (Fin (n + 1))) : IsZFAxiom (separation φ)
  | replacement {n : ℕ} (φ : LSet.Formula (Fin (n + 2))) : IsZFAxiom (replacement φ)

/-- Pure first-order Zermelo–Fraenkel set theory without the Axiom of Choice. -/
def ZF : LSet.Theory := {φ | IsZFAxiom φ}

theorem main : ZF ⊨ᵇ (expStrictMono ⇔ AC) := by
  sorry

end OMA.S_mo_401912
