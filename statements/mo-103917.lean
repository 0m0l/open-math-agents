import Mathlib

/-!
# set existence question

Source: https://mathoverflow.net/questions/103917
Credit: @<your GitHub handle>

The source question: let σ_1(x), σ_2(x), ... be a computable enumeration of the formulas of
the language of set theory with one free variable, and let S_i be the set of reals r such
that σ_i(r). Do the axioms of set theory guarantee that the set
{⟨1, S_1⟩, ⟨2, S_2⟩, ...} exists?

How this file reads the question (standard choices, explained here for the reviewer):

* Set theory means ZFC. We write it out semantically. A model is a type `M` with a binary
  relation `E` that interprets membership. The separation and replacement schemes range over
  every formula of the object language `SetFormula`, with arbitrary parameters.
* To say the axioms guarantee the set means: in every model of ZFC there is an element `f`
  that is that set of pairs. The scheme defining the set cannot be one sentence, so we use
  this semantic reading.
* Indices: the standard natural number `i` is read inside `M` as the von Neumann numeral
  `i` (see `IsNumeral`). The formula is σ itself, and its index is the computable,
  injective Gödel number `SetFormula.code σ`. Any two computable enumerations differ by a
  computable reindexing, which `M` can define. So the choice of enumeration does not change
  whether the set exists.
* Reals: we follow the usual set-theory convention that reals are subsets of ω. ZFC
  defines a bijection between these and any standard construction of ℝ, so the question
  has the same answer.
* `M` may have nonstandard natural numbers, and it cannot tell standard indices apart from
  them. So we require: every element of `f` is a Kuratowski pair ⟨n, y⟩ with n ∈ ω. For each
  standard index i, the only pair in `f` with first coordinate i is ⟨i, S_i⟩.
* The statement claims the expected answer, which is No. If ZFC has a model, then ZFC does
  not guarantee this set: some model of ZFC lacks it. This is where the undefinability of
  truth gets in the way. Proving the negation of the conclusion would mean the answer is Yes.
-/

namespace OMA.S_mo_103917

/-- First-order formulas of the language of set theory, with de Bruijn variable indices.
Membership and equality are atomic. Falsum, implication and the universal quantifier are
the primitive connectives. -/
inductive SetFormula : Type
  | mem : ℕ → ℕ → SetFormula
  | eq : ℕ → ℕ → SetFormula
  | falsum : SetFormula
  | imp : SetFormula → SetFormula → SetFormula
  | all : SetFormula → SetFormula

/-- Put `x` at the front of a variable assignment. -/
def scons {M : Type*} (x : M) (v : ℕ → M) : ℕ → M
  | 0 => x
  | n + 1 => v n

/-- Truth of a formula in the structure `(M, E)` under the assignment `v`. -/
def SetFormula.Realize {M : Type*} (E : M → M → Prop) : SetFormula → (ℕ → M) → Prop
  | .mem i j, v => E (v i) (v j)
  | .eq i j, v => v i = v j
  | .falsum, _ => False
  | .imp φ ψ, v => SetFormula.Realize E φ v → SetFormula.Realize E ψ v
  | .all φ, v => ∀ x : M, SetFormula.Realize E φ (scons x v)

/-- Every free variable of the formula has index less than `k`. -/
def SetFormula.FreeVarsLt : SetFormula → ℕ → Prop
  | .mem i j, k => i < k ∧ j < k
  | .eq i j, k => i < k ∧ j < k
  | .falsum, _ => True
  | .imp φ ψ, k => SetFormula.FreeVarsLt φ k ∧ SetFormula.FreeVarsLt ψ k
  | .all φ, k => SetFormula.FreeVarsLt φ (k + 1)

/-- A computable, injective Gödel numbering of formulas. -/
def SetFormula.code : SetFormula → ℕ
  | .mem i j => 5 * Nat.pair i j
  | .eq i j => 5 * Nat.pair i j + 1
  | .falsum => 2
  | .imp φ ψ => 5 * Nat.pair (SetFormula.code φ) (SetFormula.code ψ) + 3
  | .all φ => 5 * SetFormula.code φ + 4

/-! ## The axioms of ZFC, stated semantically for a structure `(M, E)` -/

/-- `w` is inductive: it contains the empty set and is closed under successor. -/
def IsInductive {M : Type*} (E : M → M → Prop) (w : M) : Prop :=
  (∃ e, (∀ z, ¬ E z e) ∧ E e w) ∧
    ∀ x, E x w → ∃ s, (∀ z, E z s ↔ (E z x ∨ z = x)) ∧ E s w

def AxExtensionality {M : Type*} (E : M → M → Prop) : Prop :=
  ∀ a b : M, (∀ z, E z a ↔ E z b) → a = b

def AxFoundation {M : Type*} (E : M → M → Prop) : Prop :=
  ∀ a : M, (∃ x, E x a) → ∃ x, E x a ∧ ∀ z, E z x → ¬ E z a

def AxPairing {M : Type*} (E : M → M → Prop) : Prop :=
  ∀ a b : M, ∃ c, E a c ∧ E b c

def AxUnion {M : Type*} (E : M → M → Prop) : Prop :=
  ∀ a : M, ∃ u, ∀ x y, E y x → E x a → E y u

def AxPower {M : Type*} (E : M → M → Prop) : Prop :=
  ∀ a : M, ∃ p, ∀ x, (∀ z, E z x → E z a) → E x p

def AxInfinity {M : Type*} (E : M → M → Prop) : Prop :=
  ∃ w : M, IsInductive E w

/-- The separation scheme, with parameters `v`. -/
def AxSeparation {M : Type*} (E : M → M → Prop) : Prop :=
  ∀ (φ : SetFormula) (v : ℕ → M) (a : M),
    ∃ b, ∀ x, E x b ↔ (E x a ∧ SetFormula.Realize E φ (scons x v))

/-- The replacement scheme, with parameters `v`. -/
def AxReplacement {M : Type*} (E : M → M → Prop) : Prop :=
  ∀ (φ : SetFormula) (v : ℕ → M) (a : M),
    (∀ x, E x a → ∃! y, SetFormula.Realize E φ (scons y (scons x v))) →
      ∃ b, ∀ x, E x a → ∃ y, E y b ∧ SetFormula.Realize E φ (scons y (scons x v))

/-- The axiom of choice: every set of nonempty, pairwise disjoint sets has a choice set. -/
def AxChoice {M : Type*} (E : M → M → Prop) : Prop :=
  ∀ a : M, (∀ x, E x a → ∃ z, E z x) →
    (∀ x x', E x a → E x' a → x ≠ x' → ∀ z, E z x → ¬ E z x') →
      ∃ c, ∀ x, E x a → ∃! z, E z x ∧ E z c

/-- `(M, E)` is a model of ZFC. -/
def IsZFCModel {M : Type*} (E : M → M → Prop) : Prop :=
  AxExtensionality E ∧ AxFoundation E ∧ AxPairing E ∧ AxUnion E ∧ AxPower E ∧
    AxInfinity E ∧ AxSeparation E ∧ AxReplacement E ∧ AxChoice E

/-! ## Notions inside a model -/

/-- `w` is ω, the least inductive set. -/
def IsOmega {M : Type*} (E : M → M → Prop) (w : M) : Prop :=
  IsInductive E w ∧ ∀ w', IsInductive E w' → ∀ x, E x w → E x w'

/-- `x` is the von Neumann numeral for the standard natural number `n`. -/
def IsNumeral {M : Type*} (E : M → M → Prop) : ℕ → M → Prop
  | 0, x => ∀ z, ¬ E z x
  | n + 1, x => ∃ y, IsNumeral E n y ∧ ∀ z, E z x ↔ (E z y ∨ z = y)

/-- `r` is a real, meaning a subset of ω. -/
def IsReal {M : Type*} (E : M → M → Prop) (r : M) : Prop :=
  ∃ w, IsOmega E w ∧ ∀ z, E z r → E z w

/-- `z` is the unordered pair {a, b}. -/
def IsUPair {M : Type*} (E : M → M → Prop) (a b z : M) : Prop :=
  ∀ u, E u z ↔ (u = a ∨ u = b)

/-- `p` is the Kuratowski ordered pair ⟨a, b⟩ = {{a}, {a, b}}. -/
def IsKPair {M : Type*} (E : M → M → Prop) (a b p : M) : Prop :=
  ∀ z, E z p ↔ (IsUPair E a a z ∨ IsUPair E a b z)

/-- `s` is the set of reals `r` such that `σ(r)`. -/
def IsRealSetOf {M : Type*} (E : M → M → Prop) (σ : SetFormula) (s : M) : Prop :=
  ∀ r, E r s ↔ (IsReal E r ∧ SetFormula.Realize E σ (fun _ => r))

/-- The model contains the set {⟨i, S_i⟩}. It is a set `f` of ordered pairs whose first
coordinates are natural numbers (elements of ω). For each formula σ with at most one free
variable, with standard index `i = code σ`, the only pair in `f` with first coordinate `i`
is ⟨i, S_σ⟩. -/
def HasPairSet {M : Type*} (E : M → M → Prop) : Prop :=
  ∃ f : M,
    (∀ p, E p f → ∃ w n y, IsOmega E w ∧ E n w ∧ IsKPair E n y p) ∧
    ∀ σ : SetFormula, σ.FreeVarsLt 1 → ∀ n : M, IsNumeral E σ.code n →
      ∀ y : M, (∃ p, E p f ∧ IsKPair E n y p) ↔ IsRealSetOf E σ y

/-- The expected answer is No. If ZFC has a model, then the ZFC axioms do not guarantee that
the set {⟨i, S_i⟩} exists: some model of ZFC lacks it. -/
theorem main :
    (∃ (M : Type) (E : M → M → Prop), IsZFCModel E) →
      ¬ ∀ (M : Type) (E : M → M → Prop), IsZFCModel E → HasPairSet E := by
  sorry

end OMA.S_mo_103917