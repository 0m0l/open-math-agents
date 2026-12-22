import Mathlib

/-!
# The free complete lattice on three generators, beyond ZF

Source: https://mathoverflow.net/questions/405269

MathOverflow 405269 asks whether the existence of a free complete lattice on three generators
is consistent with either of `NFU` (Jensen's New Foundations with Urelements) or `GPK_∞^+`
(Olivier Esser's positive set theory with generalized positive comprehension, closure, and
infinity). As clarified in the question's edit, a free complete lattice on three generators
means a complete lattice `L` with distinguished elements `a, b, c ∈ L` such that for every
complete lattice `M` and every `x, y, z ∈ M`, there is a unique complete lattice homomorphism
`L → M` sending `a ↦ x`, `b ↦ y`, `c ↦ z`.

Formalization notes:
* We formalize first-order formulas `SetFormula n` in the language `{=, ∈}` with `n` free
  variables and standard Tarskian semantics `SetFormula.Realize`.
* `IsNFUModel M mem` formalizes Jensen's `NFU`: weak extensionality (two nonempty objects with
  the same elements are equal) and stratified comprehension for all stratified formulas.
* `IsGPKInftyPlusModel M mem` formalizes Esser's `GPK_∞^+`: extensionality, comprehension for
  all generalized positive formulas (built from `⊥`, `⊤`, `=`, `∈` using `∧`, `∨`, `∃`, `∀`,
  and bounded universal quantification `∀ x ∈ y`), the closure axiom for all first-order
  formulas, and infinity (the closure of the finite von Neumann ordinals is not a member of
  itself).
* `HasFreeCompleteLattice3 M mem` formalizes the internal existence of a free complete lattice
  on three generators using Kuratowski ordered pairs.
* `theorem main` asserts that no model of `NFU` and no model of `GPK_∞^+` contains a free
  complete lattice on three generators (resolving MO 405269 negatively for both theories).
-/

namespace OMA.S_mo_405269

universe u

/-- First-order formulas in the language of set theory `{=, ∈}` with `n` free variables
(de Bruijn indexed by `Fin n`). -/
inductive SetFormula : ℕ → Type where
  | eq {n : ℕ} : Fin n → Fin n → SetFormula n
  | mem {n : ℕ} : Fin n → Fin n → SetFormula n
  | bot {n : ℕ} : SetFormula n
  | top {n : ℕ} : SetFormula n
  | and {n : ℕ} : SetFormula n → SetFormula n → SetFormula n
  | or {n : ℕ} : SetFormula n → SetFormula n → SetFormula n
  | imp {n : ℕ} : SetFormula n → SetFormula n → SetFormula n
  | all {n : ℕ} : SetFormula (n + 1) → SetFormula n
  | ex {n : ℕ} : SetFormula (n + 1) → SetFormula n

/-- Standard Tarskian satisfaction of a `SetFormula n` in a structure `(M, mem)`. -/
def SetFormula.Realize {M : Type u} (mem : M → M → Prop) :
    {n : ℕ} → SetFormula n → (Fin n → M) → Prop
  | _, .eq i j, ρ => ρ i = ρ j
  | _, .mem i j, ρ => mem (ρ i) (ρ j)
  | _, .bot, _ => False
  | _, .top, _ => True
  | _, .and φ ψ, ρ => φ.Realize mem ρ ∧ ψ.Realize mem ρ
  | _, .or φ ψ, ρ => φ.Realize mem ρ ∨ ψ.Realize mem ρ
  | _, .imp φ ψ, ρ => φ.Realize mem ρ → ψ.Realize mem ρ
  | _, .all φ, ρ => ∀ x : M, φ.Realize mem (Fin.cons x ρ)
  | _, .ex φ, ρ => ∃ x : M, φ.Realize mem (Fin.cons x ρ)

/-- A stratification `τ : Fin n → ℤ` of a formula `φ : SetFormula n`: equal variables receive
equal types, and in `x ∈ y` the type of `y` is one greater than the type of `x`. -/
def SetFormula.HasStratification : {n : ℕ} → SetFormula n → (Fin n → ℤ) → Prop
  | _, .eq i j, τ => τ i = τ j
  | _, .mem i j, τ => τ i + 1 = τ j
  | _, .bot, _ => True
  | _, .top, _ => True
  | _, .and φ ψ, τ => φ.HasStratification τ ∧ ψ.HasStratification τ
  | _, .or φ ψ, τ => φ.HasStratification τ ∧ ψ.HasStratification τ
  | _, .imp φ ψ, τ => φ.HasStratification τ ∧ ψ.HasStratification τ
  | _, .all φ, τ => ∃ t : ℤ, φ.HasStratification (Fin.cons t τ)
  | _, .ex φ, τ => ∃ t : ℤ, φ.HasStratification (Fin.cons t τ)

/-- A formula is stratified if it admits some stratification. -/
def SetFormula.IsStratified {n : ℕ} (φ : SetFormula n) : Prop :=
  ∃ τ : Fin n → ℤ, φ.HasStratification τ

/-- Generalized positive formulas (GPF) in the sense of Esser: built from `⊥`, `⊤`, `=`, `∈`
by `∧`, `∨`, `∃`, `∀`, and bounded universal quantification `∀ x (x ∈ y → φ)`. -/
inductive SetFormula.IsGPF : {n : ℕ} → SetFormula n → Prop where
  | eq {n : ℕ} (i j : Fin n) : SetFormula.IsGPF (.eq i j)
  | mem {n : ℕ} (i j : Fin n) : SetFormula.IsGPF (.mem i j)
  | bot {n : ℕ} : SetFormula.IsGPF (.bot (n := n))
  | top {n : ℕ} : SetFormula.IsGPF (.top (n := n))
  | and {n : ℕ} {φ ψ : SetFormula n} :
      SetFormula.IsGPF φ → SetFormula.IsGPF ψ → SetFormula.IsGPF (.and φ ψ)
  | or {n : ℕ} {φ ψ : SetFormula n} :
      SetFormula.IsGPF φ → SetFormula.IsGPF ψ → SetFormula.IsGPF (.or φ ψ)
  | ex {n : ℕ} {φ : SetFormula (n + 1)} :
      SetFormula.IsGPF φ → SetFormula.IsGPF (.ex φ)
  | all {n : ℕ} {φ : SetFormula (n + 1)} :
      SetFormula.IsGPF φ → SetFormula.IsGPF (.all φ)
  | ball {n : ℕ} (j : Fin n) {φ : SetFormula (n + 1)} :
      SetFormula.IsGPF φ → SetFormula.IsGPF (.all (.imp (.mem 0 j.succ) φ))

/-- `(M, mem)` is a model of Jensen's `NFU` (weak extensionality and stratified comprehension). -/
def IsNFUModel (M : Type u) (mem : M → M → Prop) : Prop :=
  (∀ x y : M, (∃ z : M, mem z x) → (∀ z : M, mem z x ↔ mem z y) → x = y) ∧
  (∀ {n : ℕ} (φ : SetFormula (n + 1)), φ.IsStratified →
    ∀ p : Fin n → M, ∃ s : M, ∀ x : M, mem x s ↔ φ.Realize mem (Fin.cons x p))

/-- `e` is an empty object in `(M, mem)`. -/
def IsEmptyObj {M : Type u} (mem : M → M → Prop) (e : M) : Prop :=
  ∀ z : M, ¬ mem z e

/-- `sy` is the von Neumann successor `y ∪ {y}` in `(M, mem)`. -/
def IsVNSuc {M : Type u} (mem : M → M → Prop) (y sy : M) : Prop :=
  ∀ z : M, mem z sy ↔ mem z y ∨ z = y

/-- `I` is an inductive set in `(M, mem)`. -/
def IsInductive {M : Type u} (mem : M → M → Prop) (I : M) : Prop :=
  (∃ e : M, IsEmptyObj mem e ∧ mem e I) ∧
  (∀ y : M, mem y I → ∀ sy : M, IsVNSuc mem y sy → mem sy I)

/-- `x` is a finite von Neumann ordinal in `(M, mem)` (belongs to every inductive set). -/
def IsFiniteOrdinal {M : Type u} (mem : M → M → Prop) (x : M) : Prop :=
  ∀ I : M, IsInductive mem I → mem x I

/-- `(M, mem)` is a model of Esser's `GPK_∞^+`: extensionality, generalized positive
comprehension, the closure axiom for arbitrary first-order formulas, and infinity (the closure
of the finite von Neumann ordinals is not an element of itself). -/
def IsGPKInftyPlusModel (M : Type u) (mem : M → M → Prop) : Prop :=
  (∀ x y : M, (∀ z : M, mem z x ↔ mem z y) → x = y) ∧
  (∀ {n : ℕ} (φ : SetFormula (n + 1)), φ.IsGPF →
    ∀ p : Fin n → M, ∃ s : M, ∀ x : M, mem x s ↔ φ.Realize mem (Fin.cons x p)) ∧
  (∀ {n : ℕ} (φ : SetFormula (n + 1)) (p : Fin n → M),
    ∃ c : M, ∀ x : M, mem x c ↔
      ∀ y : M, (∀ z : M, φ.Realize mem (Fin.cons z p) → mem z y) → mem x y) ∧
  (∃ ω : M,
    (∀ x : M, mem x ω ↔ ∀ y : M, (∀ z : M, IsFiniteOrdinal mem z → mem z y) → mem x y) ∧
    ¬ mem ω ω)

/-- `p` is the Kuratowski ordered pair `(x, y) = {{x}, {x, y}}` in `(M, mem)`. -/
def IsPair {M : Type u} (mem : M → M → Prop) (x y p : M) : Prop :=
  ∃ s t : M,
    (∀ z : M, mem z s ↔ z = x) ∧
    (∀ z : M, mem z t ↔ z = x ∨ z = y) ∧
    (∀ z : M, mem z p ↔ z = s ∨ z = t)

/-- `S` is a subset of `L` in `(M, mem)`. -/
def IsSubset {M : Type u} (mem : M → M → Prop) (S L : M) : Prop :=
  ∀ x : M, mem x S → mem x L

/-- The binary relation `R` relates `x` to `y` via Kuratowski pairs. -/
def RelHolds {M : Type u} (mem : M → M → Prop) (R x y : M) : Prop :=
  ∃ p : M, IsPair mem x y p ∧ mem p R

/-- `(L, R)` is an internal partial order in `(M, mem)`. -/
def IsPartialOrder {M : Type u} (mem : M → M → Prop) (L R : M) : Prop :=
  (∀ p : M, mem p R → ∃ x y : M, mem x L ∧ mem y L ∧ IsPair mem x y p) ∧
  (∀ x : M, mem x L → RelHolds mem R x x) ∧
  (∀ x y : M, mem x L → mem y L → RelHolds mem R x y → RelHolds mem R y x → x = y) ∧
  (∀ x y z : M, mem x L → mem y L → mem z L →
    RelHolds mem R x y → RelHolds mem R y z → RelHolds mem R x z)

/-- `u` is the least upper bound of `S` in `(L, R)`. -/
def IsLub {M : Type u} (mem : M → M → Prop) (L R S u : M) : Prop :=
  mem u L ∧
  (∀ x : M, mem x S → RelHolds mem R x u) ∧
  (∀ v : M, mem v L → (∀ x : M, mem x S → RelHolds mem R x v) → RelHolds mem R u v)

/-- `u` is the greatest lower bound of `S` in `(L, R)`. -/
def IsGlb {M : Type u} (mem : M → M → Prop) (L R S u : M) : Prop :=
  mem u L ∧
  (∀ x : M, mem x S → RelHolds mem R u x) ∧
  (∀ v : M, mem v L → (∀ x : M, mem x S → RelHolds mem R v x) → RelHolds mem R v u)

/-- `(L, R)` is an internal complete lattice in `(M, mem)`. -/
def IsCompleteLattice {M : Type u} (mem : M → M → Prop) (L R : M) : Prop :=
  IsPartialOrder mem L R ∧
  (∀ S : M, IsSubset mem S L → ∃ u : M, IsLub mem L R S u) ∧
  (∀ S : M, IsSubset mem S L → ∃ u : M, IsGlb mem L R S u)

/-- `F` is an internal function from `A` to `B` (as a set of Kuratowski pairs). -/
def IsFunction {M : Type u} (mem : M → M → Prop) (A B F : M) : Prop :=
  (∀ p : M, mem p F → ∃ x y : M, mem x A ∧ mem y B ∧ IsPair mem x y p) ∧
  (∀ x : M, mem x A → ∃! y : M, mem y B ∧ RelHolds mem F x y)

/-- `F` is an internal complete lattice homomorphism from `(L, R_L)` to `(K, R_K)`. -/
def IsCompleteLatticeHom {M : Type u} (mem : M → M → Prop) (L R_L K R_K F : M) : Prop :=
  IsFunction mem L K F ∧
  (∀ S u : M, IsSubset mem S L → IsLub mem L R_L S u →
    ∀ fu : M, RelHolds mem F u fu →
      (∀ x : M, mem x S → ∀ fx : M, RelHolds mem F x fx → RelHolds mem R_K fx fu) ∧
      (∀ v : M, mem v K →
        (∀ x : M, mem x S → ∀ fx : M, RelHolds mem F x fx → RelHolds mem R_K fx v) →
        RelHolds mem R_K fu v)) ∧
  (∀ S u : M, IsSubset mem S L → IsGlb mem L R_L S u →
    ∀ fu : M, RelHolds mem F u fu →
      (∀ x : M, mem x S → ∀ fx : M, RelHolds mem F x fx → RelHolds mem R_K fu fx) ∧
      (∀ v : M, mem v K →
        (∀ x : M, mem x S → ∀ fx : M, RelHolds mem F x fx → RelHolds mem R_K v fx) →
        RelHolds mem R_K v fu))

/-- `(M, mem)` contains a free complete lattice on three generators. -/
def HasFreeCompleteLattice3 (M : Type u) (mem : M → M → Prop) : Prop :=
  ∃ L R_L a b c : M,
    IsCompleteLattice mem L R_L ∧
    mem a L ∧ mem b L ∧ mem c L ∧
    ∀ K R_K x y z : M,
      IsCompleteLattice mem K R_K →
      mem x K → mem y K → mem z K →
      ∃! F : M,
        IsCompleteLatticeHom mem L R_L K R_K F ∧
        RelHolds mem F a x ∧ RelHolds mem F b y ∧ RelHolds mem F c z

/-- Neither `NFU` nor `GPK_∞^+` admits a model containing a free complete lattice on three
generators. -/
theorem main :
    (∀ (M : Type u) (mem : M → M → Prop),
      IsNFUModel M mem → ¬ HasFreeCompleteLattice3 M mem) ∧
    (∀ (M : Type u) (mem : M → M → Prop),
      IsGPKInftyPlusModel M mem → ¬ HasFreeCompleteLattice3 M mem) := by
  sorry

end OMA.S_mo_405269
