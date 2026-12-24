import Mathlib.Data.Set.Countable
import Mathlib.SetTheory.ZFC.Basic

universe u

/-!
# Adjoining the intersection-pair class to a model of ZF + j + α by forcing

Source: https://mathoverflow.net/questions/430262

Let `M` be a countable transitive model of first-order `ZF` equipped with an ordinal `α ∈ M` and an
external bijection `j : V_{α+1}^M → V_α^M` (excluded from the separation and replacement schemata)
such that for every `S ∈ V_{α+2}^M` both the image `j[S]` and the preimage `j⁻¹[S]` belong to `M`.

The question asks whether set forcing over such a countable transitive model `M` can produce, for
some ordinal `α`, a generic extension `M[G]` modeling `ZF + j + α` in which the class
`{{j(a), j(b)} | a, b ∈ V_{α+1} ∧ a ∩ b ≠ ∅}` is a set.
-/

namespace OMA.S_mo_430262

/-- First-order formulas in the language `{∈}` of set theory with `n` free variables,
excluding the external bijection `j`. -/
inductive SetFormula : ℕ → Type
  | mem {n : ℕ} : Fin n → Fin n → SetFormula n
  | eq {n : ℕ} : Fin n → Fin n → SetFormula n
  | falsum {n : ℕ} : SetFormula n
  | imp {n : ℕ} : SetFormula n → SetFormula n → SetFormula n
  | all {n : ℕ} : SetFormula (n + 1) → SetFormula n

/-- Relativized first-order satisfaction of an `{∈}`-formula in a set-theoretic domain `M`. -/
def EvalFormula (M : Set ZFSet.{u}) :
    {n : ℕ} → SetFormula n → (Fin n → ZFSet.{u}) → Prop
  | _, .mem i k, env => env i ∈ env k
  | _, .eq i k, env => env i = env k
  | _, .falsum, _ => False
  | _, .imp φ ψ, env => EvalFormula M φ env → EvalFormula M ψ env
  | _, .all φ, env => ∀ x : ZFSet.{u}, x ∈ M → EvalFormula M φ (Fin.cons x env)

/-- Kuratowski ordered pair `{{a}, {a, b}}`. -/
def kpair (a b : ZFSet.{u}) : ZFSet.{u} := {{a}, {a, b}}

/-- Successor operation `x ∪ {x}`. -/
def ordSucc (x : ZFSet.{u}) : ZFSet.{u} := insert x x

/-- Relativized powerset `P^M(x) = {y ∈ M | y ⊆ x}` inside a transitive set `M`. -/
def relPow (M : Set ZFSet.{u}) (x : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun y => y ∈ M) x.powerset

/-- A set `x` is transitive if every element of an element of `x` lies in `x`. -/
def IsTransitiveElem (x : ZFSet.{u}) : Prop :=
  ∀ y : ZFSet.{u}, y ∈ x → ∀ z : ZFSet.{u}, z ∈ y → z ∈ x

/-- A von Neumann ordinal: a transitive set all of whose elements are transitive. -/
def IsOrdinal (α : ZFSet.{u}) : Prop :=
  IsTransitiveElem α ∧ ∀ β : ZFSet.{u}, β ∈ α → IsTransitiveElem β

/-- A limit ordinal: a nonempty ordinal closed under `ordSucc`. -/
def IsLimitOrdinal (γ : ZFSet.{u}) : Prop :=
  IsOrdinal γ ∧ γ ≠ ∅ ∧ ∀ δ : ZFSet.{u}, δ ∈ γ → ordSucc δ ∈ γ

/-- `M` is a transitive model of first-order `ZF` (extensionality and foundation hold automatically
by transitivity in `ZFSet`, and separation and replacement range strictly over `{∈}`-formulas with
parameters in `M`). -/
def IsZFModel (M : Set ZFSet.{u}) : Prop :=
  (∀ x ∈ M, ∀ y : ZFSet.{u}, y ∈ x → y ∈ M) ∧
  (∅ : ZFSet.{u}) ∈ M ∧
  (∀ a ∈ M, ∀ b ∈ M, ({a, b} : ZFSet.{u}) ∈ M) ∧
  (∀ x ∈ M, x.sUnion ∈ M) ∧
  (∃ w ∈ M, (∅ : ZFSet.{u}) ∈ w ∧ ∀ x : ZFSet.{u}, x ∈ w → ordSucc x ∈ w) ∧
  (∀ x ∈ M, relPow M x ∈ M) ∧
  (∀ (k : ℕ) (φ : SetFormula (k + 1)) (env : Fin k → ZFSet.{u}),
    (∀ i : Fin k, env i ∈ M) → ∀ a ∈ M,
      ZFSet.sep (fun z => EvalFormula M φ (Fin.cons z env)) a ∈ M) ∧
  (∀ (k : ℕ) (φ : SetFormula (k + 2)) (env : Fin k → ZFSet.{u}),
    (∀ i : Fin k, env i ∈ M) → ∀ a ∈ M,
      (∀ x : ZFSet.{u}, x ∈ a → ∀ y₁ ∈ M, ∀ y₂ ∈ M,
        EvalFormula M φ (Fin.cons x (Fin.cons y₁ env)) →
        EvalFormula M φ (Fin.cons x (Fin.cons y₂ env)) → y₁ = y₂) →
      ∃ b ∈ M, ∀ y : ZFSet.{u}, y ∈ b ↔
        y ∈ M ∧ ∃ x : ZFSet.{u}, x ∈ a ∧ EvalFormula M φ (Fin.cons x (Fin.cons y env)))

/-- Relativized cumulative hierarchy `(V_β^M)_{β ≤ α}` inside `M`. -/
def IsRelHierarchy (M : Set ZFSet.{u}) (α : ZFSet.{u}) (V : ZFSet.{u} → ZFSet.{u}) : Prop :=
  (∀ γ : ZFSet.{u}, γ ∈ ordSucc α → V γ ∈ M) ∧
  V ∅ = ∅ ∧
  (∀ δ : ZFSet.{u}, δ ∈ α → V (ordSucc δ) = relPow M (V δ)) ∧
  (∀ γ : ZFSet.{u}, γ ∈ ordSucc α → IsLimitOrdinal γ →
    ∀ z : ZFSet.{u}, z ∈ V γ ↔ ∃ δ : ZFSet.{u}, δ ∈ γ ∧ z ∈ V δ)

/-- `M` is a transitive model of `ZF + j + α`: a transitive `ZF`-model with an ordinal `α ∈ M` and
an external bijection `j : V_{α+1}^M → V_α^M` (not used in separation or replacement) such that
for every `S ∈ V_{α+2}^M` both `j[S]` and `j⁻¹[S]` are sets in `M`. -/
def IsZFjAlphaModel (M : Set ZFSet.{u}) (α : ZFSet.{u}) (j : ZFSet.{u} → ZFSet.{u}) : Prop :=
  IsZFModel M ∧ α ∈ M ∧ IsOrdinal α ∧
  ∃ V : ZFSet.{u} → ZFSet.{u},
    IsRelHierarchy M α V ∧
    Set.BijOn j {a : ZFSet.{u} | a ∈ relPow M (V α)} {x : ZFSet.{u} | x ∈ V α} ∧
    ∀ S : ZFSet.{u}, S ∈ relPow M (relPow M (V α)) →
      (∃ img ∈ M, ∀ z : ZFSet.{u}, z ∈ img ↔ ∃ a : ZFSet.{u}, a ∈ S ∧ j a = z) ∧
      (∃ pre ∈ M, ∀ a : ZFSet.{u}, a ∈ pre ↔ a ∈ relPow M (V α) ∧ j a ∈ S)

/-- A forcing poset `(P, le, one)` in `M`: a preorder `le` on `P` with top element `one ∈ P`. -/
def IsForcingPoset (M : Set ZFSet.{u}) (P le one : ZFSet.{u}) : Prop :=
  P ∈ M ∧ le ∈ M ∧ one ∈ P ∧
  (∀ p : ZFSet.{u}, p ∈ P → kpair p p ∈ le) ∧
  (∀ p q r : ZFSet.{u}, p ∈ P → q ∈ P → r ∈ P →
    kpair p q ∈ le → kpair q r ∈ le → kpair p r ∈ le) ∧
  (∀ p : ZFSet.{u}, p ∈ P → kpair p one ∈ le)

/-- A subset `D` of `P` is dense in `(P, le)` if every `p ∈ P` has an extension in `D`. -/
def IsDenseIn (P le D : ZFSet.{u}) : Prop :=
  D ⊆ P ∧ ∀ p : ZFSet.{u}, p ∈ P → ∃ q : ZFSet.{u}, q ∈ D ∧ kpair q p ∈ le

/-- An `M`-generic filter `G` on `(P, le)`: a filter on `P` meeting every dense `D ∈ M`. -/
def IsGenericFilter (M : Set ZFSet.{u}) (P le : ZFSet.{u}) (G : Set ZFSet.{u}) : Prop :=
  (∀ p : ZFSet.{u}, p ∈ G → p ∈ P) ∧
  G.Nonempty ∧
  (∀ p q : ZFSet.{u}, p ∈ G → q ∈ P → kpair p q ∈ le → q ∈ G) ∧
  (∀ p q : ZFSet.{u}, p ∈ G → q ∈ G →
    ∃ r : ZFSet.{u}, r ∈ G ∧ kpair r p ∈ le ∧ kpair r q ∈ le) ∧
  (∀ D : ZFSet.{u}, D ∈ M → IsDenseIn P le D → ∃ q : ZFSet.{u}, q ∈ G ∧ q ∈ D)

/-- Recursive predicate characterizing `P`-names. -/
def IsPName (P : ZFSet.{u}) : ZFSet.{u} → Prop :=
  WellFounded.fix ZFSet.mem_wf.transGen fun τ ih =>
    ∀ u : ZFSet.{u}, u ∈ τ →
      ∃ (σ p : ZFSet.{u}) (h : Relation.TransGen (· ∈ ·) σ τ),
        p ∈ P ∧ u = kpair σ p ∧ ih σ h

/-- Recursive evaluation relation `τ_G = x` for a `P`-name `τ` and filter `G`. -/
def IsNameVal (G : Set ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} → Prop :=
  WellFounded.fix ZFSet.mem_wf.transGen fun τ ih x =>
    ∀ y : ZFSet.{u}, y ∈ x ↔
      ∃ (σ p : ZFSet.{u}) (h : Relation.TransGen (· ∈ ·) σ τ),
        p ∈ G ∧ kpair σ p ∈ τ ∧ ih σ h y

/-- The generic forcing extension `M[G] = {τ_G | τ ∈ M is a P-name}`. -/
def forcingExt (M : Set ZFSet.{u}) (P : ZFSet.{u}) (G : Set ZFSet.{u}) : Set ZFSet.{u} :=
  {x : ZFSet.{u} | ∃ τ ∈ M, IsPName P τ ∧ IsNameVal G τ x}

/-- The class `{{j(a), j(b)} | a, b ∈ V_{α+1}^N ∧ a ∩ b ≠ ∅}` exists as a set in `N`. -/
def HasIntersectionPairSet (N : Set ZFSet.{u}) (α : ZFSet.{u})
    (j : ZFSet.{u} → ZFSet.{u}) : Prop :=
  ∃ V : ZFSet.{u} → ZFSet.{u},
    IsRelHierarchy N α V ∧
    ∃ E ∈ N, ∀ z : ZFSet.{u}, z ∈ E ↔
      ∃ a : ZFSet.{u}, a ∈ relPow N (V α) ∧
      ∃ b : ZFSet.{u}, b ∈ relPow N (V α) ∧
      (∃ w : ZFSet.{u}, w ∈ a ∧ w ∈ b) ∧
      z = ({j a, j b} : ZFSet.{u})

/-- Can set forcing over a countable transitive model `M` of `ZF + j + α` yield, for some ordinal
`α`, a generic extension `M[G]` modeling `ZF + j + α` in which the class
`{{j(a), j(b)} | a, b ∈ V_{α+1} ∧ a ∩ b ≠ ∅}` is a set? -/
theorem main :
    ∃ (M : Set ZFSet.{u}) (α : ZFSet.{u}) (j : ZFSet.{u} → ZFSet.{u})
      (P le one : ZFSet.{u}) (G : Set ZFSet.{u}) (j' : ZFSet.{u} → ZFSet.{u}),
      M.Countable ∧
      IsZFjAlphaModel M α j ∧
      IsForcingPoset M P le one ∧
      IsGenericFilter M P le G ∧
      IsZFjAlphaModel (forcingExt M P G) α j' ∧
      HasIntersectionPairSet (forcingExt M P G) α j' := by
  sorry

end OMA.S_mo_430262
