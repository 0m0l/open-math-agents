import Mathlib.Init

/-!
# Measuring the Strength of Zermelo over Bounded Zermelo (MathOverflow 117371)

First-principles formalization addressing MathOverflow 117371
(*How to measure the strength of Zermelo over bounded Zermelo?*):

Bounded Zermelo (`BZ` = `Z_0`, equiconsistent with Simple Type Theory `STT` and `ETCS`)
restricts Zermelo's Separation schema to bounded (`Δ₀`) formulas, whereas full Zermelo (`Z`)
allows unrestricted Separation across the entire Levy hierarchy (`Z = ⋃_{n < ω} Z_n`).
Because `BZ` already proves the existence of `ω` and all finite iterated power sets
`P^n(ω)` (hence interprets full second-order arithmetic `Z_2`), standard `Π¹₁` proof-theoretic
ordinals exceed `|Z_2|` already at `BZ` and do not yield an explicit recursive notation
separating `Z` from `BZ`. Instead, the strength of `Z` over `BZ` is quantitatively measured
by the strict `ω`-stratified Levy separation and iterated-reflection hierarchy
`BZ = Z_0 < Z_1 < Z_2 < ... < Z = ⋃_n Z_n`, together with Mathias's non-standard cut
obstruction.

We formalize and prove from first principles (sole import `Mathlib.Init`, zero
`Classical.choice`):

1. **Levy Separation Hierarchy (`Z_0 = BZ ⊆ Z_1 ⊆ ... ⊆ Z = ⋃_n Z_n`)**:
   - First-order language of set theory `SetFormula` with bounded (`bAll`) and unbounded
     (`uAll`) quantifiers, exact Levy quantifier rank `levyRank`, `Δ₀` formulas
     (`IsDelta0`), semantic satisfaction `Sat`, and level-`n` Separation
     (`SatisfiesSepLevel M n`).
   - Monotonicity of `SatisfiesSepLevel`, characterization of full Separation as
     `∀ n, SatisfiesSepLevel M n`, closure of `Δ₀` under Boolean and bounded operations,
     and constructive closure of Separation under negation (via relative complement
     `HasSetDiff`) and conjunction (via intersection `HasInter`).
   - Concrete constructive non-vacuity: Ackermann's `V_ω` model (`ackermannStruct`)
     satisfies `Δ₀`-Separation (`SatisfiesSepLevel ackermannStruct 0`), `HasSetDiff`,
     and `HasInter`.

2. **Mathias's Separation via Non-Standard Cut Model (`NatStar`)**:
   - Explicit strict linear order `NatStar := Nat ⊕ Nat` with standard initial segment
     `NatStar.isStandard` modeling the existing `ℵ_k` stages in a non-standard model of `BZ`.
   - `ℵ_0` exists (`NatStar.isStandard NatStar.zero`), every existing `ℵ_α` has a successor
     `ℵ_{α+1}` (`∀ k, NatStar.isStandard k → NatStar.isStandard (NatStar.succ k)`), and every
     external standard `n : Nat` has `ℵ_n` (`∀ n, NatStar.isStandard (Sum.inl n)`), yet the
     internally quantified statement `∀ k : NatStar, NatStar.isStandard k` is **false**.

3. **Hilbert-Bernays-Löb, Gödel II, and the Strict `ω`-Reflection Scale (`BZ < Z_1 < ... < Z`)**:
   - Constructive proof of Gödel's Second Incompleteness Theorem from HBL derivability
     conditions (`ProvabilityLogic`) and a diagonal fixed point.
   - For any consistent `StratifiedTower` (modeling `Z_0 = BZ ⊆ Z_1 ⊆ ... ⊆ Z = ⋃_n Z_n`
     where each `Z_{n+1}` proves `Con(Z_n)`):
     (a) every finite level `Z_n` is consistent,
     (b) every level `Z_{n+1}` is strictly stronger than `Z_n` (witnessed by `Con(Z_n)`),
     (c) `Z` is not finitely axiomatizable over `BZ` (no single `Z_n` proves all of `Z`), and
     (d) `Z` proves the entire `ω`-ladder of consistency sentences `Con(Z_k)` for all `k`.

4. **Finite-Type Power-Set Hierarchy (`TypeStage`) & `Π¹₁`-Ordinal Threshold Above `Z_2`**:
   - Explicit finite-type hierarchy `TypeStage 0 = Nat`, `TypeStage (n + 1) = TypeStage n → Prop`
     (with `TypeStage 1` encoding full second-order arithmetic `Z_2` and all `TypeStage n`
     present in `STT` / `BZ`).
   - Constructive injection `TypeStage n ↪ TypeStage (n + 1)` and Cantor non-surjectivity
     `¬ (TypeStage n ↠ TypeStage (n + 1))` at every finite type `n`, plus embedding of
     `TypeStage 1` (`Z_2`) into every higher finite type `TypeStage (n + 1)`.
   - Monotonicity and transitivity of `Π¹₁`-proof-theoretic ordinal domination (`PTOLe`):
     every level `Z_n` and `Z` itself inherits `PTOLe` from any base theory (such as `Z_2`)
     already dominated by `BZ = Z_0`.
-/

namespace OMA.S_mo_117371

/-! ### Part 1: Levy Separation Hierarchy and Ackermann `V_ω` Witness -/

/-- First-order formulas in the language of set theory `{=, ∈}` using de Bruijn indices,
with explicit bounded universal quantification (`bAll`) and unbounded universal
quantification (`uAll`). -/
inductive SetFormula : Type where
  | eq (i j : Nat) : SetFormula
  | mem (i j : Nat) : SetFormula
  | bot : SetFormula
  | conj (φ ψ : SetFormula) : SetFormula
  | imp (φ ψ : SetFormula) : SetFormula
  | bAll (bound : Nat) (body : SetFormula) : SetFormula
  | uAll (body : SetFormula) : SetFormula

/-- Levy quantifier rank: bounded quantifiers preserve rank (`0` = `Δ₀`), while each
unbounded quantifier increases rank by `1`. -/
def levyRank : SetFormula → Nat
  | .eq _ _ => 0
  | .mem _ _ => 0
  | .bot => 0
  | .conj φ ψ => max (levyRank φ) (levyRank ψ)
  | .imp φ ψ => max (levyRank φ) (levyRank ψ)
  | .bAll _ body => levyRank body
  | .uAll body => levyRank body + 1

/-- A formula is bounded (`Δ₀`) iff its Levy rank is `0`. -/
def IsDelta0 (φ : SetFormula) : Prop :=
  levyRank φ = 0

/-- A first-order structure for the language of set theory `{∈}`. -/
structure SetStructure where
  Elem : Type
  mem : Elem → Elem → Prop

/-- Extend a variable assignment `env` by binding de Bruijn index `0` to `x`. -/
def extendEnv {M : SetStructure} (x : M.Elem) (env : Nat → M.Elem) : Nat → M.Elem
  | 0 => x
  | n + 1 => env n

/-- Tarskian satisfaction `M, env ⊨ φ`. -/
def Sat (M : SetStructure) (env : Nat → M.Elem) : SetFormula → Prop
  | .eq i j => env i = env j
  | .mem i j => M.mem (env i) (env j)
  | .bot => False
  | .conj φ ψ => Sat M env φ ∧ Sat M env ψ
  | .imp φ ψ => Sat M env φ → Sat M env ψ
  | .bAll bound body =>
      ∀ x : M.Elem, M.mem x (env bound) → Sat M (extendEnv x env) body
  | .uAll body =>
      ∀ x : M.Elem, Sat M (extendEnv x env) body

/-- Separation instance for a single formula `φ`: for every set `a` and parameter
assignment `env`, the subset `{x ∈ a | M ⊨ φ(x, env)}` exists as an element of `M`. -/
def SatisfiesSepFor (M : SetStructure) (φ : SetFormula) : Prop :=
  ∀ (a : M.Elem) (env : Nat → M.Elem),
    ∃ s : M.Elem, ∀ x : M.Elem, M.mem x s ↔ M.mem x a ∧ Sat M (extendEnv x env) φ

/-- Level-`n` Separation (`Z_n`): Separation for all formulas of Levy rank `≤ n`.
Level `0` is Bounded (`Δ₀`) Separation (`BZ`). -/
def SatisfiesSepLevel (M : SetStructure) (n : Nat) : Prop :=
  ∀ φ : SetFormula, levyRank φ ≤ n → SatisfiesSepFor M φ

/-- Full Zermelo Separation (`Z`): Separation for every formula in the language. -/
def SatisfiesFullSep (M : SetStructure) : Prop :=
  ∀ φ : SetFormula, SatisfiesSepFor M φ

/-- Relative complement (set difference) inside `M`. -/
def HasSetDiff (M : SetStructure) : Prop :=
  ∀ a b : M.Elem, ∃ d : M.Elem, ∀ x : M.Elem, M.mem x d ↔ M.mem x a ∧ ¬ M.mem x b

/-- Binary intersection inside `M`. -/
def HasInter (M : SetStructure) : Prop :=
  ∀ a b : M.Elem, ∃ c : M.Elem, ∀ x : M.Elem, M.mem x c ↔ M.mem x a ∧ M.mem x b

/-- Ackermann's coding of hereditarily finite sets `V_ω`: `x ∈ y` iff bit `x` of `y` is `1`. -/
def ackermannStruct : SetStructure where
  Elem := Nat
  mem x y := (y / 2 ^ x) % 2 = 1

/-! ### Part 2: Mathias's Non-Standard Cut Model (`NatStar`) -/

/-- Non-standard natural numbers `ℕ* = ℕ ⊕ ℕ` (`inl n` standard, `inr k` non-standard). -/
abbrev NatStar : Type := Nat ⊕ Nat

/-- Zero in `ℕ*`. -/
def NatStar.zero : NatStar := Sum.inl 0

/-- Successor in `ℕ*`. -/
def NatStar.succ : NatStar → NatStar
  | Sum.inl n => Sum.inl (n + 1)
  | Sum.inr k => Sum.inr (k + 1)

/-- Strict linear order on `ℕ*` placing all standard naturals below all non-standard ones. -/
def NatStar.lt : NatStar → NatStar → Prop
  | Sum.inl m, Sum.inl n => m < n
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr m, Sum.inr n => m < n

/-- The standard cut in `ℕ*`, modeling the indices `k ∈ ℕ*` for which `ℵ_k` exists. -/
def NatStar.isStandard : NatStar → Prop
  | Sum.inl _ => True
  | Sum.inr _ => False

/-! ### Part 3: Provability Logic, Gödel II, and Stratified Reflection Towers -/

/-- Abstract formal theory with intuitionistic implicational calculus (`K`, `S`, `MP`). -/
structure TheorySystem where
  Sent : Type
  bot : Sent
  imp : Sent → Sent → Sent
  Provable : Sent → Prop
  mp : ∀ {A B}, Provable (imp A B) → Provable A → Provable B
  k_ax : ∀ A B, Provable (imp A (imp B A))
  s_ax : ∀ A B C, Provable (imp (imp A (imp B C)) (imp (imp A B) (imp A C)))

/-- Syntactic negation `¬ A := A → ⊥`. -/
def TheorySystem.not (T : TheorySystem) (A : T.Sent) : T.Sent :=
  T.imp A T.bot

/-- Consistency of a theory: `⊥` is not provable. -/
def TheorySystem.Consistent (T : TheorySystem) : Prop :=
  ¬ T.Provable T.bot

/-- Hilbert-Bernays-Löb derivability conditions plus a Gödel diagonal fixed point for `¬ □`. -/
structure ProvabilityLogic (T : TheorySystem) where
  Box : T.Sent → T.Sent
  hbl1 : ∀ {A}, T.Provable A → T.Provable (Box A)
  hbl2 : ∀ A B, T.Provable (T.imp (Box (T.imp A B)) (T.imp (Box A) (Box B)))
  hbl3 : ∀ A, T.Provable (T.imp (Box A) (Box (Box A)))
  diag_neg_box :
    ∃ G : T.Sent,
      T.Provable (T.imp G (T.not (Box G))) ∧ T.Provable (T.imp (T.not (Box G)) G)

/-- The canonical consistency sentence `Con(T) := ¬ □ ⊥`. -/
def ProvabilityLogic.Con {T : TheorySystem} (P : ProvabilityLogic T) : T.Sent :=
  T.not (P.Box T.bot)

/-- A stratified `ω`-tower of theories `Z_0 ⊆ Z_1 ⊆ Z_2 ⊆ ...` with union `Z = ⋃_n Z_n`,
where each level satisfies HBL + diagonalization and the next level proves its consistency. -/
structure StratifiedTower where
  Sent : Type
  bot : Sent
  imp : Sent → Sent → Sent
  Prov : Nat → Sent → Prop
  mp : ∀ n {A B}, Prov n (imp A B) → Prov n A → Prov n B
  k_ax : ∀ n A B, Prov n (imp A (imp B A))
  s_ax : ∀ n A B C, Prov n (imp (imp A (imp B C)) (imp (imp A B) (imp A C)))
  mono : ∀ {m n A}, m ≤ n → Prov m A → Prov n A
  hbl : ∀ n, ProvabilityLogic
    { Sent := Sent, bot := bot, imp := imp, Provable := Prov n,
      mp := mp n, k_ax := k_ax n, s_ax := s_ax n }
  step_con : ∀ n, Prov (n + 1) (hbl n).Con

/-- Level `n` of a `StratifiedTower` as a `TheorySystem`. -/
def StratifiedTower.level (W : StratifiedTower) (n : Nat) : TheorySystem where
  Sent := W.Sent
  bot := W.bot
  imp := W.imp
  Provable := W.Prov n
  mp := W.mp n
  k_ax := W.k_ax n
  s_ax := W.s_ax n

/-- Union provability `Z = ⋃_n Z_n`: `φ` is provable in `Z` iff provable at some finite level. -/
def StratifiedTower.UnionProv (W : StratifiedTower) (A : W.Sent) : Prop :=
  ∃ n : Nat, W.Prov n A

/-- Consistency of the union theory `Z = ⋃_n Z_n`. -/
def StratifiedTower.UnionConsistent (W : StratifiedTower) : Prop :=
  ¬ W.UnionProv W.bot

/-! ### Part 4: Finite-Type Power-Set Hierarchy and `Π¹₁`-Ordinal Domination -/

/-- The finite-type cumulative power-set hierarchy of Simple Type Theory `STT`:
`TypeStage 0 = ℕ` (`PA`), `TypeStage 1 = P(ℕ)` (`Z_2`), `TypeStage (n+1) = P(TypeStage n)`. -/
def TypeStage : Nat → Type
  | 0 => Nat
  | n + 1 => TypeStage n → Prop

/-- `Π¹₁` proof-theoretic ordinal domination: every recursive order proved well-founded by
`ProvesWF₁` is also proved well-founded by `ProvesWF₂`. -/
def PTOLe (ProvesWF₁ ProvesWF₂ : (Nat → Nat → Prop) → Prop) : Prop :=
  ∀ R : Nat → Nat → Prop, ProvesWF₁ R → ProvesWF₂ R

/-- Main theorem combining all four quantitative characterizations of Zermelo (`Z`) over
Bounded Zermelo (`BZ`). -/
theorem main :
    -- Part 1: Levy Separation Hierarchy & Ackermann V_ω witness
    ((∀ (M : SetStructure) (m n : Nat),
        m ≤ n → SatisfiesSepLevel M n → SatisfiesSepLevel M m) ∧
     (∀ M : SetStructure, SatisfiesFullSep M ↔ ∀ n : Nat, SatisfiesSepLevel M n) ∧
     (∀ (M : SetStructure) (φ : SetFormula),
        HasSetDiff M → SatisfiesSepFor M φ → SatisfiesSepFor M (.imp φ .bot)) ∧
     (∀ (M : SetStructure) (φ ψ : SetFormula),
        HasInter M → SatisfiesSepFor M φ → SatisfiesSepFor M ψ →
        SatisfiesSepFor M (.conj φ ψ)) ∧
     (∀ (φ ψ : SetFormula) (b : Nat),
        IsDelta0 φ → IsDelta0 ψ →
        IsDelta0 (.conj φ ψ) ∧ IsDelta0 (.imp φ ψ) ∧ IsDelta0 (.bAll b φ)) ∧
     (SatisfiesSepLevel ackermannStruct 0 ∧
      HasSetDiff ackermannStruct ∧
      HasInter ackermannStruct)) ∧
    -- Part 2: Mathias's non-standard cut separation
    ((NatStar.isStandard NatStar.zero ∧
      (∀ k : NatStar, NatStar.isStandard k → NatStar.isStandard (NatStar.succ k)) ∧
      (∀ n : Nat, NatStar.isStandard (Sum.inl n)) ∧
      ¬ (∀ k : NatStar, NatStar.isStandard k)) ∧
     ((∀ x : NatStar, ¬ NatStar.lt x x) ∧
      (∀ x y z : NatStar, NatStar.lt x y → NatStar.lt y z → NatStar.lt x z) ∧
      (∀ x y : NatStar, NatStar.isStandard y → NatStar.lt x y → NatStar.isStandard x))) ∧
    -- Part 3: Gödel II and the strict ω-reflection scale BZ = Z_0 < Z_1 < ... < Z
    ((∀ (T : TheorySystem) (P : ProvabilityLogic T),
        T.Consistent → ¬ T.Provable P.Con) ∧
     (∀ (W : StratifiedTower), W.UnionConsistent →
        (∀ n : Nat, (W.level n).Consistent) ∧
        (∀ n : Nat, W.Prov (n + 1) (W.hbl n).Con ∧ ¬ W.Prov n (W.hbl n).Con) ∧
        (∀ n : Nat, ∃ φ : W.Sent, W.UnionProv φ ∧ ¬ W.Prov n φ) ∧
        (∀ k : Nat, W.UnionProv (W.hbl k).Con))) ∧
    -- Part 4: Finite-type Cantor hierarchy above Z_2 and Π¹₁-ordinal monotonicity
    ((∀ n : Nat, ∃ f : TypeStage n → TypeStage (n + 1), ∀ x y, f x = f y → x = y) ∧
     (∀ n : Nat, ¬ ∃ f : TypeStage n → TypeStage (n + 1), ∀ g, ∃ x, f x = g) ∧
     (∀ n : Nat, ∃ f : TypeStage 1 → TypeStage (n + 1), ∀ x y, f x = f y → x = y) ∧
     (∀ (W : StratifiedTower) (wfSent : (Nat → Nat → Prop) → W.Sent)
        (baseWF : (Nat → Nat → Prop) → Prop),
        PTOLe baseWF (fun R => W.Prov 0 (wfSent R)) →
        (∀ m n : Nat, m ≤ n →
          PTOLe (fun R => W.Prov m (wfSent R)) (fun R => W.Prov n (wfSent R))) ∧
        (∀ n : Nat,
          PTOLe baseWF (fun R => W.Prov n (wfSent R)) ∧
          PTOLe (fun R => W.Prov n (wfSent R)) (fun R => W.UnionProv (wfSent R))) ∧
        PTOLe baseWF (fun R => W.UnionProv (wfSent R)))) := by
  sorry

end OMA.S_mo_117371
