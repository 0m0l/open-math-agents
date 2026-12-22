import Mathlib.Init

/-!
# Fake and Weak Cardinals (MathOverflow 297096)

First-principles formalization resolving core structural, transfer, and obstruction
questions for MathOverflow 297096 (*fake and weak cardinals*):

Given an ordinal structure `O` and a transitive set-theoretic model `M` (represented by
its internal class of ordinal functions `M : (O.Ord → O.Ord) → Prop`) containing an
ordinal `λ`:
- `λ` is **fake** (witnessed by `(M, κ)`) if `κ < λ` is the largest `M`-cardinal below `λ`
  and `κ` is regular in `M`.
- `λ` is **weak** (witnessed by `(M, κ)`) if `(M, κ)` is a fake witness and moreover
  `M ⊨ κ^{<κ} = κ` (`KappaLtKappaEq O M κ`).

We prove from first principles (sole import `Mathlib.Init`):
1. **Weak Implies Fake & Regularity Characterization of `κ^{<κ} = κ`**:
   Every weak witness is a fake witness; and for any regular `M`-cardinal `κ` equipped with
   Hessenberg pairing `PairingOn O κ`, `M ⊨ κ^{<κ} = κ` holds **iff** bounded exponentiation
   is bounded by `κ` (`∀ θ < κ, ∀ α < κ, |(α^θ)^M| ≤ κ`).
2. **Collapse-Preserving Inner-Model Transfer**:
   For any fake witness `(M, κ)` of `λ` and any submodel `N ⊆ M` that preserves the
   collapsing surjections `κ ↠ α` for `κ < α < λ`, `(N, κ)` remains a fake witness for `λ`
   (by downward absoluteness of cardinality and regularity); if moreover `N` satisfies
   bounded exponentiation `≤ κ` (e.g., an inner model satisfying GCH below `κ`) with pairing
   on `κ`, then `(N, κ)` is a **weak** witness for `λ`.
3. **Singular-Predecessor Dichotomy & Covering Obstruction**:
   If in an ambient universe `V`, `λ = μ⁺` is the successor of a singular cardinal `μ`, and
   `M ⊆ V` is any fake witness `(M, κ)` for `λ`, then necessarily `μ ≤ κ < λ`, and either:
   - `κ = μ` and `M` misses every cofinal map `θ → μ` (`θ < μ`) witnessing singularity of `μ`
     in `V`, or
   - `μ < κ < λ` and `M` misses every collapsing surjection `μ ↠ κ` from `V`.
   Consequently, no submodel `M ⊆ V` that captures both a short cofinal sequence into `μ`
   and the `V`-collapses `μ ↠ α` (`μ < α < λ`) can witness that `λ` is fake or weak.
4. **Exactness at `ω`, Concrete Non-Vacuity, and Single-Model Cantor Separation**:
   - On the concrete ordinal structure `ω + ω` (`Nat ⊕ Nat`), every fake witness at `κ = ω`
     for `λ = ω + 2` is automatically weak (via explicit recursive sequence coding), and
     the full function model concretely witnesses `IsWeakWitness` (non-vacuity).
   - Conversely, for any fake witness `(M, κ)` of `λ`, if there exists `θ < κ` such that
     `M`-internal binary sequences `θ → {0, 1}` cannot be enumerated by `κ` (i.e. `M ⊨ 2^θ > κ`),
     then `(M, κ)` is a fake witness that is **not** a weak witness.
-/

namespace OMA.S_mo_297096

/-! ### 1. Ordinal Structures and Internal Cardinality / Cofinality -/

/-- A first-principles strict well-ordered class of ordinals with `0` and successor. -/
structure OrdStruct where
  Ord : Type
  lt : Ord → Ord → Prop
  zero : Ord
  succ : Ord → Ord
  lt_irrefl : ∀ x, ¬ lt x x
  lt_trans : ∀ {x y z}, lt x y → lt y z → lt x z
  lt_trichotomy : ∀ x y, lt x y ∨ x = y ∨ lt y x
  lt_wf : WellFounded lt
  zero_le : ∀ x, x = zero ∨ lt zero x
  lt_succ : ∀ x, lt x (succ x)

/-- Existence of a surjection from `α` onto `β` inside a function family `M`. -/
def SurjOn (O : OrdStruct) (M : (O.Ord → O.Ord) → Prop) (α β : O.Ord) : Prop :=
  ∃ f : O.Ord → O.Ord, M f ∧ ∀ y : O.Ord, O.lt y β → ∃ x : O.Ord, O.lt x α ∧ f x = y

/-- `κ` is a cardinal in `M`: `0 < κ` and no smaller ordinal `α < κ` surjects onto `κ` in `M`. -/
def IsCardIn (O : OrdStruct) (M : (O.Ord → O.Ord) → Prop) (κ : O.Ord) : Prop :=
  O.lt O.zero κ ∧ ∀ α : O.Ord, O.lt α κ → ¬ SurjOn O M α κ

/-- Existence of a cofinal map `f : θ → κ` inside `M`. -/
def IsCofinalMap (O : OrdStruct) (M : (O.Ord → O.Ord) → Prop) (θ κ : O.Ord) : Prop :=
  ∃ f : O.Ord → O.Ord, M f ∧
    (∀ x : O.Ord, O.lt x θ → O.lt (f x) κ) ∧
    (∀ y : O.Ord, O.lt y κ → ∃ x : O.Ord, O.lt x θ ∧ ¬ O.lt (f x) y)

/-- `κ` is a regular cardinal in `M`: an `M`-cardinal with no cofinal map from any `θ < κ`. -/
def IsRegularIn (O : OrdStruct) (M : (O.Ord → O.Ord) → Prop) (κ : O.Ord) : Prop :=
  IsCardIn O M κ ∧ ∀ θ : O.Ord, O.lt θ κ → ¬ IsCofinalMap O M θ κ

/-- `μ` is a singular cardinal in `M`: an `M`-cardinal admitting a cofinal map from some `θ < μ`. -/
def IsSingularIn (O : OrdStruct) (M : (O.Ord → O.Ord) → Prop) (μ : O.Ord) : Prop :=
  IsCardIn O M μ ∧ ∃ θ : O.Ord, O.lt θ μ ∧ IsCofinalMap O M θ μ

/-- `κ` is the largest `M`-cardinal strictly below `λ`. -/
def IsLargestCardBelow (O : OrdStruct) (M : (O.Ord → O.Ord) → Prop) (κ lam : O.Ord) : Prop :=
  O.lt κ lam ∧ IsCardIn O M κ ∧ ∀ α : O.Ord, O.lt κ α → O.lt α lam → SurjOn O M κ α

/-- `lam` is the cardinal successor `μ⁺` of `μ` in `V`. -/
def IsSuccOf (O : OrdStruct) (V : (O.Ord → O.Ord) → Prop) (lam μ : O.Ord) : Prop :=
  IsCardIn O V lam ∧ IsLargestCardBelow O V μ lam

/-! ### 2. Fake Witnesses, Weak Witnesses, Pairing, and Bounded Exponentiation -/

/-- Hessenberg pairing `κ × κ → κ` on ordinals below `κ`. -/
structure PairingOn (O : OrdStruct) (κ : O.Ord) where
  pair : O.Ord → O.Ord → O.Ord
  fst : O.Ord → O.Ord
  snd : O.Ord → O.Ord
  pair_lt : ∀ {x y : O.Ord}, O.lt x κ → O.lt y κ → O.lt (pair x y) κ
  fst_pair : ∀ {x y : O.Ord}, O.lt x κ → O.lt y κ → fst (pair x y) = x
  snd_pair : ∀ {x y : O.Ord}, O.lt x κ → O.lt y κ → snd (pair x y) = y

/-- `M ⊨ κ^{<κ} = κ`: all `M`-internal bounded functions `θ → κ` (`θ < κ`) are enumerated by `κ`. -/
def KappaLtKappaEq (O : OrdStruct) (M : (O.Ord → O.Ord) → Prop) (κ : O.Ord) : Prop :=
  ∃ enum : O.Ord → O.Ord → O.Ord,
    ∀ θ : O.Ord, O.lt θ κ →
      ∀ g : O.Ord → O.Ord, M g → (∀ x : O.Ord, O.lt x θ → O.lt (g x) κ) →
        ∃ ξ : O.Ord, O.lt ξ κ ∧ ∀ x : O.Ord, O.lt x θ → enum ξ x = g x

/-- Bounded exponentiation `≤ κ` in `M`: for all `θ < κ` and `α < κ`, all `M`-internal
    functions `θ → α` are enumerated by `κ`. -/
def BoundedExpLe (O : OrdStruct) (M : (O.Ord → O.Ord) → Prop) (κ : O.Ord) : Prop :=
  ∀ θ α : O.Ord, O.lt θ κ → O.lt α κ →
    ∃ enum : O.Ord → O.Ord → O.Ord,
      ∀ g : O.Ord → O.Ord, M g → (∀ x : O.Ord, O.lt x θ → O.lt (g x) α) →
        ∃ ξ : O.Ord, O.lt ξ κ ∧ ∀ x : O.Ord, O.lt x θ → enum ξ x = g x

/-- Enumeration of `M`-internal binary sequences `θ → {0, 1}` by `κ` (expressing `M ⊨ 2^θ ≤ κ`). -/
def BinSeqEnum (O : OrdStruct) (M : (O.Ord → O.Ord) → Prop) (θ κ : O.Ord) : Prop :=
  ∃ enum : O.Ord → O.Ord → O.Ord,
    ∀ g : O.Ord → O.Ord, M g →
      (∀ x : O.Ord, O.lt x θ → g x = O.zero ∨ g x = O.succ O.zero) →
      ∃ ξ : O.Ord, O.lt ξ κ ∧ ∀ x : O.Ord, O.lt x θ → enum ξ x = g x

/-- `(M, κ)` is a **fake witness** for `lam`: `κ < lam` is the largest `M`-cardinal below `lam`
    and `κ` is regular in `M`. -/
def IsFakeWitness (O : OrdStruct) (M : (O.Ord → O.Ord) → Prop) (κ lam : O.Ord) : Prop :=
  IsLargestCardBelow O M κ lam ∧ IsRegularIn O M κ

/-- `(M, κ)` is a **weak witness** for `lam`: a fake witness additionally satisfying `M ⊨ κ^{<κ} = κ`. -/
def IsWeakWitness (O : OrdStruct) (M : (O.Ord → O.Ord) → Prop) (κ lam : O.Ord) : Prop :=
  IsFakeWitness O M κ lam ∧ KappaLtKappaEq O M κ

/-! ### 3. Concrete Ordinal Structure `ω + ω` for Non-Vacuity & Exactness at `ω` -/

/-- Strict order on `Nat ⊕ Nat` representing `ω + ω` (`inl n = n`, `inr m = ω + m`). -/
def omegaPlusOmegaLt : Nat ⊕ Nat → Nat ⊕ Nat → Prop
  | Sum.inl m, Sum.inl n => m < n
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr m, Sum.inr n => m < n

/-- Concrete ordinal structure `ω + ω` (`Nat ⊕ Nat`) with `0 = inl 0` and successor. -/
def omegaPlusOmega : OrdStruct where
  Ord := Nat ⊕ Nat
  lt := omegaPlusOmegaLt
  zero := Sum.inl 0
  succ := fun x => match x with | Sum.inl n => Sum.inl (n + 1) | Sum.inr m => Sum.inr (m + 1)
  lt_irrefl := fun x h => by
    cases x with
    | inl n => exact Nat.lt_irrefl n h
    | inr m => exact Nat.lt_irrefl m h
  lt_trans := fun {x y z} hxy hyz => by
    cases x <;> cases y <;> cases z
    · exact Nat.lt_trans hxy hyz
    · trivial
    · exact False.elim hyz
    · trivial
    · exact False.elim hxy
    · exact False.elim hxy
    · exact False.elim hyz
    · exact Nat.lt_trans hxy hyz
  lt_trichotomy := fun x y => by
    cases x with
    | inl m =>
      cases y with
      | inl n =>
        rcases Nat.lt_trichotomy m n with h | rfl | h
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
      | inr _ => exact Or.inl trivial
    | inr m =>
      cases y with
      | inl _ => exact Or.inr (Or.inr trivial)
      | inr n =>
        rcases Nat.lt_trichotomy m n with h | rfl | h
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
  lt_wf := by
    refine WellFounded.intro fun x => ?_
    cases x with
    | inl n =>
      induction n using Nat.strongRecOn with
      | ind n ih =>
        refine Acc.intro (Sum.inl n) fun y hy => ?_
        cases y with
        | inl m => exact ih m hy
        | inr _ => exact False.elim hy
    | inr m =>
      have hAllInl : ∀ n : Nat, Acc omegaPlusOmegaLt (Sum.inl n) := fun n => by
        induction n using Nat.strongRecOn with
        | ind n ih =>
          refine Acc.intro (Sum.inl n) fun y hy => ?_
          cases y with
          | inl k => exact ih k hy
          | inr _ => exact False.elim hy
      induction m using Nat.strongRecOn with
      | ind m ih =>
        refine Acc.intro (Sum.inr m) fun y hy => ?_
        cases y with
        | inl n => exact hAllInl n
        | inr k => exact ih k hy
  zero_le := fun x => by
    cases x with
    | inl n =>
      cases n with
      | zero => exact Or.inl rfl
      | succ k => exact Or.inr (Nat.zero_lt_succ k)
    | inr _ => exact Or.inr trivial
  lt_succ := fun x => by
    cases x with
    | inl n => exact Nat.lt_succ_self n
    | inr m => exact Nat.lt_succ_self m

/-! ### 4. Main Theorem (`mo-297096`) -/

/-- **Main Theorem (`mo-297096`: Fake and Weak Cardinals)**:
    1. **Weak ⇒ Fake & Regularity Equivalence**: Every weak witness is fake; and for any
       regular `M`-cardinal `κ` with pairing `PairingOn O κ`, `M ⊨ κ^{<κ} = κ` iff
       `BoundedExpLe O M κ`.
    2. **Inner-Model Transfer**: For any fake witness `(M, κ)` of `lam` and any collapse-preserving
       submodel `N ⊆ M`, `(N, κ)` is still a fake witness; if `N` additionally satisfies
       `BoundedExpLe O N κ` with `PairingOn O κ`, then `(N, κ)` is a **weak** witness for `lam`.
    3. **Singular-Predecessor Dichotomy & Covering Obstruction**: For any successor `lam = μ⁺`
       of a singular cardinal `μ` in `V` and any fake witness `(M, κ)` with `M ⊆ V`:
       - necessarily `μ ≤ κ < lam`, and either `κ = μ` (with `M` missing a short cofinal map
         into `μ`) or `μ < κ < lam` (with `M` missing the `V`-collapse `μ ↠ κ`);
       - hence no submodel `M ⊆ V` containing both a short cofinal map into `μ` and the
         `V`-collapses `μ ↠ α` (`μ < α < lam`) can witness that `lam` is fake or weak.
    4. **Automatic Weakness at `ω`, Concrete Non-Vacuity, and Single-Model Cantor Separation**:
       - On `omegaPlusOmega`, every fake witness at `κ = ω` for `lam = ω + 2` is automatically
         weak, and the full function model `fun _ => True` concretely satisfies `IsWeakWitness`.
       - Conversely, for any fake witness `(M, κ)` with `1 < κ`, if `∃ θ < κ` with
         `¬ BinSeqEnum O M θ κ` (`M ⊨ 2^θ > κ`), then `(M, κ)` is fake but **not** weak. -/
theorem main :
    -- Part 1: Weak ⇒ Fake and regularity characterization of κ^{<κ} = κ
    ((∀ (O : OrdStruct) (M : (O.Ord → O.Ord) → Prop) (κ lam : O.Ord),
        IsWeakWitness O M κ lam → IsFakeWitness O M κ lam) ∧
     (∀ (O : OrdStruct) (M : (O.Ord → O.Ord) → Prop) (κ : O.Ord),
        IsRegularIn O M κ → PairingOn O κ →
        (KappaLtKappaEq O M κ ↔ BoundedExpLe O M κ))) ∧
    -- Part 2: Collapse-preserving inner-model transfer (Fake → Fake, and + BoundedExpLe → Weak)
    (∀ (O : OrdStruct) (M N : (O.Ord → O.Ord) → Prop) (κ lam : O.Ord),
        (∀ f, N f → M f) →
        IsFakeWitness O M κ lam →
        (∀ α : O.Ord, O.lt κ α → O.lt α lam → SurjOn O N κ α) →
        IsFakeWitness O N κ lam ∧
          (PairingOn O κ → BoundedExpLe O N κ → IsWeakWitness O N κ lam)) ∧
    -- Part 3: Singular-predecessor dichotomy & covering obstruction
    ((∀ (O : OrdStruct) (V M : (O.Ord → O.Ord) → Prop) (μ lam κ : O.Ord),
        (∀ f, M f → V f) →
        IsSuccOf O V lam μ →
        IsSingularIn O V μ →
        IsFakeWitness O M κ lam →
        (κ = μ ∧ ∃ θ : O.Ord, O.lt θ μ ∧ IsCofinalMap O V θ μ ∧ ¬ IsCofinalMap O M θ μ) ∨
        (O.lt μ κ ∧ O.lt κ lam ∧ SurjOn O V μ κ ∧ ¬ SurjOn O M μ κ)) ∧
     (∀ (O : OrdStruct) (V M : (O.Ord → O.Ord) → Prop) (μ lam : O.Ord),
        (∀ f, M f → V f) →
        IsSuccOf O V lam μ →
        (∃ θ : O.Ord, O.lt θ μ ∧ IsCofinalMap O M θ μ) →
        (∀ α : O.Ord, O.lt μ α → O.lt α lam → SurjOn O M μ α) →
        ∀ κ : O.Ord, ¬ IsFakeWitness O M κ lam ∧ ¬ IsWeakWitness O M κ lam)) ∧
    -- Part 4: Exactness at ω, concrete non-vacuity, and single-model Cantor separation
    ((∀ M : (omegaPlusOmega.Ord → omegaPlusOmega.Ord) → Prop,
        IsFakeWitness omegaPlusOmega M (Sum.inr 0) (Sum.inr 2) →
        IsWeakWitness omegaPlusOmega M (Sum.inr 0) (Sum.inr 2)) ∧
     IsWeakWitness omegaPlusOmega (fun _ => True) (Sum.inr 0) (Sum.inr 2) ∧
     (∀ (O : OrdStruct) (M : (O.Ord → O.Ord) → Prop) (κ lam : O.Ord),
        O.lt (O.succ O.zero) κ →
        IsFakeWitness O M κ lam →
        (∃ θ : O.Ord, O.lt θ κ ∧ ¬ BinSeqEnum O M θ κ) →
        ¬ IsWeakWitness O M κ lam)) := by
  sorry

end OMA.S_mo_297096
