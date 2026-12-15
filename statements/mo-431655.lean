import Mathlib.Init

/-!
# MathOverflow 431655: Slicing Large Ordinal Properties from Π₃-Reflection to Σ₂-Admissibility

This file formalizes the exact relationship between Lévy-hierarchy reflection properties
(`Π_k`-reflection), `Σ_n`-elementary reflection (Kranakis's criterion), and `Σ_n`-collection /
`Σ_n`-admissibility across cumulative transitive hierarchies `(M_β)_{β < α}` with
`M_α = ⋃_{β < α} M_β`.

Main results in `OMA.S_mo_431655.main`:
1. **Exact Absoluteness Bridge**: Transitivity yields `Δ₀`-absoluteness (`Σ₀`-elementarity)
   automatically; `Σ_n`-elementarity (`M_β ≺_{Σ_n} M_α`) implies upward absoluteness of
   `Σ_{n+1}` formulas and downward absoluteness of `Π_{n+1}` formulas; and `M_β ≺_{Σ₁} M_α`
   is equivalent to upward absoluteness of all `Π₁` formulas.
2. **General Positive Theorem**: For every `n : Nat`, `Σ_n`-elementary `Π_{n+2}`-reflection
   implies `Σ_{n+1}`-collection and `Σ_{n+1}`-admissibility (yielding bare `Π₂`-reflection →
   `Σ₁`-admissibility at `n = 0`, Kranakis's `Σ₁`-elementary `Π₃`-reflection → `Σ₂`-admissibility
   at `n = 1`, and `Σ₁₅`-elementary `Π₁₇`-reflection → `Σ₁₆`-admissibility at `n = 15`).
3. **Concrete Well-Founded Separation Model (Refutation of Bare `Π₃`-Reflection → `Σ₂`-Admissibility)**:
   There exists a well-founded cumulative transitive hierarchy `H` satisfying full first-order
   reflection (hence `Π_k`-reflection for every `k`, including `Π₃` and `Π₁₇`) and `Σ₁`-collection /
   `Σ₁`-admissibility, yet failing `Σ₂`-collection and `Σ₂`-admissibility (via an explicit
   parameter-free `Π₁ ⊆ Σ₂` total function on a bounded domain with cofinal range), and admitting
   no `Σ₁`-elementary proper stage `M_β ≺_{Σ₁} M_α`.
-/

namespace OMA.S_mo_431655

/-- Environment extension at de Bruijn index `0`. -/
def extendEnv {α : Type} (ρ : Nat → α) (a : α) : Nat → α
  | 0 => a
  | n + 1 => ρ n

/-- First-order formulas in the language `{=, ∈}` with explicit bounded and unbounded quantifiers
and de Bruijn indices. -/
inductive SetForm where
  | eq : Nat → Nat → SetForm
  | mem : Nat → Nat → SetForm
  | bot : SetForm
  | imp : SetForm → SetForm → SetForm
  | bAll : Nat → SetForm → SetForm
  | bEx : Nat → SetForm → SetForm
  | all : SetForm → SetForm
  | ex : SetForm → SetForm

/-- Syntactic `Δ₀` (bounded-quantifier) predicate on `SetForm`. -/
def IsDelta0 : SetForm → Prop
  | .eq _ _ => True
  | .mem _ _ => True
  | .bot => True
  | .imp φ ψ => IsDelta0 φ ∧ IsDelta0 ψ
  | .bAll _ φ => IsDelta0 φ
  | .bEx _ φ => IsDelta0 φ
  | .all _ => False
  | .ex _ => False

mutual
/-- Syntactic Lévy `Σ_n` hierarchy on `SetForm`. -/
inductive IsSigma : Nat → SetForm → Prop
  | of_delta0 {n : Nat} {φ : SetForm} : IsDelta0 φ → IsSigma n φ
  | of_pi {n : Nat} {φ : SetForm} : IsPi n φ → IsSigma (n + 1) φ
  | imp {n : Nat} {φ ψ : SetForm} : IsPi n φ → IsSigma n ψ → IsSigma n (.imp φ ψ)
  | ex {n : Nat} {φ : SetForm} : IsSigma (n + 1) φ → IsSigma (n + 1) (.ex φ)
  | bAll {n k : Nat} {φ : SetForm} : IsSigma n φ → IsSigma n (.bAll k φ)
  | bEx {n k : Nat} {φ : SetForm} : IsSigma n φ → IsSigma n (.bEx k φ)

/-- Syntactic Lévy `Π_n` hierarchy on `SetForm`. -/
inductive IsPi : Nat → SetForm → Prop
  | of_delta0 {n : Nat} {φ : SetForm} : IsDelta0 φ → IsPi n φ
  | of_sigma {n : Nat} {φ : SetForm} : IsSigma n φ → IsPi (n + 1) φ
  | imp {n : Nat} {φ ψ : SetForm} : IsSigma n φ → IsPi n ψ → IsPi n (.imp φ ψ)
  | all {n : Nat} {φ : SetForm} : IsPi (n + 1) φ → IsPi (n + 1) (.all φ)
  | bAll {n k : Nat} {φ : SetForm} : IsPi n φ → IsPi n (.bAll k φ)
  | bEx {n k : Nat} {φ : SetForm} : IsPi n φ → IsPi n (.bEx k φ)
end

/-- A cumulative transitive hierarchy `(M_β)_{β ∈ Idx}` with limit universe `M_α = ⋃_β M_β`
and membership relation `mem`. -/
structure CumHierarchy where
  Idx : Type
  Univ : Type
  mem : Univ → Univ → Prop
  stage : Idx → Univ → Prop
  trans_stage : ∀ (β : Idx) (x y : Univ), mem x y → stage β y → stage β x
  directed : ∀ (β₁ β₂ : Idx), ∃ β : Idx, ∀ x : Univ, (stage β₁ x ∨ stage β₂ x) → stage β x
  covering : ∀ x : Univ, ∃ β : Idx, stage β x

/-- All values of environment `ρ` lie in stage `M_β`. -/
def EnvInStage (H : CumHierarchy) (β : H.Idx) (ρ : Nat → H.Univ) : Prop :=
  ∀ k : Nat, H.stage β (ρ k)

/-- An environment `ρ` is bounded if all its values lie in some proper stage `M_β`. -/
def BoundedEnv (H : CumHierarchy) (ρ : Nat → H.Univ) : Prop :=
  ∃ β : H.Idx, EnvInStage H β ρ

/-- Tarskian satisfaction in the full limit universe `(H.Univ, H.mem)`. -/
def SatFull (H : CumHierarchy) (ρ : Nat → H.Univ) : SetForm → Prop
  | .eq i j => ρ i = ρ j
  | .mem i j => H.mem (ρ i) (ρ j)
  | .bot => False
  | .imp φ ψ => SatFull H ρ φ → SatFull H ρ ψ
  | .bAll k φ => ∀ x : H.Univ, H.mem x (ρ k) → SatFull H (extendEnv ρ x) φ
  | .bEx k φ => ∃ x : H.Univ, H.mem x (ρ k) ∧ SatFull H (extendEnv ρ x) φ
  | .all φ => ∀ x : H.Univ, SatFull H (extendEnv ρ x) φ
  | .ex φ => ∃ x : H.Univ, SatFull H (extendEnv ρ x) φ

/-- Tarskian satisfaction relativized to the proper stage `M_β = {x | H.stage β x}`. -/
def SatStage (H : CumHierarchy) (β : H.Idx) (ρ : Nat → H.Univ) : SetForm → Prop
  | .eq i j => ρ i = ρ j
  | .mem i j => H.mem (ρ i) (ρ j)
  | .bot => False
  | .imp φ ψ => SatStage H β ρ φ → SatStage H β ρ ψ
  | .bAll k φ => ∀ x : H.Univ, H.stage β x → H.mem x (ρ k) → SatStage H β (extendEnv ρ x) φ
  | .bEx k φ => ∃ x : H.Univ, H.stage β x ∧ H.mem x (ρ k) ∧ SatStage H β (extendEnv ρ x) φ
  | .all φ => ∀ x : H.Univ, H.stage β x → SatStage H β (extendEnv ρ x) φ
  | .ex φ => ∃ x : H.Univ, H.stage β x ∧ SatStage H β (extendEnv ρ x) φ

/-- `M_β ≺_{Σ_n} M_α`: every `Σ_n` formula is absolute between `M_β` and `M_α` on `M_β`-environments. -/
def SigmaElemStage (n : Nat) (H : CumHierarchy) (β : H.Idx) : Prop :=
  ∀ (φ : SetForm) (ρ : Nat → H.Univ),
    IsSigma n φ → EnvInStage H β ρ → (SatStage H β ρ φ ↔ SatFull H ρ φ)

/-- Bare `Π_k`-reflection: every `Π_k` formula true in `M_α` at a bounded environment reflects to
some proper stage `M_β` containing the environment. -/
def PiReflecting (k : Nat) (H : CumHierarchy) : Prop :=
  ∀ (φ : SetForm) (ρ : Nat → H.Univ),
    IsPi k φ → BoundedEnv H ρ → SatFull H ρ φ →
    ∃ β : H.Idx, EnvInStage H β ρ ∧ SatStage H β ρ φ

/-- Full first-order reflection: every `SetForm` true in `M_α` at a bounded environment reflects to
some proper stage `M_β` containing the environment. -/
def FullReflecting (H : CumHierarchy) : Prop :=
  ∀ (φ : SetForm) (ρ : Nat → H.Univ),
    BoundedEnv H ρ → SatFull H ρ φ →
    ∃ β : H.Idx, EnvInStage H β ρ ∧ SatStage H β ρ φ

/-- `Σ_n`-elementary `Π_k`-reflection (Kranakis's criterion at `n = 1, k = 3`): every `Π_k` formula
true in `M_α` at a bounded environment reflects to a `Σ_n`-elementary stage `M_β ≺_{Σ_n} M_α`. -/
def SigmaElemPiReflecting (n k : Nat) (H : CumHierarchy) : Prop :=
  ∀ (φ : SetForm) (ρ : Nat → H.Univ),
    IsPi k φ → BoundedEnv H ρ → SatFull H ρ φ →
    ∃ β : H.Idx, EnvInStage H β ρ ∧ SigmaElemStage n H β ∧ SatStage H β ρ φ

/-- `Σ_n`-collection on `H`: for every `Σ_n` relation total on a set `a ∈ M_α`, witnesses can be
collected inside a single proper stage `M_β`. -/
def SigmaCollection (n : Nat) (H : CumHierarchy) : Prop :=
  ∀ (φ : SetForm) (ρ : Nat → H.Univ) (a : H.Univ),
    IsSigma n φ → BoundedEnv H ρ →
    (∀ x : H.Univ, H.mem x a → ∃ y : H.Univ, SatFull H (extendEnv (extendEnv ρ x) y) φ) →
    ∃ β : H.Idx, ∀ x : H.Univ, H.mem x a →
      ∃ y : H.Univ, H.stage β y ∧ SatFull H (extendEnv (extendEnv ρ x) y) φ

/-- `Σ_n`-admissibility on `H`: no `Σ_n`-definable function with bounded domain `a ∈ M_α` has
unbounded range in `M_α`. -/
def SigmaAdmissible (n : Nat) (H : CumHierarchy) : Prop :=
  ∀ (φ : SetForm) (ρ : Nat → H.Univ) (a : H.Univ),
    IsSigma n φ → BoundedEnv H ρ →
    (∀ x : H.Univ, H.mem x a →
      ∃ y : H.Univ, SatFull H (extendEnv (extendEnv ρ x) y) φ ∧
        ∀ y' : H.Univ, SatFull H (extendEnv (extendEnv ρ x) y') φ → y' = y) →
    ∃ β : H.Idx, ∀ x y : H.Univ,
      H.mem x a → SatFull H (extendEnv (extendEnv ρ x) y) φ → H.stage β y

theorem main :
    -- (1) Exact absoluteness bridge: transitivity gives Σ₀-elementarity; Σ_n-elementarity gives
    --     upward Σ_{n+1} and downward Π_{n+1} absoluteness; Σ₁-elementarity ↔ upward Π₁ absoluteness
    (∀ (H : CumHierarchy) (β : H.Idx) (n : Nat),
      SigmaElemStage 0 H β ∧
      (SigmaElemStage n H β →
        (∀ φ ρ, IsSigma (n + 1) φ → EnvInStage H β ρ → SatStage H β ρ φ → SatFull H ρ φ) ∧
        (∀ φ ρ, IsPi (n + 1) φ → EnvInStage H β ρ → SatFull H ρ φ → SatStage H β ρ φ)) ∧
      (SigmaElemStage 1 H β ↔
        ∀ φ ρ, IsPi 1 φ → EnvInStage H β ρ → SatStage H β ρ φ → SatFull H ρ φ)) ∧
    -- (2) General positive theorem: Σ_n-elementary Π_{n+2}-reflection → Σ_{n+1}-collection & admissibility
    (∀ (n : Nat) (H : CumHierarchy),
      SigmaElemPiReflecting n (n + 2) H →
      SigmaCollection (n + 1) H ∧ SigmaAdmissible (n + 1) H) ∧
    -- (3) Bare Π₂-reflection already implies Σ₁-collection & Σ₁-admissibility (no extra elementarity needed)
    (∀ (H : CumHierarchy),
      PiReflecting 2 H → SigmaCollection 1 H ∧ SigmaAdmissible 1 H) ∧
    -- (4) Concrete well-founded transitive separation model: full FO-reflection (hence Π_k-reflection
    --     for all k, including Π₃ and Π₁₇) and Σ₁-collection/admissibility hold, yet Σ₂-collection,
    --     Σ₂-admissibility, and Σ₁-elementary reflection all fail
    (∃ H : CumHierarchy,
      WellFounded H.mem ∧
      FullReflecting H ∧
      (∀ k : Nat, PiReflecting k H) ∧
      SigmaCollection 1 H ∧
      SigmaAdmissible 1 H ∧
      ¬ SigmaCollection 2 H ∧
      ¬ SigmaAdmissible 2 H ∧
      (∀ β : H.Idx, ¬ SigmaElemStage 1 H β) ∧
      ¬ SigmaElemPiReflecting 1 3 H) := by
  sorry

end OMA.S_mo_431655
