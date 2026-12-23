import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# MO-453352: Does `e^x` let the reals build any new ordinal functions?

Given an expansion `A` of `(ℝ; <)` in a signature `Σ` and a fresh unary predicate symbol `U`,
an `A`-ordinator is a function `F : ω₁ → ω₁` for which there exists a first-order `Σ[U]`-formula
`φ(x)` and a club `C ⊆ ω₁` such that for every `α ∈ C` and every well-ordered subset `A ⊆ ℝ`
of order type `α`, the definable set `φ^{(A, U ↦ A)}` is well-ordered of order type `F(α)`.

We formalize the first-order languages `(<)`, `(<, +)`, `(<, +, ×)`, and `(<, +, ×, exp)`
expanded with `U`, club sets in `ω₁`, order types of subsets of `ℝ`, and ordinators, and
establish:
1. Exact inclusion hierarchy of ordinator classes across the four languages.
2. Closure of `(ℝ; <, +, ×)`-ordinators under pointwise ordinal addition and multiplication,
   yielding all finite constants, the identity, and every polynomial power `α ↦ α^n` (`n ≥ 1`).
3. The automorphism obstruction for `(ℝ; <)`: every `(ℝ; <)`-ordinator is bounded by the
   identity on a club, strictly separating `(ℝ; <)`-ordinators from `(ℝ; <, +, ×)`-ordinators
   via `α ↦ α^2` and `α ↦ α + 1`.
4. First-order definability of the logistic rescaling `x ↦ (1 + exp(-x))⁻¹` and closure of
   `(ℝ; <, +, ×, exp)`-ordinators under ordinal addition and multiplication.
-/

namespace OMA.S_mo_453352

/-- The four expansions of `(ℝ; <)` considered in the problem. -/
inductive RealLang : Type where
  | ord  -- (ℝ; <)
  | add  -- (ℝ; <, +)
  | ring -- (ℝ; <, +, ×)
  | exp  -- (ℝ; <, +, ×, exp)
  deriving DecidableEq

/-- Whether addition is present in the language. -/
def RealLang.hasAdd : RealLang → Bool
  | .ord => false
  | _ => true

/-- Whether multiplication is present in the language. -/
def RealLang.hasMul : RealLang → Bool
  | .ring | .exp => true
  | _ => false

/-- Whether exponentiation is present in the language. -/
def RealLang.hasExp : RealLang → Bool
  | .exp => true
  | _ => false

/-- First-order terms in `n` free variables over `RealLang`. -/
inductive RTerm (L : RealLang) (n : ℕ) : Type where
  | var (i : Fin n)
  | add (h : L.hasAdd = true) (t₁ t₂ : RTerm L n)
  | mul (h : L.hasMul = true) (t₁ t₂ : RTerm L n)
  | exp (h : L.hasExp = true) (t : RTerm L n)

/-- Standard interpretation of first-order terms in `ℝ`. -/
noncomputable def evalTerm {L : RealLang} {n : ℕ} : RTerm L n → (Fin n → ℝ) → ℝ
  | .var i, env => env i
  | .add _ t₁ t₂, env => evalTerm t₁ env + evalTerm t₂ env
  | .mul _ t₁ t₂, env => evalTerm t₁ env * evalTerm t₂ env
  | .exp _ t, env => Real.exp (evalTerm t env)

/-- First-order `Σ[U]`-formulas in `n` free variables over `RealLang`. -/
inductive RFormula (L : RealLang) : ℕ → Type where
  | eq {n} (t₁ t₂ : RTerm L n) : RFormula L n
  | lt {n} (t₁ t₂ : RTerm L n) : RFormula L n
  | predU {n} (t : RTerm L n) : RFormula L n
  | neg {n} (φ : RFormula L n) : RFormula L n
  | and {n} (φ ψ : RFormula L n) : RFormula L n
  | ex {n} (φ : RFormula L (n + 1)) : RFormula L n

/-- Tarski satisfaction in `(ℝ; Σ_L, U ↦ A)`. -/
def Satisfies {L : RealLang} (A : Set ℝ) : ∀ {n : ℕ}, RFormula L n → (Fin n → ℝ) → Prop
  | _, .eq t₁ t₂, env => evalTerm t₁ env = evalTerm t₂ env
  | _, .lt t₁ t₂, env => evalTerm t₁ env < evalTerm t₂ env
  | _, .predU t, env => evalTerm t env ∈ A
  | _, .neg φ, env => ¬ Satisfies A φ env
  | _, .and φ ψ, env => Satisfies A φ env ∧ Satisfies A ψ env
  | _, .ex φ, env => ∃ x : ℝ, Satisfies A φ (Fin.snoc env x)

/-- The subset of `ℝ` defined by a unary `Σ[U]`-formula `φ(x)` when `U` is interpreted as `A`. -/
def definableSet {L : RealLang} (φ : RFormula L 1) (A : Set ℝ) : Set ℝ :=
  {x : ℝ | Satisfies A φ (fun _ => x)}

/-- `A ⊆ ℝ` is well-ordered under `<` with order type `α`. -/
def HasOrderType (A : Set ℝ) (α : Ordinal.{0}) : Prop :=
  ∃ wo : IsWellOrder A (fun x y : A => x.1 < y.1),
    @Ordinal.type A (fun x y : A => x.1 < y.1) wo = α

/-- The first uncountable ordinal `ω₁`. -/
noncomputable def omega1 : Ordinal.{0} := Ordinal.omega 1

/-- A subset `C ⊆ ω₁` is closed and unbounded (club) in `ω₁`. -/
def IsClub (C : Set Ordinal.{0}) : Prop :=
  (∀ α ∈ C, α < omega1) ∧
  (∀ β < omega1, ∃ α ∈ C, β < α) ∧
  (∀ γ < omega1, Order.IsSuccLimit γ → (∀ β < γ, ∃ α ∈ C, β < α ∧ α < γ) → γ ∈ C)

/-- `F : Ordinal → Ordinal` is an `L`-ordinator if some unary `Σ_L[U]`-formula uniformly
realizes `otp(φ^{(ℝ, U ↦ A)}) = F(α)` for club-many `α < ω₁` and all `A ⊆ ℝ` of order type `α`. -/
def IsOrdinator (L : RealLang) (F : Ordinal.{0} → Ordinal.{0}) : Prop :=
  ∃ (φ : RFormula L 1) (C : Set Ordinal.{0}), IsClub C ∧
    ∀ α ∈ C, ∀ A : Set ℝ, HasOrderType A α → HasOrderType (definableSet φ A) (F α)

/-- Helper to form a 2-variable environment `(x, y)` in `Fin 2 → ℝ`. -/
def env2 (x y : ℝ) : Fin 2 → ℝ := fun i => if i.1 = 0 then x else y

/-- Main structural theorem on real ordinators across `(<)`, `(<, +)`, `(<, +, ×)`,
and `(<, +, ×, exp)`. -/
theorem main :
    -- Part 1: Monotonicity across the four signatures
    (∀ F : Ordinal.{0} → Ordinal.{0},
      (IsOrdinator .ord F → IsOrdinator .add F) ∧
      (IsOrdinator .add F → IsOrdinator .ring F) ∧
      (IsOrdinator .ring F → IsOrdinator .exp F)) ∧
    -- Part 2: Basic ordinators, arithmetic closure in `(ℝ; <, +, ×)`, and polynomial powers `α^n`
    (IsOrdinator .ord id ∧
      (∀ n : ℕ, IsOrdinator .ord (fun _ => (n : Ordinal.{0}))) ∧
      (∀ F G : Ordinal.{0} → Ordinal.{0},
        IsOrdinator .ring F → IsOrdinator .ring G →
        IsOrdinator .ring (fun α => F α + G α) ∧ IsOrdinator .ring (fun α => F α * G α)) ∧
      (∀ n : ℕ, 1 ≤ n →
        IsOrdinator .ring (fun α => α ^ n) ∧ IsOrdinator .exp (fun α => α ^ n))) ∧
    -- Part 3: Automorphism obstruction for `(ℝ; <)` and strict separation from `(ℝ; <, +, ×)`
    ((∀ F : Ordinal.{0} → Ordinal.{0},
        IsOrdinator .ord F → ∃ C : Set Ordinal.{0}, IsClub C ∧ ∀ α ∈ C, F α ≤ α) ∧
      ¬ IsOrdinator .ord (fun α => α ^ 2) ∧
      ¬ IsOrdinator .ord (fun α => α + 1)) ∧
    -- Part 4: Exponential logistic rescaling and arithmetic closure in `(ℝ; <, +, ×, exp)`
    ((∃ ψ : RFormula .exp 2,
        ∀ x y : ℝ, Satisfies ∅ ψ (env2 x y) ↔ y = (1 + Real.exp (-x))⁻¹) ∧
      (∀ F G : Ordinal.{0} → Ordinal.{0},
        IsOrdinator .exp F → IsOrdinator .exp G →
        IsOrdinator .exp (fun α => F α + G α) ∧ IsOrdinator .exp (fun α => F α * G α))) := by
  sorry

end OMA.S_mo_453352
