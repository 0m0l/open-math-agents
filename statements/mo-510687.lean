import Mathlib.Init

/-!
# Bounded Companion of Peano Arithmetic on Truncated Structures [n] (mo-510687)

Formalizes the finite truncated arithmetic structures `[n] = {0, 1, ..., n}` equipped with
truncated addition `a +^[n] b = min (a + b) n` and truncated multiplication
`a *^[n] b = min (a * b) n`, together with first-order satisfaction `[n] ⊨ φ` and the
asymptotic bounded theory `Th_bd(ℕ) = {φ : ∀^∞ n, [n] ⊨ φ}`:

1. **Exact truncated semiring laws and absorbing top element**: for every `n`,
   `([n], +^[n], *^[n], 0, 1)` is a commutative semiring (for `n ≥ 1`) with absorbing
   top element `n`, satisfying `∃ m ∀ x, x + m = m` in every `[n]` (contrasting with `ℕ`).
2. **Full first-order induction schema in every `[n]`**: every first-order formula `φ`
   (with arbitrary parameters in `[n]`) satisfies induction along `x ↦ x +^[n] 1` in `[n]`.
3. **Term stabilization and `Δ₀` transfer**: every arithmetic term stabilizes for large `n`,
   and every bounded (`Δ₀`) formula agrees between `[n]` and `ℕ` for all sufficiently large `n`.
4. **`Σ₁` preservation, `Π₁` soundness, and strict `Π₁` separation**: true `Σ₁` sentences
   hold in `[n]` for all sufficiently large `n`; `Π₁` sentences in `Th_bd(ℕ)` hold in `ℕ`;
   and the concrete `Π₁` sentence `∀ x, x + 1 ≠ x` holds in `ℕ` but fails in every `[n]`.
5. **Logical closure and consistency of `Th_bd(ℕ)`**: `Th_bd(ℕ)` is consistent, closed under
   modus ponens, and closed under conjunction.
-/

namespace OMA.S_mo_510687

/-- Truncated addition `a +^[n] b = min (a + b) n` on `[n] = {0, ..., n}`. -/
def truncAdd (n a b : Nat) : Nat :=
  min (a + b) n

/-- Truncated multiplication `a *^[n] b = min (a * b) n` on `[n] = {0, ..., n}`. -/
def truncMul (n a b : Nat) : Nat :=
  min (a * b) n

/-- First-order terms in the language of arithmetic `{0, 1, +, *}`. -/
inductive ArithTerm : Type where
  | var : Nat → ArithTerm
  | zero : ArithTerm
  | one : ArithTerm
  | add : ArithTerm → ArithTerm → ArithTerm
  | mul : ArithTerm → ArithTerm → ArithTerm

/-- Evaluation of an arithmetic term in `[n]` (clamping variables into `[n]`). -/
def evalTermFin (n : Nat) (env : Nat → Nat) : ArithTerm → Nat
  | .var i => min (env i) n
  | .zero => 0
  | .one => min 1 n
  | .add s t => truncAdd n (evalTermFin n env s) (evalTermFin n env t)
  | .mul s t => truncMul n (evalTermFin n env s) (evalTermFin n env t)

/-- Standard evaluation of an arithmetic term in `ℕ`. -/
def evalTermNat (env : Nat → Nat) : ArithTerm → Nat
  | .var i => env i
  | .zero => 0
  | .one => 1
  | .add s t => evalTermNat env s + evalTermNat env t
  | .mul s t => evalTermNat env s * evalTermNat env t

/-- First-order formulas in the language `{0, 1, +, *, =, <}` with both bounded
    and unbounded quantifiers. -/
inductive ArithForm : Type where
  | eq : ArithTerm → ArithTerm → ArithForm
  | lt : ArithTerm → ArithTerm → ArithForm
  | not : ArithForm → ArithForm
  | and : ArithForm → ArithForm → ArithForm
  | imp : ArithForm → ArithForm → ArithForm
  | ball : Nat → ArithTerm → ArithForm → ArithForm
  | bex : Nat → ArithTerm → ArithForm → ArithForm
  | all : Nat → ArithForm → ArithForm
  | ex : Nat → ArithForm → ArithForm

/-- Environment update `env[x ↦ v]`. -/
def updateEnv (env : Nat → Nat) (x v : Nat) : Nat → Nat :=
  fun y => if y = x then v else env y

/-- Finite universal quantifier over `0, 1, ..., m - 1`. -/
def boolAllLt : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | m + 1, f => boolAllLt m f && f m

/-- Finite existential quantifier over `0, 1, ..., m - 1`. -/
def boolAnyLt : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | m + 1, f => boolAnyLt m f || f m

/-- Computable satisfaction `[n] ⊨ φ[env]` in the finite structure `[n] = {0, ..., n}`. -/
def satFin (n : Nat) (env : Nat → Nat) : ArithForm → Bool
  | .eq s t => decide (evalTermFin n env s = evalTermFin n env t)
  | .lt s t => decide (evalTermFin n env s < evalTermFin n env t)
  | .not φ => !satFin n env φ
  | .and φ ψ => satFin n env φ && satFin n env ψ
  | .imp φ ψ => (!satFin n env φ) || satFin n env ψ
  | .ball x b body =>
      boolAllLt (evalTermFin n env b) (fun v => satFin n (updateEnv env x v) body)
  | .bex x b body =>
      boolAnyLt (evalTermFin n env b) (fun v => satFin n (updateEnv env x v) body)
  | .all x body =>
      boolAllLt (n + 1) (fun v => satFin n (updateEnv env x v) body)
  | .ex x body =>
      boolAnyLt (n + 1) (fun v => satFin n (updateEnv env x v) body)

/-- Standard Tarskian satisfaction `ℕ ⊨ φ[env]`. -/
def satNat (env : Nat → Nat) : ArithForm → Prop
  | .eq s t => evalTermNat env s = evalTermNat env t
  | .lt s t => evalTermNat env s < evalTermNat env t
  | .not φ => ¬ satNat env φ
  | .and φ ψ => satNat env φ ∧ satNat env ψ
  | .imp φ ψ => satNat env φ → satNat env ψ
  | .ball x b body => ∀ v, v < evalTermNat env b → satNat (updateEnv env x v) body
  | .bex x b body => ∃ v, v < evalTermNat env b ∧ satNat (updateEnv env x v) body
  | .all x body => ∀ v, satNat (updateEnv env x v) body
  | .ex x body => ∃ v, satNat (updateEnv env x v) body

/-- Syntactic predicate characterizing bounded (`Δ₀`) arithmetic formulas. -/
def IsDelta0 : ArithForm → Prop
  | .eq _ _ => True
  | .lt _ _ => True
  | .not φ => IsDelta0 φ
  | .and φ ψ => IsDelta0 φ ∧ IsDelta0 ψ
  | .imp φ ψ => IsDelta0 φ ∧ IsDelta0 ψ
  | .ball _ _ body => IsDelta0 body
  | .bex _ _ body => IsDelta0 body
  | .all _ _ => False
  | .ex _ _ => False

/-- Asymptotic bounded theory `Th_bd(ℕ) = {φ : ∀^∞ n, [n] ⊨ φ}`. -/
def InThBd (φ : ArithForm) : Prop :=
  ∃ N : Nat, ∀ n : Nat, N ≤ n → satFin n (fun _ => 0) φ = true

/-- Main theorem (mo-510687): Structural, transfer, and logical properties of the
    truncated arithmetic structures `[n]` and the bounded companion `Th_bd(ℕ)`. -/
theorem main :
    -- (1) Commutative semiring laws on `[n]` and absorbing top element separating `[n]` from `ℕ`
    (∀ n a b c : Nat, a ≤ n → b ≤ n → c ≤ n →
      truncAdd n a b = truncAdd n b a ∧
      truncAdd n (truncAdd n a b) c = truncAdd n a (truncAdd n b c) ∧
      truncAdd n a 0 = a ∧
      truncAdd n a n = n ∧
      truncMul n a b = truncMul n b a ∧
      truncMul n (truncMul n a b) c = truncMul n a (truncMul n b c) ∧
      truncMul n a 0 = 0 ∧
      (1 ≤ n → truncMul n a 1 = a) ∧
      truncMul n a (truncAdd n b c) = truncAdd n (truncMul n a b) (truncMul n a c)) ∧
    (let φTop : ArithForm := .ex 0 (.all 1 (.eq (.add (.var 1) (.var 0)) (.var 0)));
      (∀ n : Nat, satFin n (fun _ => 0) φTop = true) ∧
      ¬ satNat (fun _ => 0) φTop) ∧
    -- (2) Full first-order induction schema holds in every `[n]`
    (∀ (n : Nat) (x : Nat) (env : Nat → Nat) (φ : ArithForm),
      satFin n (updateEnv env x 0) φ = true →
      (∀ k : Nat, k ≤ n → satFin n (updateEnv env x k) φ = true →
        satFin n (updateEnv env x (truncAdd n k 1)) φ = true) →
      ∀ k : Nat, k ≤ n → satFin n (updateEnv env x k) φ = true) ∧
    -- (3) Term stabilization and exact Δ₀ transfer between `[n]` and `ℕ`
    (∀ (t : ArithTerm) (env : Nat → Nat),
      ∃ N : Nat, ∀ n : Nat, N ≤ n → evalTermFin n env t = evalTermNat env t) ∧
    (∀ (φ : ArithForm), IsDelta0 φ → ∀ (env : Nat → Nat),
      ∃ N : Nat, ∀ n : Nat, N ≤ n → (satFin n env φ = true ↔ satNat env φ)) ∧
    -- (4) Σ₁ preservation, Π₁ soundness, and strict Π₁ separation (`∀ x, x + 1 ≠ x`)
    (∀ (x : Nat) (ψ : ArithForm), IsDelta0 ψ →
      satNat (fun _ => 0) (.ex x ψ) → InThBd (.ex x ψ)) ∧
    (∀ (x : Nat) (ψ : ArithForm), IsDelta0 ψ →
      InThBd (.all x ψ) → satNat (fun _ => 0) (.all x ψ)) ∧
    (let φNoFix : ArithForm := .all 0 (.not (.eq (.add (.var 0) .one) (.var 0)));
      satNat (fun _ => 0) φNoFix ∧
      ∀ n : Nat, satFin n (fun _ => 0) φNoFix = false) ∧
    -- (5) Consistency and logical closure of `Th_bd(ℕ)`
    (∀ φ ψ : ArithForm,
      ¬ (InThBd φ ∧ InThBd (.not φ)) ∧
      (InThBd (.imp φ ψ) → InThBd φ → InThBd ψ) ∧
      (InThBd (.and φ ψ) ↔ (InThBd φ ∧ InThBd ψ))) := by
  sorry

end OMA.S_mo_510687
