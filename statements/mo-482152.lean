import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-
MathOverflow 482152: Explicit superexponential growth for Presburger Arithmetic.

Fischer and Rabin (1974) proved a super-exponential lower bound 2^(2^(c * n)) for
Presburger arithmetic. This statement formalizes Presburger arithmetic over
(ℕ, 0, 1, +, =, <) from first principles with exact binary-encoded symbol length
`bitLen`, together with the full quantifier-free Presburger language (binary
constants, scalar coefficients, and arbitrary divisibility predicates) and
straight-line addition chains (DAG witnesses), and asserts an explicit positive
constant c = 1/1000 (for all n ≥ 5000) for:
1. The Fischer-Rabin linear-size bounded multiplication engine;
2. Triply-exponential unique witnesses L ≥ 2^(2^(2^(n / 1000)));
3. Unconditional doubly-exponential lower bounds ≥ 2^(2^(n / 1000)) on every
   equivalent quantifier-free Presburger formula (even with binary constants and
   divisibility predicates) and on every addition-chain / DAG witness computing L.
-/

namespace OMA.S_mo_482152

/-- Binary bit-width of a natural number (at least 1), satisfying `n < 2 ^ bitWidth n`. -/
def bitWidth (n : Nat) : Nat :=
  Nat.log2 n + 1

/-- Terms of first-order Presburger arithmetic in the signature `{0, 1, +}`. -/
inductive PATerm : Type where
  | zero : PATerm
  | one : PATerm
  | var : Nat → PATerm
  | add : PATerm → PATerm → PATerm

/-- Formulas of first-order Presburger arithmetic over `(ℕ, 0, 1, +, =, <)`. -/
inductive PAForm : Type where
  | eq : PATerm → PATerm → PAForm
  | lt : PATerm → PATerm → PAForm
  | not : PAForm → PAForm
  | and : PAForm → PAForm → PAForm
  | or : PAForm → PAForm → PAForm
  | imp : PAForm → PAForm → PAForm
  | ex : Nat → PAForm → PAForm
  | all : Nat → PAForm → PAForm

/-- Environment update binding variable `v` to value `a`. -/
def envUpdate (ρ : Nat → Nat) (v a : Nat) : Nat → Nat :=
  fun i => if i = v then a else ρ i

/-- Environment assigning `x` to variable `0` and `0` to all other variables. -/
def singleEnv (x : Nat) : Nat → Nat :=
  fun i => if i = 0 then x else 0

/-- Standard evaluation of a Presburger term in `(ℕ, 0, 1, +)`. -/
def PATerm.eval (ρ : Nat → Nat) : PATerm → Nat
  | .zero => 0
  | .one => 1
  | .var i => ρ i
  | .add s t => s.eval ρ + t.eval ρ

/-- Standard Tarski semantics of a Presburger formula in `(ℕ, 0, 1, +, =, <)`. -/
def PAForm.eval (ρ : Nat → Nat) : PAForm → Prop
  | .eq s t => s.eval ρ = t.eval ρ
  | .lt s t => s.eval ρ < t.eval ρ
  | .not φ => ¬ φ.eval ρ
  | .and φ ψ => φ.eval ρ ∧ ψ.eval ρ
  | .or φ ψ => φ.eval ρ ∨ ψ.eval ρ
  | .imp φ ψ => φ.eval ρ → ψ.eval ρ
  | .ex v φ => ∃ a : Nat, φ.eval (envUpdate ρ v a)
  | .all v φ => ∀ a : Nat, φ.eval (envUpdate ρ v a)

/-- Exact binary-encoded symbol length of a Presburger term. -/
def PATerm.bitLen : PATerm → Nat
  | .zero => 1
  | .one => 1
  | .var i => 1 + bitWidth i
  | .add s t => 1 + s.bitLen + t.bitLen

/-- Exact binary-encoded symbol length of a Presburger formula. -/
def PAForm.bitLen : PAForm → Nat
  | .eq s t => 1 + s.bitLen + t.bitLen
  | .lt s t => 1 + s.bitLen + t.bitLen
  | .not φ => 1 + φ.bitLen
  | .and φ ψ => 1 + φ.bitLen + ψ.bitLen
  | .or φ ψ => 1 + φ.bitLen + ψ.bitLen
  | .imp φ ψ => 1 + φ.bitLen + ψ.bitLen
  | .ex v φ => 2 + bitWidth v + φ.bitLen
  | .all v φ => 2 + bitWidth v + φ.bitLen

/-- Linear terms of the extended quantifier-free Presburger language, allowing
arbitrary binary-encoded natural constants and scalar coefficients. -/
inductive QFTerm : Type where
  | const : Nat → QFTerm
  | var : Nat → QFTerm
  | add : QFTerm → QFTerm → QFTerm
  | smul : Nat → QFTerm → QFTerm

/-- Quantifier-free Presburger formulas (Presburger / Cooper elimination language),
allowing equalities, strict inequalities, and arbitrary divisibility predicates `m ∣ t`. -/
inductive QFPForm : Type where
  | eq : QFTerm → QFTerm → QFPForm
  | lt : QFTerm → QFTerm → QFPForm
  | dvd : Nat → QFTerm → QFPForm
  | not : QFPForm → QFPForm
  | and : QFPForm → QFPForm → QFPForm
  | or : QFPForm → QFPForm → QFPForm
  | imp : QFPForm → QFPForm → QFPForm

/-- Evaluation of an extended quantifier-free Presburger term. -/
def QFTerm.eval (ρ : Nat → Nat) : QFTerm → Nat
  | .const c => c
  | .var i => ρ i
  | .add s t => s.eval ρ + t.eval ρ
  | .smul a t => a * t.eval ρ

/-- Evaluation of an extended quantifier-free Presburger formula. -/
def QFPForm.eval (ρ : Nat → Nat) : QFPForm → Prop
  | .eq s t => s.eval ρ = t.eval ρ
  | .lt s t => s.eval ρ < t.eval ρ
  | .dvd m t => m ∣ t.eval ρ
  | .not φ => ¬ φ.eval ρ
  | .and φ ψ => φ.eval ρ ∧ ψ.eval ρ
  | .or φ ψ => φ.eval ρ ∨ ψ.eval ρ
  | .imp φ ψ => φ.eval ρ → ψ.eval ρ

/-- Exact binary-encoded symbol length of an extended quantifier-free term. -/
def QFTerm.bitLen : QFTerm → Nat
  | .const c => 1 + bitWidth c
  | .var i => 1 + bitWidth i
  | .add s t => 1 + s.bitLen + t.bitLen
  | .smul a t => 1 + bitWidth a + t.bitLen

/-- Exact binary-encoded symbol length of an extended quantifier-free formula. -/
def QFPForm.bitLen : QFPForm → Nat
  | .eq s t => 1 + s.bitLen + t.bitLen
  | .lt s t => 1 + s.bitLen + t.bitLen
  | .dvd m t => 1 + bitWidth m + t.bitLen
  | .not φ => 1 + φ.bitLen
  | .and φ ψ => 1 + φ.bitLen + ψ.bitLen
  | .or φ ψ => 1 + φ.bitLen + ψ.bitLen
  | .imp φ ψ => 1 + φ.bitLen + ψ.bitLen

/-- A single step in a straight-line addition chain (DAG witness over `{0, 1, +}`). -/
inductive AddStep : Type where
  | zero : AddStep
  | one : AddStep
  | add : Nat → Nat → AddStep

/-- A straight-line addition chain (DAG program) computing a sequence of natural numbers. -/
abbrev AddChain := List AddStep

/-- Value computed at step `i` of an addition chain (with out-of-range references returning 0). -/
def AddChain.evalAt (ch : AddChain) : Nat → Nat
  | 0 =>
    match ch[0]? with
    | some AddStep.one => 1
    | _ => 0
  | i + 1 =>
    match ch[i + 1]? with
    | some AddStep.zero => 0
    | some AddStep.one => 1
    | some (AddStep.add a b) =>
      (if a ≤ i then ch.evalAt a else 0) + (if b ≤ i then ch.evalAt b else 0)
    | none => 0

/-- Output value of a nonempty addition chain (the value of its final step, or 0 if empty). -/
def AddChain.output (ch : AddChain) : Nat :=
  match ch.length with
  | 0 => 0
  | n + 1 => ch.evalAt n

/-- Main theorem (MO 482152): Explicit positive lower bound `c = 1/1000` for
super-exponential growth in Presburger arithmetic.

1. (Fischer-Rabin linear-size bounded multiplication) For every `k : Nat`, there exists
   a Presburger formula `μ` of binary-encoded length `≤ 320 * k + 40` that exactly defines
   `ρ 0 = 2^(2^k) ∧ ρ 1 < 2^(2^k) ∧ ρ 3 = ρ 1 * ρ 2` (with `ρ 2, ρ 3` unbounded).
2. (Explicit super-exponential lower bound with `c = 1/1000`) For every `n ≥ 5000`,
   there exists a Presburger formula `Φ` of binary-encoded length `≤ n` and a natural
   number `L` uniquely defined by `Φ` (`∀ x, Φ.eval (singleEnv x) ↔ x = L`) such that:
   - `L ≥ 2 ^ (2 ^ (2 ^ (n / 1000)))`;
   - every quantifier-free Presburger formula `ψ` (with binary constants, scalar
     coefficients, and arbitrary divisibility predicates) equivalent to `Φ` on `ℕ`
     satisfies `ψ.bitLen ≥ 2 ^ (2 ^ (n / 1000))`;
   - every straight-line addition chain (DAG witness) `ch` with `ch.output = L`
     satisfies `ch.length ≥ 2 ^ (2 ^ (n / 1000))`. -/
theorem main :
    (∀ k : Nat, ∃ μ : PAForm,
      μ.bitLen ≤ 320 * k + 40 ∧
      ∀ ρ : Nat → Nat, μ.eval ρ ↔ ρ 0 = 2 ^ (2 ^ k) ∧ ρ 1 < 2 ^ (2 ^ k) ∧ ρ 3 = ρ 1 * ρ 2) ∧
    (∀ n : Nat, 5000 ≤ n →
      ∃ Φ : PAForm, ∃ L : Nat,
        Φ.bitLen ≤ n ∧
        (∀ x : Nat, Φ.eval (singleEnv x) ↔ x = L) ∧
        2 ^ (2 ^ (2 ^ (n / 1000))) ≤ L ∧
        (∀ ψ : QFPForm, (∀ x : Nat, ψ.eval (singleEnv x) ↔ Φ.eval (singleEnv x)) →
          2 ^ (2 ^ (n / 1000)) ≤ ψ.bitLen) ∧
        (∀ ch : AddChain, ch.output = L →
          2 ^ (2 ^ (n / 1000)) ≤ ch.length)) := by
  sorry

end OMA.S_mo_482152
