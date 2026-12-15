import Mathlib.Logic.Equiv.Defs

/-!
# Interpretability of Primitive Recursive Functions in Peano Arithmetic (MO 374118)

Let `R` be a set of defining equations for primitive recursive functions built up
from `0, succ, +, *` (in particular, the two equations for exponentiation
`x^0 = 1` and `x^(y+1) = x^y * x`). We formalize the positive answer to MO 374118:
`PA + R` is a definitional extension of `PA`, hence interpretable in `PA` in the
sense of Tarski–Mostowski–Robinson (TMR), and explain precisely how Gödel's
β-function coding delivers the defining recursion equation `(F)` (`x^(y+1) = x^y * x`).

Main results formalized in `main`:
1. **Gödel's β-function coding**: With `godelBeta c d i := c % (1 + (i + 1) * d)`,
   every finite sequence `l : List Nat` is coded by some `(c, d)`, and any code
   `(c, d)` admits a one-step extension appending an arbitrary value `v` at `n + 1`.
2. **Exponentiation & Formula (F) via β-coding**: Defining `ExpRel x y z` purely
   via `godelBeta`, we prove existence, uniqueness, the base equation
   `ExpRel x 0 z ↔ z = 1`, the recursion equation `(F)`
   `ExpRel x y z → (ExpRel x (y + 1) w ↔ w = z * x)`, and exact agreement
   `ExpRel x y z ↔ z = x ^ y`.
3. **General Primitive Recursion & TMR Interpretability**:
   - For any base `g` and step `h`, the β-coded relation `PrimRecRel g h` is
     functional and satisfies both primitive recursion equations.
   - Defining first-order formulas `BaseFormula` (in `{0, S, +, *}`) and
     `ExtFormula` (adding a binary function symbol `exp`), there exists a
     syntactic TMR translation `tmrTranslate : ExtFormula → BaseFormula`
     preserving truth on all valuations (`extEval ρ φ ↔ baseEval ρ (tmrTranslate φ)`)
     such that the translations of `exp(x, 0) = 1` and `(F) exp(x, S(y)) = exp(x, y) * x`
     hold universally.
4. **Non-degenerate negative witnesses**:
   - A relation agreeing with `x ^ y = z` on `y ≤ 1` fails `(F)` at `(2, 1)`.
   - A non-functional relation satisfying `R(x, 0, 1)` fails uniqueness at `(0, 0)`,
     showing why functionality of the defining formula `D` is required for
     definitional interpretability.
-/

namespace OMA.S_mo_374118

/-- Gödel's β-function: `β(c, d, i) = c mod (1 + (i + 1) * d)`. -/
def godelBeta (c d i : Nat) : Nat :=
  c % (1 + (i + 1) * d)

/-- Arithmetic relation defining exponentiation `x^y = z` via Gödel's β-function. -/
def ExpRel (x y z : Nat) : Prop :=
  ∃ c d : Nat,
    godelBeta c d 0 = 1 ∧
    (∀ i : Nat, i < y → godelBeta c d (i + 1) = godelBeta c d i * x) ∧
    godelBeta c d y = z

/-- General primitive recursion relation `f(x, y) = z` for base `g` and step `h` via β-coding. -/
def PrimRecRel (g : Nat → Nat) (h : Nat → Nat → Nat → Nat) (x y z : Nat) : Prop :=
  ∃ c d : Nat,
    godelBeta c d 0 = g x ∧
    (∀ i : Nat, i < y → godelBeta c d (i + 1) = h x i (godelBeta c d i)) ∧
    godelBeta c d y = z

/-- Terms in the base language of Peano Arithmetic `{0, S, +, *}`. -/
inductive BaseTerm : Type
  | var : Nat → BaseTerm
  | zero : BaseTerm
  | succ : BaseTerm → BaseTerm
  | add : BaseTerm → BaseTerm → BaseTerm
  | mul : BaseTerm → BaseTerm → BaseTerm

/-- First-order formulas in the base language of PA. -/
inductive BaseFormula : Type
  | eq : BaseTerm → BaseTerm → BaseFormula
  | bot : BaseFormula
  | imp : BaseFormula → BaseFormula → BaseFormula
  | all : BaseFormula → BaseFormula

/-- Terms in the extended language `PA + exp`. -/
inductive ExtTerm : Type
  | var : Nat → ExtTerm
  | zero : ExtTerm
  | succ : ExtTerm → ExtTerm
  | add : ExtTerm → ExtTerm → ExtTerm
  | mul : ExtTerm → ExtTerm → ExtTerm
  | exp : ExtTerm → ExtTerm → ExtTerm

/-- First-order formulas in the extended language `PA + exp`. -/
inductive ExtFormula : Type
  | eq : ExtTerm → ExtTerm → ExtFormula
  | bot : ExtFormula
  | imp : ExtFormula → ExtFormula → ExtFormula
  | all : ExtFormula → ExtFormula

/-- Standard semantics of `BaseTerm` in `ℕ` under de Bruijn valuation `ρ`. -/
def evalBaseTerm (ρ : Nat → Nat) : BaseTerm → Nat
  | .var n => ρ n
  | .zero => 0
  | .succ t => evalBaseTerm ρ t + 1
  | .add t₁ t₂ => evalBaseTerm ρ t₁ + evalBaseTerm ρ t₂
  | .mul t₁ t₂ => evalBaseTerm ρ t₁ * evalBaseTerm ρ t₂

/-- Valuation extension for a newly bound de Bruijn variable `0`. -/
def consEnv (v : Nat) (ρ : Nat → Nat) : Nat → Nat
  | 0 => v
  | n + 1 => ρ n

/-- Standard semantics of `BaseFormula` in `ℕ`. -/
def evalBaseFormula (ρ : Nat → Nat) : BaseFormula → Prop
  | .eq t₁ t₂ => evalBaseTerm ρ t₁ = evalBaseTerm ρ t₂
  | .bot => False
  | .imp φ ψ => evalBaseFormula ρ φ → evalBaseFormula ρ ψ
  | .all φ => ∀ v : Nat, evalBaseFormula (consEnv v ρ) φ

/-- Standard semantics of `ExtTerm` in `(ℕ, Nat.pow)`. -/
def evalExtTerm (ρ : Nat → Nat) : ExtTerm → Nat
  | .var n => ρ n
  | .zero => 0
  | .succ t => evalExtTerm ρ t + 1
  | .add t₁ t₂ => evalExtTerm ρ t₁ + evalExtTerm ρ t₂
  | .mul t₁ t₂ => evalExtTerm ρ t₁ * evalExtTerm ρ t₂
  | .exp t₁ t₂ => evalExtTerm ρ t₁ ^ evalExtTerm ρ t₂

/-- Standard semantics of `ExtFormula` in `(ℕ, Nat.pow)`. -/
def evalExtFormula (ρ : Nat → Nat) : ExtFormula → Prop
  | .eq t₁ t₂ => evalExtTerm ρ t₁ = evalExtTerm ρ t₂
  | .bot => False
  | .imp φ ψ => evalExtFormula ρ φ → evalExtFormula ρ ψ
  | .all φ => ∀ v : Nat, evalExtFormula (consEnv v ρ) φ

/-- Sentence `∀ x, exp(x, 0) = S(0)` in `ExtFormula`. -/
def expBaseAxiom : ExtFormula :=
  .all (.eq (.exp (.var 0) .zero) (.succ .zero))

/-- Sentence `(F)`: `∀ x y, exp(x, S(y)) = exp(x, y) * x` in `ExtFormula`. -/
def expStepAxiom : ExtFormula :=
  .all (.all (.eq (.exp (.var 1) (.succ (.var 0)))
                  (.mul (.exp (.var 1) (.var 0)) (.var 1))))

/-- Negative witness 1: a relation matching `x ^ y` for `y ≤ 1` but failing `(F)`. -/
def BadExpRel (x y z : Nat) : Prop :=
  (y = 0 ∧ z = 1) ∨ (y = 1 ∧ z = x)

/-- Negative witness 2: a non-functional relation satisfying `R(x, 0, 1)`. -/
def NonFuncRel (_x y z : Nat) : Prop :=
  y = 0 ∧ (z = 1 ∨ z = 2)

/--
Main theorem answering MO 374118:
1. **Gödel's β-function coding**: Every finite sequence `l : List Nat` is encoded by
   `godelBeta c d`, and every code `(c, d)` admits a one-step extension at `n + 1`.
2. **Exponentiation & Formula (F)**: `ExpRel` is functional, satisfies the base
   equation `ExpRel x 0 z ↔ z = 1` and the recursion step `(F)`
   `ExpRel x y z → (ExpRel x (y + 1) w ↔ w = z * x)`, and equals `z = x ^ y`.
3. **General primitive recursion & TMR interpretability**:
   - `PrimRecRel g h` is functional and satisfies both primitive recursion equations.
   - There exists a syntactic TMR translation `tr : ExtFormula → BaseFormula`
     preserving truth on every valuation (`evalExtFormula ρ φ ↔ evalBaseFormula ρ (tr φ)`)
     such that `tr expBaseAxiom` and `tr expStepAxiom` (Formula `(F)`) hold.
4. **Non-degenerate negative witnesses**:
   - `BadExpRel` matches `x ^ y` for `y ≤ 1` yet fails `(F)` at `(2, 1)`.
   - `NonFuncRel` satisfies `NonFuncRel x 0 1` yet fails uniqueness at `(0, 0)`.
-/
theorem main :
    -- 1: Gödel's β-function finite sequence coding & one-step extension
    ((∀ l : List Nat, ∃ c d : Nat, ∀ (i : Nat) (hi : i < l.length), godelBeta c d i = l[i]) ∧
     (∀ c d n v : Nat, ∃ c' d' : Nat,
        (∀ i : Nat, i ≤ n → godelBeta c' d' i = godelBeta c d i) ∧
        godelBeta c' d' (n + 1) = v)) ∧
    -- 2: Exponentiation via β-coding satisfies functionality, base, Formula (F), and equals `x ^ y`
    ((∀ x y : Nat, (∃ z : Nat, ExpRel x y z) ∧
        (∀ z₁ z₂ : Nat, ExpRel x y z₁ → ExpRel x y z₂ → z₁ = z₂)) ∧
     (∀ x z : Nat, ExpRel x 0 z ↔ z = 1) ∧
     (∀ x y z w : Nat, ExpRel x y z → (ExpRel x (y + 1) w ↔ w = z * x)) ∧
     (∀ x y z : Nat, ExpRel x y z ↔ z = x ^ y)) ∧
    -- 3: General primitive recursion coding & syntactic TMR interpretation of PA + exp in PA
    ((∀ (g : Nat → Nat) (h : Nat → Nat → Nat → Nat) (x y : Nat),
        (∃ z : Nat, PrimRecRel g h x y z) ∧
        (∀ z₁ z₂ : Nat, PrimRecRel g h x y z₁ → PrimRecRel g h x y z₂ → z₁ = z₂)) ∧
     (∀ (g : Nat → Nat) (h : Nat → Nat → Nat → Nat) (x z : Nat),
        PrimRecRel g h x 0 z ↔ z = g x) ∧
     (∀ (g : Nat → Nat) (h : Nat → Nat → Nat → Nat) (x y w : Nat),
        PrimRecRel g h x (y + 1) w ↔ ∃ z : Nat, PrimRecRel g h x y z ∧ w = h x y z) ∧
     (∃ tr : ExtFormula → BaseFormula,
        (∀ (ρ : Nat → Nat) (φ : ExtFormula),
          evalExtFormula ρ φ ↔ evalBaseFormula ρ (tr φ)) ∧
        (∀ ρ : Nat → Nat, evalBaseFormula ρ (tr expBaseAxiom)) ∧
        (∀ ρ : Nat → Nat, evalBaseFormula ρ (tr expStepAxiom)))) ∧
    -- 4: Non-degenerate negative witnesses
    ((∀ x y z : Nat, y ≤ 1 → (BadExpRel x y z ↔ z = x ^ y)) ∧
     (¬ ∃ w : Nat, BadExpRel 2 2 w) ∧
     (∀ x : Nat, NonFuncRel x 0 1) ∧
     (∃ z₁ z₂ : Nat, NonFuncRel 0 0 z₁ ∧ NonFuncRel 0 0 z₂ ∧ z₁ ≠ z₂)) := by
  sorry

end OMA.S_mo_374118
