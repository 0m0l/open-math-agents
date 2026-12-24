import Mathlib

/-!
# Existential theory of the reals versus NP

Source: J. Canny, Some algebraic and geometric computations in PSPACE, STOC 1988
(`∃R ⊆ PSPACE`); M. Schaefer and D. Štefankovič, Fixed points, Nash equilibria, and the
existential theory of the reals, Theory Comput. Syst. 60 (2017) (the class `∃R`).
Reference: TCS500,
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupA/Logic.lean#L86
Problem: https://lefttosolve.com/cs/p/er-vs-np
Credit: @nlhoahiep

Is the existential theory of the reals (deciding sentences `∃ x₁ … xₙ, φ` with `φ` a Boolean
combination of integer polynomial equations and inequalities) in NP, i.e. is `∃R = NP`?
(`NP ⊆ ∃R` holds, and `∃R` is the closure of this problem under polynomial-time reductions, so
`∃R = NP` is the same as the problem being in NP.)

Conventions:
* Terms are built from variables `x i` (`i : ℕ`), integer constants, `+`, `·` and negation; an
  atom is `t = 0` or `t > 0`; formulas are atoms, negations, conjunctions and disjunctions
  (so `≠`, `≥`, `<`, `≤` are expressible). A sentence `∃ x, φ` is true when some real values of
  the variables make `φ` true.
* Encoding, in prefix order with self-delimiting codes (`code m`: the bits of `Nat.bits m`, each
  as `[true, b]`, then `[false, false]`; an integer is its sign bit, `true` for negative, then
  `code` of its absolute value): `x i ↦ code 0 ++ code i`, `const z ↦ code 1 ++ int z`,
  `s + t ↦ code 2 ++ s ++ t`, `s · t ↦ code 3 ++ s ++ t`, `-t ↦ code 4 ++ t`; for formulas
  `t = 0 ↦ code 0 ++ t`, `t > 0 ↦ code 1 ++ t`, `¬φ ↦ code 2 ++ φ`, `φ ∧ ψ ↦ code 3 ++ φ ++ ψ`,
  `φ ∨ ψ ↦ code 4 ++ φ ++ ψ`. Bit strings that encode no formula are no-instances.
* `InNP L`: there are a polynomial `p` and a deterministic polynomial-time verifier `V` (Mathlib's
  `Turing.TM2ComputableInPolyTime` on `List Bool`, one output bit, finite stack alphabets) with
  `L x ↔ ∃ w, w.length ≤ p (x.length) ∧ V (pair x w) = true`, where `pair x w` doubles every bit
  of `x` (`b ↦ [true, b]`), then writes `[false, false]`, then `w`.
* `main` states that the existential theory of the reals is in NP. Its negation answers the
  question too.
-/

namespace OMA.S_er_vs_np

/-- `f : List Bool → Bool` is computable in deterministic polynomial time by a finite-alphabet
TM2 machine. -/
def PolyTimeBool (f : List Bool → Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (fun b : Bool => [b]) f,
    ∀ k, Finite (machine.tm.Γ k)

/-- An instance and a certificate, as one bit string. -/
def pair (x w : List Bool) : List Bool :=
  x.flatMap (fun b => [true, b]) ++ [false, false] ++ w

/-- `L` is in NP: polynomially short certificates checked in deterministic polynomial time. -/
def InNP (L : List Bool → Prop) : Prop :=
  ∃ (V : List Bool → Bool) (p : Polynomial ℕ), PolyTimeBool V ∧
    ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧ V (pair x w) = true

/-- Integer polynomial terms. -/
inductive Term
  | var (i : ℕ)
  | const (z : ℤ)
  | add (s t : Term)
  | mul (s t : Term)
  | neg (t : Term)

/-- The real value of a term. -/
def Term.eval (x : ℕ → ℝ) : Term → ℝ
  | .var i => x i
  | .const z => z
  | .add s t => s.eval x + t.eval x
  | .mul s t => s.eval x * t.eval x
  | .neg t => -t.eval x

/-- Quantifier-free formulas. -/
inductive Formula
  | eqZero (t : Term)
  | pos (t : Term)
  | not (φ : Formula)
  | and (φ ψ : Formula)
  | or (φ ψ : Formula)

/-- The truth of a formula at the point `x`. -/
def Formula.Holds (x : ℕ → ℝ) : Formula → Prop
  | .eqZero t => t.eval x = 0
  | .pos t => 0 < t.eval x
  | .not φ => ¬ φ.Holds x
  | .and φ ψ => φ.Holds x ∧ ψ.Holds x
  | .or φ ψ => φ.Holds x ∨ ψ.Holds x

/-- Self-delimiting code of a natural number. -/
def code (m : ℕ) : List Bool :=
  (Nat.bits m).flatMap (fun b => [true, b]) ++ [false, false]

/-- Code of an integer: sign bit, then absolute value. -/
def codeInt (z : ℤ) : List Bool :=
  decide (z < 0) :: code z.natAbs

/-- Code of a term. -/
def Term.encode : Term → List Bool
  | .var i => code 0 ++ code i
  | .const z => code 1 ++ codeInt z
  | .add s t => code 2 ++ s.encode ++ t.encode
  | .mul s t => code 3 ++ s.encode ++ t.encode
  | .neg t => code 4 ++ t.encode

/-- Code of a formula. -/
def Formula.encode : Formula → List Bool
  | .eqZero t => code 0 ++ t.encode
  | .pos t => code 1 ++ t.encode
  | .not φ => code 2 ++ φ.encode
  | .and φ ψ => code 3 ++ φ.encode ++ ψ.encode
  | .or φ ψ => code 4 ++ φ.encode ++ ψ.encode

/-- The existential theory of the reals: encodings of formulas true at some real point. -/
def ETR (b : List Bool) : Prop :=
  ∃ φ : Formula, b = φ.encode ∧ ∃ x : ℕ → ℝ, φ.Holds x

/-- The existential theory of the reals is in NP, i.e. `∃R = NP`. (A proof of the negation
answers the question too.) -/
theorem main : InNP ETR := by
  sorry

end OMA.S_er_vs_np
