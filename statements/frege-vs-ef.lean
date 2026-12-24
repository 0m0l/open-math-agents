import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Does Frege polynomially simulate Extended Frege?

Source: https://eccc.weizmann.ac.il/report/2026/166/
Credit: @592pmp4wyd-dot

Is there a polynomial `p` such that every tautology with an Extended Frege
proof of length `ℓ` has a Frege proof of length at most `p ℓ`?

Formalization notes. Formulas use negation and implication over variables
indexed by natural numbers (a complete basis). The size of a formula is its
symbol count, with a variable `var n` costing `Nat.log2 (n + 1) + 2`, i.e.
its index written in binary; proof size is the sum of the sizes of its lines
(plus, for Extended Frege, the sizes of the extension definitions). This is
polynomially equivalent to the usual bit-length of a proof.

Frege is taken to be the Łukasiewicz Hilbert system (three axiom schemas and
modus ponens); all Frege systems polynomially simulate each other
(Cook–Reckhow), so this choice does not change the question. An Extended
Frege proof consists of extension definitions `(p, ψ)`, listed most recent
first, where each extension variable `p` does not occur in the conclusion,
in its own defining formula, or in any earlier defining formula, and is
distinct from the other extension variables; together with a derivation that
may additionally use the extension axioms `p → ψ` and `ψ → p` (the
equivalence `p ↔ ψ` written in the negation/implication fragment).

The bound `C * (ℓ + 2) ^ k` ranges over exactly the functions bounded above
by a polynomial, so its existence is equivalent to the existence of the
polynomial `p` in the source statement.
-/

namespace OMA.S_frege_vs_ef

/-- Propositional formulas over variables indexed by natural numbers, in the
negation/implication fragment. -/
inductive Fml where
  | var : ℕ → Fml
  | neg : Fml → Fml
  | imp : Fml → Fml → Fml
deriving DecidableEq

namespace Fml

/-- Symbol count of a formula, with a variable index charged at its binary
length. -/
def size : Fml → ℕ
  | var n => Nat.log2 (n + 1) + 2
  | neg φ => size φ + 1
  | imp φ ψ => size φ + size ψ + 1

/-- Evaluation under a truth assignment. -/
def eval (a : ℕ → Bool) : Fml → Bool
  | var n => a n
  | neg φ => !(eval a φ)
  | imp φ ψ => !eval a φ || eval a ψ

/-- `Occurs p φ` says the variable `p` occurs in `φ`. -/
def Occurs (p : ℕ) : Fml → Prop
  | var n => p = n
  | neg φ => Occurs p φ
  | imp φ ψ => Occurs p φ ∨ Occurs p ψ

/-- A formula is a tautology if every assignment satisfies it. -/
def IsTautology (φ : Fml) : Prop :=
  ∀ a : ℕ → Bool, eval a φ = true

end Fml

open Fml

/-- The three Łukasiewicz axiom schemas:
`φ → (ψ → φ)`, `(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))`, and
`(¬φ → ¬ψ) → (ψ → φ)`. -/
def IsAxiom (θ : Fml) : Prop :=
  (∃ φ ψ, θ = imp φ (imp ψ φ)) ∨
  (∃ φ ψ χ, θ = imp (imp φ (imp ψ χ)) (imp (imp φ ψ) (imp φ χ))) ∨
  (∃ φ ψ, θ = imp (imp (neg φ) (neg ψ)) (imp ψ φ))

/-- A derivation from a list of extra hypotheses `hyps`: every line is an
axiom instance, one of the hypotheses, or follows by modus ponens from two
earlier lines. -/
def IsDerivation (hyps : List Fml) (L : List Fml) : Prop :=
  ∀ i (hi : i < L.length),
    IsAxiom (L.get ⟨i, hi⟩) ∨ L.get ⟨i, hi⟩ ∈ hyps ∨
      ∃ j k, ∃ hj : j < L.length, ∃ hk : k < L.length,
        j < i ∧ k < i ∧ L.get ⟨k, hk⟩ = imp (L.get ⟨j, hj⟩) (L.get ⟨i, hi⟩)

/-- Total size of a list of proof lines. -/
def proofSize (L : List Fml) : ℕ :=
  (L.map Fml.size).sum

/-- A Frege proof of `φ`: a derivation from no hypotheses whose last line
is `φ`. -/
def IsFregeProof (L : List Fml) (φ : Fml) : Prop :=
  IsDerivation [] L ∧ ∃ h : L ≠ [], L.getLast h = φ

/-- Validity of a list of extension definitions for conclusion `φ`, listed
most recent first: each extension variable is fresh for `φ`, for its own
defining formula and for every earlier defining formula, and distinct from
the other extension variables. (It may occur in later defining formulas,
which is the point of the extension rule.) -/
def ValidDefs (φ : Fml) : List (ℕ × Fml) → Prop
  | [] => True
  | (p, ψ) :: rest =>
      ¬ Occurs p φ ∧ ¬ Occurs p ψ ∧
        (∀ q χ, (q, χ) ∈ rest → p ≠ q ∧ ¬ Occurs p χ) ∧
        ValidDefs φ rest

/-- The extension axioms `p → ψ` and `ψ → p` for each definition. -/
def extAxioms (defs : List (ℕ × Fml)) : List Fml :=
  defs.flatMap fun d => [imp (var d.1) d.2, imp d.2 (var d.1)]

/-- An Extended Frege proof of `φ`: valid extension definitions together
with a derivation from the extension axioms whose last line is `φ`. -/
def IsEFProof (defs : List (ℕ × Fml)) (L : List Fml) (φ : Fml) : Prop :=
  ValidDefs φ defs ∧ IsDerivation (extAxioms defs) L ∧
    ∃ h : L ≠ [], L.getLast h = φ

/-- Total size of an Extended Frege proof: the extension definitions plus
the derivation lines. -/
def efSize (defs : List (ℕ × Fml)) (L : List Fml) : ℕ :=
  (defs.map fun d => Fml.size (var d.1) + Fml.size d.2 + 1).sum + proofSize L

/-- Does Frege polynomially simulate Extended Frege? There are constants
`C` and `k` such that every tautology with an Extended Frege proof of size
`ℓ` has a Frege proof of size at most `C * (ℓ + 2) ^ k`. -/
theorem main :
    ∃ C k : ℕ, ∀ (φ : Fml), φ.IsTautology →
      ∀ (defs : List (ℕ × Fml)) (L : List Fml), IsEFProof defs L φ →
        ∃ L' : List Fml, IsFregeProof L' φ ∧
          proofSize L' ≤ C * (efSize defs L + 2) ^ k := by
  sorry

end OMA.S_frege_vs_ef
