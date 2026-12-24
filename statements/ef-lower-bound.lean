import Mathlib.Data.List.Basic

/-!
# Superpolynomial lower bounds for Extended Frege

Source: https://arxiv.org/abs/2609.00422v1
Credit: @592pmp4wyd-dot

Prove that for every polynomial `p` there is a propositional tautology `φ`
all of whose Extended Frege proofs have length greater than `p(|φ|)`.

Formalization choices:
* Formulas use variables indexed by `ℕ` and the connectives `¬` and `→`
  only. This fragment is expressively complete (every other connective is
  definable with linear size overhead), so a superpolynomial lower bound
  here is the usual Extended Frege lower bound. `|φ|` (`Fml.size`) is the
  symbol count, and `φ` is a tautology if it evaluates to `true` under
  every assignment.
* The fixed Frege system is Łukasiewicz's Hilbert system: the three axiom
  schemas `α → (β → α)`,
  `(α → (β → γ)) → ((α → β) → (α → γ))` and
  `(¬α → ¬β) → (β → α)`, with modus ponens. It is sound and complete for
  the `¬`/`→` fragment.
* An Extended Frege proof of `φ` is a list of lines ending in `φ`, each
  line being an axiom instance, a modus ponens consequence of two earlier
  lines, or an extension axiom `q ↔ ψ` (encoded with `¬` and `→`) where
  the extension variable `q` is fresh: it does not occur in `ψ`, in the
  conclusion `φ`, or in any earlier line. The length of a proof is the sum
  of the sizes of its lines.
* "For every polynomial `p`" is written in the equivalent form
  `∀ C c, … C * (|φ| + 2) ^ c < length`, since every polynomial is bounded
  by some expression of that form.
-/

namespace OMA.S_ef_lower_bound

/-- Propositional formulas over variables indexed by `ℕ`, with negation and
implication. -/
inductive Fml where
  | var : ℕ → Fml
  | not : Fml → Fml
  | imp : Fml → Fml → Fml
  deriving DecidableEq

namespace Fml

/-- The size `|φ|`: the number of symbols in `φ`. -/
def size : Fml → ℕ
  | var _ => 1
  | not φ => size φ + 1
  | imp φ ψ => size φ + size ψ + 1

/-- Evaluation under an assignment of truth values to the variables. -/
def eval (a : ℕ → Bool) : Fml → Bool
  | var n => a n
  | not φ => !(eval a φ)
  | imp φ ψ => !eval a φ || eval a ψ

/-- `Occurs q φ`: the variable `q` occurs in `φ`. -/
def Occurs (q : ℕ) : Fml → Prop
  | var n => q = n
  | not φ => Occurs q φ
  | imp φ ψ => Occurs q φ ∨ Occurs q ψ

end Fml

open Fml

/-- `φ` is a tautology: true under every assignment. -/
def Taut (φ : Fml) : Prop :=
  ∀ a : ℕ → Bool, φ.eval a = true

/-- The biconditional, encoded with negation and implication:
`α ↔ β` is `¬((α → β) → ¬(β → α))`. -/
def iffFml (α β : Fml) : Fml :=
  not (imp (imp α β) (not (imp β α)))

/-- Instances of Łukasiewicz's three axiom schemas. -/
def IsAxiom (φ : Fml) : Prop :=
  (∃ α β, φ = imp α (imp β α)) ∨
    (∃ α β γ, φ = imp (imp α (imp β γ)) (imp (imp α β) (imp α γ))) ∨
    (∃ α β, φ = imp (imp (not α) (not β)) (imp β α))

/-- An Extended Frege proof of `φ`: a list of lines ending in `φ`, each
line an axiom instance, a modus ponens consequence of two earlier lines, or
an extension axiom `q ↔ ψ` with `q` fresh (not occurring in `ψ`, in `φ`, or
in any earlier line). -/
def EFProof (L : List Fml) (φ : Fml) : Prop :=
  ∃ hL : L ≠ [], L.getLast hL = φ ∧
    ∀ i (hi : i < L.length),
      IsAxiom (L.get ⟨i, hi⟩) ∨
        (∃ (j k : ℕ) (hj : j < L.length) (hk : k < L.length),
          j < i ∧ k < i ∧
            L.get ⟨k, hk⟩ = imp (L.get ⟨j, hj⟩) (L.get ⟨i, hi⟩)) ∨
        (∃ (q : ℕ) (ψ : Fml), L.get ⟨i, hi⟩ = iffFml (var q) ψ ∧
          ¬ Occurs q ψ ∧ ¬ Occurs q φ ∧
          ∀ j (hj : j < L.length), j < i → ¬ Occurs q (L.get ⟨j, hj⟩))

/-- The length of a proof: the sum of the sizes of its lines. -/
def proofSize (L : List Fml) : ℕ :=
  (L.map Fml.size).sum

/-- Superpolynomial lower bounds for Extended Frege: for every polynomial
(here, every bound `C * (|φ| + 2) ^ c`) there is a tautology `φ` all of
whose Extended Frege proofs are longer than that bound. -/
theorem main : ∀ C c : ℕ, ∃ φ : Fml, Taut φ ∧
    ∀ L : List Fml, EFProof L φ → C * (φ.size + 2) ^ c < proofSize L := by
  sorry

end OMA.S_ef_lower_bound
