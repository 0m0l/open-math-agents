import Mathlib.Computability.Partrec
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Prime.Defs

/-!
# Decidability of the ordered additive group of ℤ[1/p] with an exponentiation graph

Source: https://mathoverflow.net/questions/106551
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

The structure has domain ℤ[1/p], the usual order and addition, constants 0 and 1,
a predicate for ℤ, and the graph of the map from ℤ into ℤ[1/p] sending n to p^n.
The graph expresses the partially defined function in a one-sorted language.
The codes below use pairing and distinct constructor tags to encode first-order syntax.
-/

namespace OMA.S_mo_106551

/-- Terms in the language of ordered addition with two constants. -/
inductive Term (n : ℕ) where
  | var (i : Fin n)
  | zero
  | one
  | add (x y : Term n)

/-- A Gödel code for a term with variables indexed by `Fin n`. -/
def Term.code {n : ℕ} : Term n → ℕ
  | .var i => Nat.pair 0 i.val
  | .zero => Nat.pair 1 0
  | .one => Nat.pair 2 0
  | .add x y => Nat.pair 3 (Nat.pair x.code y.code)

/-- Evaluation in the ambient rationals with the usual addition. -/
def Term.eval {n : ℕ} (v : Fin n → ℚ) : Term n → ℚ
  | .var i => v i
  | .zero => 0
  | .one => 1
  | .add x y => x.eval v + y.eval v

/-- Formulas with `n` variables in scope. Negation, conjunction and universal
quantification suffice for the usual first-order connectives. -/
inductive Formula : ℕ → Type where
  | eq {n : ℕ} (x y : Term n) : Formula n
  | lt {n : ℕ} (x y : Term n) : Formula n
  | isInteger {n : ℕ} (x : Term n) : Formula n
  | powerGraph {n : ℕ} (x y : Term n) : Formula n
  | neg {n : ℕ} (φ : Formula n) : Formula n
  | conj {n : ℕ} (φ ψ : Formula n) : Formula n
  | all {n : ℕ} (φ : Formula (n + 1)) : Formula n

/-- A Gödel code for a formula. -/
def Formula.code {n : ℕ} : Formula n → ℕ
  | .eq x y => Nat.pair 0 (Nat.pair x.code y.code)
  | .lt x y => Nat.pair 1 (Nat.pair x.code y.code)
  | .isInteger x => Nat.pair 2 x.code
  | .powerGraph x y => Nat.pair 3 (Nat.pair x.code y.code)
  | .neg φ => Nat.pair 4 φ.code
  | .conj φ ψ => Nat.pair 5 (Nat.pair φ.code ψ.code)
  | .all φ => Nat.pair 6 φ.code

/-- Membership in the additive subgroup obtained by inverting `p`. -/
def InLocalization (p : ℕ) (x : ℚ) : Prop :=
  ∃ (a : ℤ) (k : ℕ), x = (a : ℚ) / (p : ℚ) ^ k

/-- Satisfaction in the indicated expansion of the ordered additive group. -/
def Formula.realize (p : ℕ) : {n : ℕ} → Formula n → (Fin n → ℚ) → Prop
  | _, .eq x y, v => x.eval v = y.eval v
  | _, .lt x y, v => x.eval v < y.eval v
  | _, .isInteger x, v => ∃ a : ℤ, x.eval v = (a : ℚ)
  | _, .powerGraph x y, v =>
      ∃ a : ℤ, x.eval v = (a : ℚ) ∧ y.eval v = (p : ℚ) ^ a
  | _, .neg φ, v => ¬ φ.realize p v
  | _, .conj φ ψ, v => φ.realize p v ∧ ψ.realize p v
  | _, .all φ, v => ∀ x : ℚ, InLocalization p x → φ.realize p (Fin.snoc v x)

theorem main :
    ∀ p : ℕ, p.Prime →
      ∃ decideTruth : ℕ → Bool, Computable decideTruth ∧
        ∀ φ : Formula 0, decideTruth φ.code = true ↔ φ.realize p Fin.elim0 := by
  sorry

end OMA.S_mo_106551
