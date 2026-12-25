import Mathlib

/-!
# Is QBF evaluation fixed-parameter tractable in clause-covering backdoors into d-IHSB+?

Source: https://arxiv.org/abs/2605.12073
Credit: @nlhoahiep

Question, as the problem states it: "For every fixed integer d ≥ 3 (starting with d = 3), is
evaluation of prenex QBF(CNF) formulas fixed-parameter tractable in the parameter k_d(Φ), the size
of a minimum clause-covering backdoor into d-IHSB₊? That is, is there a computable
f_d : ℕ₀ → ℕ₀, a constant c_d ≥ 1, and a deterministic algorithm deciding the truth of any such Φ
in time f_d(k_d(Φ)) · ‖Φ‖^{c_d}?"

Conventions, as the problem gives them:
* A literal is a variable index with a sign (`ℕ × Bool`, `true` for positive); a clause is a list of
  literals and a CNF a list of clauses. A prenex QBF is a list of quantifiers
  `Q : List Bool` (`true` for `∃`) for the variables `0, …, n−1`, and a CNF `φ`.
* Truth is the recursive semantics the problem states: `assign φ i b` deletes the clauses satisfied
  by `xᵢ = b` and the falsified literals; with no quantifiers left, the formula is true exactly when
  the empty clause does not occur. `Holds` implements this on the quantifier list.
* `d-IHSB₊` is the class the problem gives: every clause is a purely positive clause on `r` distinct
  variables with `1 ≤ r ≤ d`, or a negative unit, or a binary implication `{¬y₁, y₂}` with
  `y₁ ≠ y₂`.
* A clause-covering backdoor into the class is the variable set of a set of clauses whose removal
  puts `φ` in the class; since `d-IHSB₊` is closed under clause deletion, the minimum one is the set
  of variables of the clauses that are not in the class, so `kd` is its size, as the problem says.
* `‖Φ‖ = n + ∑_{c ∈ φ} (1 + |c|)`. The input is the bit string `encode x`: the quantifiers, then
  the clauses with literals in binary of a fixed width, so its length is polynomial in `‖Φ‖` and at
  least `‖Φ‖`. The algorithm is a Mathlib `FinTM2` run with `TM2OutputsInTime`, so the step bound
  `f_d(k) · ‖Φ‖^{c_d}` is explicit; `f_d` is computable.

`main` states the positive answer for every `d ≥ 3`. Its negation is the negative answer.
-/

namespace OMA.S_qbf_clause_covering_backdoor_bounded_arity_ihsb_fpt

open Turing

/-- A literal: a variable index and a sign (`true` positive). -/
abbrev Lit := ℕ × Bool

/-- A clause. -/
abbrev Clause := List Lit

/-- A CNF formula. -/
abbrev CNF := List Clause

/-- Set `xᵢ := b`: delete the satisfied clauses and the falsified literals. -/
def assign (φ : CNF) (i : ℕ) (b : Bool) : CNF :=
  (φ.filter fun c => !(c.any fun l => decide (l.1 = i) && decide (l.2 = b))).map
    fun c => c.filter fun l => decide (l.1 ≠ i)

/-- The truth of the prenex formula with quantifiers `Q` (`true` for `∃`) over the variables
`0, 1, …`, in the order the list gives them. -/
def Holds : List Bool → CNF → ℕ → Prop
  | [], φ, _ => [] ∉ φ
  | q :: Q, φ, i =>
    if q then Holds Q (assign φ i false) (i + 1) ∨ Holds Q (assign φ i true) (i + 1)
    else Holds Q (assign φ i false) (i + 1) ∧ Holds Q (assign φ i true) (i + 1)

/-- The clause is in `d-IHSB₊`: positive of arity at most `d`, a negative unit, or a binary
implication. -/
def InClass (d : ℕ) (c : Clause) : Prop :=
  ((∀ l ∈ c, l.2 = true) ∧ 1 ≤ c.length ∧ c.length ≤ d ∧ (c.map Prod.fst).Nodup) ∨
    (∃ y, c = [(y, false)]) ∨
    (∃ y₁ y₂, y₁ ≠ y₂ ∧ c = [(y₁, false), (y₂, true)])

open Classical in
/-- The minimum clause-covering backdoor into `d-IHSB₊`: the variables of the clauses outside the
class. -/
noncomputable def backdoor (d : ℕ) (φ : CNF) : Finset ℕ :=
  ((φ.filter fun c => decide (¬ InClass d c)).flatMap fun c => c.map Prod.fst).toFinset

/-- The parameter `k_d(Φ)`. -/
noncomputable def kd (d : ℕ) (φ : CNF) : ℕ := (backdoor d φ).card

/-- `‖Φ‖ = n + ∑_{c ∈ φ} (1 + |c|)`. -/
def size (Q : List Bool) (φ : CNF) : ℕ := Q.length + (φ.map fun c => 1 + c.length).sum

/-- `j` in `w` bits, least significant first. -/
def bitsOfNat (w j : ℕ) : List Bool := (List.range w).map fun i => j.testBit i

/-- The bit encoding of a formula: the quantifiers, then the clauses, each literal in `w` bits and
a sign. -/
def encode (x : List Bool × CNF) : List Bool :=
  let w := x.1.length + 1
  x.1 ++ [false] ++
    (x.2.map fun c => List.replicate c.length true ++ [false] ++
      (c.map fun l => bitsOfNat w l.1 ++ [l.2]).flatten).flatten

/-- The machine accepts the encoded formula within `t` steps, i.e. outputs `[true]`. -/
def AnswersIn (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool) (e' : M.Γ M.k₁ ≃ Bool) (x : List Bool × CNF)
    (t : ℕ) (b : Bool) : Prop :=
  Nonempty (TM2OutputsInTime M ((encode x).map e.invFun) (some ([b].map e'.invFun)) t)

/-- QBF evaluation is fixed-parameter tractable in the clause-covering backdoor into `d-IHSB₊`. -/
theorem main : ∀ d : ℕ, 3 ≤ d →
    ∃ (f : ℕ → ℕ) (c : ℕ) (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool) (e' : M.Γ M.k₁ ≃ Bool),
      Computable f ∧ 1 ≤ c ∧ (∀ k, Finite (M.Γ k)) ∧
      ∀ x : List Bool × CNF, (∀ cl ∈ x.2, ∀ l ∈ cl, l.1 < x.1.length) →
        ∃ b : Bool, AnswersIn M e e' x (f (kd d x.2) * size x.1 x.2 ^ c) b ∧
          (b = true ↔ Holds x.1 x.2 0) := by
  sorry

end OMA.S_qbf_clause_covering_backdoor_bounded_arity_ihsb_fpt
