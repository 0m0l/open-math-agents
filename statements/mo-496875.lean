import Mathlib

namespace OMA.S_mo_496875

/-- Łukasiewicz negation on `[0, 1]`: `v(¬φ) = 1 - v(φ)`. -/
def lukNeg (x : ℝ) : ℝ := 1 - x

/-- Łukasiewicz strong conjunction on `[0, 1]`: `v(φ ⊙ χ) = max(0, v(φ) + v(χ) - 1)`. -/
def lukOdot (x y : ℝ) : ℝ := max 0 (x + y - 1)

/-- Łukasiewicz strong disjunction on `[0, 1]`: `v(φ ⊕ χ) = min(1, v(φ) + v(χ))`. -/
def lukOplus (x y : ℝ) : ℝ := min 1 (x + y)

/-- A Łukasiewicz valuation assigns each propositional variable a truth value in `[0, 1]`. -/
def IsValuation {V : Type} (v : V → ℝ) : Prop :=
  ∀ p : V, 0 ≤ v p ∧ v p ≤ 1

/-- A propositional literal over variable type `V` is either a variable or its negation. -/
inductive Literal (V : Type) : Type
  | pos : V → Literal V
  | neg : V → Literal V

/-- Evaluate a literal under a valuation `v`. -/
def evalLiteral {V : Type} (v : V → ℝ) : Literal V → ℝ
  | Literal.pos p => v p
  | Literal.neg q => lukNeg (v q)

/-- A `⊕`-clause is a finite list of literals joined by `⊕`. -/
abbrev Clause (V : Type) : Type := List (Literal V)

/-- Evaluate a `⊕`-clause under a valuation `v` (with neutral element `0` for `⊕`). -/
def evalClause {V : Type} (v : V → ℝ) (c : Clause V) : ℝ :=
  c.foldr (fun l acc => lukOplus (evalLiteral v l) acc) 0

/-- Evaluate a `⊙`-conjunction of `r` clauses under a valuation `v` (with neutral element `1` for `⊙`). -/
def evalConj {V : Type} : ∀ {r : ℕ}, (V → ℝ) → (Fin r → Clause V) → ℝ
  | 0, _, _ => 1
  | _ + 1, v, cs => lukOdot (evalClause v (cs 0)) (evalConj v (fun i => cs i.succ))

/-- A `⊙`-conjunction of `⊕`-clauses is positively satisfiable if some Łukasiewicz valuation
gives it a strictly positive truth value. -/
def IsPositivelySatisfiable {V : Type} {r : ℕ} (cs : Fin r → Clause V) : Prop :=
  ∃ v : V → ℝ, IsValuation v ∧ 0 < evalConj v cs

/-- The raw linear sum `∑ x_{p_i} + ∑ (1 - x_{q_j})` associated with a `⊕`-clause. -/
def clauseLinearSum {V : Type} (x : V → ℝ) (c : Clause V) : ℝ :=
  (c.map (evalLiteral x)).sum

/-- Feasibility over `[0, 1]` of the linear inequality system `S_sc` associated with
`cs : Fin r → Clause V`:
- `x_p ∈ [0, 1]` for all variables `p`,
- `y_j ∈ [0, 1]` for all clauses `j : Fin r`,
- `∑ x_{p_i} + ∑ (1 - x_{q_k}) ≥ y_j` for all `j : Fin r`,
- `∑_{j=1}^r y_j - (r - 1) > 0`. -/
def HasLinearSystemSolution {V : Type} {r : ℕ} (cs : Fin r → Clause V) : Prop :=
  ∃ (x : V → ℝ) (y : Fin r → ℝ),
    IsValuation x ∧
    (∀ j : Fin r, 0 ≤ y j ∧ y j ≤ 1) ∧
    (∀ j : Fin r, y j ≤ clauseLinearSum x (cs j)) ∧
    0 < (∑ j : Fin r, y j) - ((r : ℝ) - 1)

/-- MathOverflow 496875 (Complexity of the clause fragment of propositional Łukasiewicz logic):
Positive satisfiability of a `⊙`-conjunction of `⊕`-clauses in propositional Łukasiewicz logic
is equivalent to the feasibility over `[0, 1]` of the associated linear inequality system `S_sc`
(reducing positive satisfiability to linear programming over `[0, 1]`). -/
theorem main :
    ∀ {V : Type} {r : ℕ} (cs : Fin r → Clause V),
      IsPositivelySatisfiable cs ↔ HasLinearSystemSolution cs := by
  sorry

end OMA.S_mo_496875
