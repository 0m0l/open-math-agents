import Mathlib

/-!
# Is deterministic query complexity at most quadratic in polynomial degree?

Source: N. Nisan and M. Szegedy, On the degree of Boolean functions as real polynomials,
Comput. Complexity 4 (1994); G. Midrijānis, Exact quantum query complexity for total Boolean
functions, arXiv:quant-ph/0403168 (`D(f) ≤ bs(f) · deg(f)`); M. Göös, T. Pitassi and T. Watson,
Deterministic communication vs. partition number, FOCS 2015 (pointer functions,
`D = Ω̃(deg²)`).
Problem: https://lefttosolve.com/cs/p/decision-tree-vs-degree
Credit: @nlhoahiep

For a Boolean function `f : {0,1}ⁿ → {0,1}`, let `D(f)` be the least depth of a decision tree
computing `f` and `deg(f)` the degree of the unique multilinear real polynomial equal to `f` on
`{0,1}ⁿ`. It is known that `D(f) ≤ C · deg(f)³`. Is there a constant `C` with
`D(f) ≤ C · deg(f)²` for every `n` and every `f`?

Conventions:
* A decision tree on `n` variables is a leaf with an answer, or a query of a variable `x i` with
  a subtree for `x i = false` and one for `x i = true`; its depth is the longest query path.
* A multilinear real polynomial is a coefficient function `c : Finset (Fin n) → ℝ`; its value at
  `x` is `∑ S, c S · ∏ i ∈ S, x i` (with `x i ∈ {0, 1}`); it has degree at most `d` when `c S = 0`
  whenever `|S| > d`. Since the representation of `f` is unique, `deg f ≤ d` means that some such
  polynomial of degree at most `d` equals `f` on `{0,1}ⁿ`.
* `main` states the quadratic bound. Its negation (functions with `D(f) / deg(f)²` unbounded)
  answers the question too.
-/

namespace OMA.S_decision_tree_vs_degree

/-- Decision trees on `n` Boolean variables. -/
inductive DTree (n : ℕ)
  | leaf (b : Bool)
  | query (i : Fin n) (ifFalse ifTrue : DTree n)

/-- The value of the tree at `x`. -/
def DTree.eval {n : ℕ} (x : Fin n → Bool) : DTree n → Bool
  | .leaf b => b
  | .query i t₀ t₁ => if x i then t₁.eval x else t₀.eval x

/-- The depth: the largest number of queries on a path. -/
def DTree.depth {n : ℕ} : DTree n → ℕ
  | .leaf _ => 0
  | .query _ t₀ t₁ => max t₀.depth t₁.depth + 1

/-- The value at `x` of the multilinear polynomial with coefficients `c`. -/
def polyEval {n : ℕ} (c : Finset (Fin n) → ℝ) (x : Fin n → Bool) : ℝ :=
  ∑ S : Finset (Fin n), c S * ∏ i ∈ S, (if x i then (1 : ℝ) else 0)

/-- `deg f ≤ d`: a multilinear real polynomial of degree at most `d` equals `f` on `{0,1}ⁿ`. -/
def DegLE {n : ℕ} (f : (Fin n → Bool) → Bool) (d : ℕ) : Prop :=
  ∃ c : Finset (Fin n) → ℝ, (∀ S, d < S.card → c S = 0) ∧
    ∀ x, polyEval c x = if f x then 1 else 0

/-- Some constant `C` bounds the decision-tree depth by `C · deg(f)²`, for every Boolean function.
(A proof of the negation answers the question too.) -/
theorem main : ∃ C : ℕ, ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (d : ℕ), DegLE f d →
    ∃ T : DTree n, (∀ x, T.eval x = f x) ∧ T.depth ≤ C * d ^ 2 := by
  sorry

end OMA.S_decision_tree_vs_degree
