import Mathlib

/-!
# Solving Mixed-Integer Non-Linear Optimization Problem

Source: https://mathoverflow.net/questions/321637
Credit: @pankajarm

What is stated: the question asks how to solve the program
  minimize x_1 + ... + x_n over x_i ≥ 0 and π_i in {0, 1}
  subject to (sum over i of π_i (q / (d + d exp(a b - a s_i x_i)) - c)) ≥ t and x_1 + ... + x_n ≤ l,
with q, d, a, b, c, t, l > 0 and s_1 > s_2 > ... > s_n > 0, both with the binary variables and with them
removed. The page has no answer; the answer recorded here is an exact reduction of the program to finitely many
one-dimensional root-finding problems. Write lev_i = 1 / (1 + exp(a b - a s_i x_i)) for the sigmoid level of
item i (`level` below). `main` says: whenever the program is feasible it has a global minimizer of the following
shape (`Profile`), for some integers r ≤ k ≤ n and some multiplier ν > 0:
* the chosen items (π_i = 1) are exactly the first k, i.e. the k largest s_i;
* the items with x_i > 0 are exactly the first r;
* every item with x_i > 0 satisfies the stationarity equation s_i lev_i (1 - lev_i) = ν;
* every item with x_i > 0 except possibly the last one (the r-th) sits at or beyond the inflection point,
  s_i x_i ≥ b (so lev_i ≥ 1/2);
* unless r = 0 (the minimizer is x = 0), the first constraint holds with equality.
With the binary variables removed (all items chosen) the same holds with k = n: this is the second conjunct.
How this solves the problem: for i < r the two conditions force lev_i = (1 + sqrt(1 - 4 ν / s_i)) / 2, for the
last (r-th) item the level is one of the two roots (1 ± sqrt(1 - 4 ν / s_r)) / 2, and x_i = (b + log(lev_i / (1 - lev_i)) / a) / s_i.
So for each of the at most 2 (n + 1)^2 patterns (k, r, choice of root) the point x is a function of the single
real ν, the tight constraint is one scalar equation for ν, and the cheapest feasible candidate found this way
(together with x = 0 when that is feasible) is a global minimizer; if nothing is feasible, neither is the program.

Reading choices: indices run over Fin n (0-based), so the first k items are those of index less than k. A choice
of the binary variables is recorded as the finite set `sel` of the indices with π_i = 1, and the constraint sum
runs over `sel`; removing the binary variables is read as taking every π_i = 1, i.e. `sel = Finset.univ`. The
minimum is over all feasible pairs, so `main` asserts in particular that the minimum is attained. Strict
positivity of every parameter and strict monotonicity of s are assumed exactly as in the source.

Asks left out: a closed formula for ν (the scalar equation is transcendental); nothing else.
-/

namespace OMA.S_mo_321637

/-- The sigmoid level `1 / (1 + exp (a b - a y))` reached by an item whose scaled effort is `y = s_i x_i`. -/
noncomputable def level (a b y : ℝ) : ℝ := 1 / (1 + Real.exp (a * b - a * y))

/-- `x` together with the set `sel` of chosen items (those with `π_i = 1`) satisfies the constraints. -/
def Admissible (n : ℕ) (q d a b c t l : ℝ) (s : Fin n → ℝ) (sel : Finset (Fin n)) (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧
    t ≤ ∑ i ∈ sel, (q / (d + d * Real.exp (a * b - a * s i * x i)) - c) ∧
    ∑ i, x i ≤ l

/-- The first `k` items (the `k` largest values of `s`). -/
def firstItems (n k : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => (i : ℕ) < k)

/-- The shape of the minimizer: support equal to the first `r` items, common marginal value `ν` on the
support, and every supported item except possibly the last at or beyond the inflection point. -/
def Profile (n : ℕ) (a b : ℝ) (s : Fin n → ℝ) (x : Fin n → ℝ) (r : ℕ) (ν : ℝ) : Prop :=
  (∀ i : Fin n, 0 < x i ↔ (i : ℕ) < r) ∧
    (∀ i : Fin n, (i : ℕ) < r →
      s i * (level a b (s i * x i) * (1 - level a b (s i * x i))) = ν) ∧
    (∀ i : Fin n, (i : ℕ) + 1 < r → b ≤ s i * x i)

theorem main : ∀ (n : ℕ) (q d a b c t l : ℝ) (s : Fin n → ℝ),
    0 < q → 0 < d → 0 < a → 0 < b → 0 < c → 0 < t → 0 < l →
    StrictAnti s → (∀ i, 0 < s i) →
    ((∃ sel x, Admissible n q d a b c t l s sel x) →
      ∃ (k r : ℕ) (ν : ℝ) (x : Fin n → ℝ), r ≤ k ∧ k ≤ n ∧ 0 < ν ∧
        Admissible n q d a b c t l s (firstItems n k) x ∧
        (∀ sel' x', Admissible n q d a b c t l s sel' x' → ∑ i, x i ≤ ∑ i, x' i) ∧
        Profile n a b s x r ν ∧
        (r = 0 ∨
          ∑ i ∈ firstItems n k, (q / (d + d * Real.exp (a * b - a * s i * x i)) - c) = t)) ∧
    ((∃ x, Admissible n q d a b c t l s Finset.univ x) →
      ∃ (r : ℕ) (ν : ℝ) (x : Fin n → ℝ), r ≤ n ∧ 0 < ν ∧
        Admissible n q d a b c t l s Finset.univ x ∧
        (∀ x', Admissible n q d a b c t l s Finset.univ x' → ∑ i, x i ≤ ∑ i, x' i) ∧
        Profile n a b s x r ν ∧
        (r = 0 ∨ ∑ i, (q / (d + d * Real.exp (a * b - a * s i * x i)) - c) = t)) := by
  sorry

end OMA.S_mo_321637
