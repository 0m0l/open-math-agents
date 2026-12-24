import Mathlib

/-!
# Does negative regression imply negative association for binary random variables?

Source: https://tidsskrift.dk/brics/article/download/20006/17639/ (D. Dubhashi and D. Ranjan,
Balls and Bins: A Study in Negative Dependence, BRICS RS-96-25, 1996: Section 5, Unresolved
Issues, first item), in its case of {0,1}-valued variables as posed on
https://lefttosolve.com/p/dubhashi-ranjan-negative-regression-implies-na-binary

The source, Section 5: We conjecture that negative regression implies negative association.
Its definitions, for a vector `X = (X_1, …, X_n)` of random variables:
* Definition 1 (negative association, (−A)): for every two disjoint index sets `I, J ⊆ [n]`,
  `E[f(X_i, i ∈ I) g(X_j, j ∈ J)] ≤ E[f(X_i, i ∈ I)] E[g(X_j, j ∈ J)]` for all functions
  `f : ℝ^|I| → ℝ` and `g : ℝ^|J| → ℝ` that are both non-decreasing or both non-increasing.
* Definition 21 (negative regression, (−R)): `E[f(X_i, i ∈ I) | X_j = t_j, j ∈ J]` is
  non-increasing in each `t_j`, `j ∈ J`, for any disjoint `I, J ⊆ [n]` and any non-decreasing
  function `f`. A conditional probability `Pr[E | E']` tacitly assumes that `E'` has non-zero
  probability (Section 1.1).

The problem for binary variables, as the page states it: binary random variables
`X_1, …, X_n` are negatively associated (NA) if `E[f(X) g(X)] ≤ E[f(X)] E[g(X)]` for all
nondecreasing `f, g : {0,1}^n → ℝ` such that `f` depends only on the coordinates in some
`S ⊆ [n]` and `g` only on those in `[n] ∖ S`. They satisfy negative regression (NR) if for all
disjoint `I, J ⊆ [n]`, every nondecreasing `f : {0,1}^I → ℝ`, and all `a ≤ b` in `{0,1}^J`
(coordinatewise) with `P(X_J = a), P(X_J = b) > 0`, `E[f(X_I) | X_J = a] ≥ E[f(X_I) | X_J = b]`.
Question: does negative regression imply negative association for {0,1}-valued variables?

Conventions:
- The yes/no question is stated in the direction the source conjectures: for every `n : ℕ`,
  every law on `{0,1}^n` with NR has NA (`n = 0` is a trivially true case).
- NA and NR depend only on the joint law of `X`, so `X` is replaced by its law: a weight
  `w : (Fin n → Bool) → ℝ` with `w ≥ 0` and `∑ w = 1`; every such law is allowed, zeros
  included. Coordinates are `Fin n` (the indices `0, …, n-1` for `[n]`), and `false`, `true`
  stand for `0`, `1`.
- `E[F(X)]` is the finite sum `∑ x, w x * F x`. `P(X_J = a)` is the total weight of the points
  `x` with `x_J = a`, and `E[F(X) | X_J = a]` is the ratio of `∑ w x * F x` over those points to
  `P(X_J = a)`; it is only compared when both conditioning events have positive probability.
- `X_I` is `Finset.restrict I x`, the restriction of `x` to the coordinates in `I`; a function
  `f : {0,1}^I → ℝ` is a function on `I → Bool` (the finset `I` coerced to a type).
- Nondecreasing is Mathlib's `Monotone` for the coordinatewise (Pi) order on `Fin n → Bool`
  or on `I → Bool`, with `false < true`; `a ≤ b` in `{0,1}^J` is the same order on `J → Bool`.
- NA is stated in the page's form (a set `S` and its complement, nondecreasing functions only).
  For {0,1}-valued variables it is equivalent to the source's Definition 1: a nondecreasing
  function on `{0,1}^I` extends to one on `ℝ^I`, the both non-increasing case follows by
  replacing `f, g` by `-f, -g`, and for disjoint `I, J` one may take `S = I`.
- NR is stated in the page's form, which is also that of Garbe and Vondrák (arXiv:1804.10084):
  the inequality is required for every pair `a ≤ b` in `{0,1}^J` whose two events have positive
  probability. This reads the source's non-increasing in each `t_j` as monotonicity in the
  coordinatewise order, as the source itself does in its proof of Theorem 37 (for any fixed
  `t_j ≤ t'_j`, `j ∈ J`); when every point of `{0,1}^n` has positive weight the readings agree.

Not stated here: the source's conjecture for general discrete (non-negative integer valued)
variables, which Su and Hu (arXiv:2609.23313) refute by a strictly positive law on `{0,1,2}^4`;
the page asks only the binary case, which is the statement below.

Credit: @cenyejinxi
-/

namespace OMA.S_dubhashi_ranjan_negative_regression_implies_na_binary

/-- `E[F(X)]` for a random vector `X` in `{0,1}^n` with law `w`. -/
noncomputable def expect {n : ℕ} (w : (Fin n → Bool) → ℝ) (F : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ x, w x * F x

/-- `P(X_J = a)`: the total weight of the points `x` with `x_j = a_j` for every `j ∈ J`. -/
noncomputable def probEq {n : ℕ} (w : (Fin n → Bool) → ℝ) (J : Finset (Fin n))
    (a : J → Bool) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => J.restrict x = a), w x

/-- `E[F(X) | X_J = a]`, the ratio `E[F(X); X_J = a] / P(X_J = a)` (only used when
`P(X_J = a) > 0`). -/
noncomputable def condExpect {n : ℕ} (w : (Fin n → Bool) → ℝ) (F : (Fin n → Bool) → ℝ)
    (J : Finset (Fin n)) (a : J → Bool) : ℝ :=
  (∑ x ∈ Finset.univ.filter (fun x => J.restrict x = a), w x * F x) / probEq w J a

/-- Negative association (NA), as on the page: `E[f g] ≤ E[f] E[g]` for all nondecreasing
`f, g : {0,1}^n → ℝ` such that `f` depends only on the coordinates in some `S` and `g` only on
those outside `S`. -/
def NegativelyAssociated {n : ℕ} (w : (Fin n → Bool) → ℝ) : Prop :=
  ∀ (S : Finset (Fin n)) (f g : (Fin n → Bool) → ℝ), Monotone f → Monotone g →
    (∀ x y : Fin n → Bool, (∀ i ∈ S, x i = y i) → f x = f y) →
    (∀ x y : Fin n → Bool, (∀ i ∉ S, x i = y i) → g x = g y) →
    expect w (fun x => f x * g x) ≤ expect w f * expect w g

/-- Negative regression (NR), as on the page: for disjoint `I, J`, nondecreasing
`f : {0,1}^I → ℝ` and `a ≤ b` in `{0,1}^J` with `P(X_J = a), P(X_J = b) > 0`,
`E[f(X_I) | X_J = a] ≥ E[f(X_I) | X_J = b]`. -/
def NegativeRegression {n : ℕ} (w : (Fin n → Bool) → ℝ) : Prop :=
  ∀ (I J : Finset (Fin n)), Disjoint I J → ∀ f : (I → Bool) → ℝ, Monotone f →
    ∀ a b : J → Bool, a ≤ b → 0 < probEq w J a → 0 < probEq w J b →
      condExpect w (fun x => f (I.restrict x)) J b ≤
        condExpect w (fun x => f (I.restrict x)) J a

/-- The Dubhashi–Ranjan conjecture for {0,1}-valued variables: negative regression implies
negative association. -/
theorem main : ∀ (n : ℕ) (w : (Fin n → Bool) → ℝ), (∀ x, 0 ≤ w x) → ∑ x, w x = 1 →
    NegativeRegression w → NegativelyAssociated w := by
  sorry

end OMA.S_dubhashi_ranjan_negative_regression_implies_na_binary
