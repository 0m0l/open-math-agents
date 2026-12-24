import Mathlib

/-!
# Maximum number of relevant variables in a degree-d Boolean function

Source: https://github.com/teorth/optimizationproblems/blob/main/constants/44a.md (Description of constant C_44; answer from [BIMX2026], Theorem 1, as recorded on that page)

Let f : {0,1}^n → {0,1} be a Boolean function, and let deg(f) denote the degree of the unique
multilinear polynomial over ℝ that agrees with f on {0,1}^n. A variable x_i is relevant if f depends
on it (equivalently: x_i appears in some monomial with nonzero coefficient in the multilinear
representation of f). For integers 1 ≤ d ≤ n, R_{d,n} is the maximum possible number of relevant
variables among Boolean functions f : {0,1}^n → {0,1} of degree at most d. Let
R_d := sup_{n ≥ d} R_{d,n}, and C_44 := sup_{d ≥ 1} R_d / 2^d. (Equivalently, C_44 is the smallest
constant C such that every Boolean function f has at most C 2^deg(f) relevant variables.)

The problem (as posed on Left to Solve) asks to determine the exact constant C_44 and the exact
values of R_d for d ≥ 5, in particular whether R_d = 3 * 2^(d-1) - 2 for all d ≥ 2, which would give
C_44 = 3/2. The source page records the answer of [BIMX2026] (F. Barthe, P. Ivanisvili,
A. Malliaris, X. Xie, The maximal number of relevant variables of a Boolean function, unrefereed
preprint, 3 December 2026, https://paatai.github.io/papers/maximal-relevant-variables.pdf):
R_d = 2 R_{d-1} + 2 for every d ≥ 2, hence R_d = 3 * 2^(d-1) - 2 for every d ≥ 1, and C_44 = 3/2
(a supremum that is not attained).
`main` states that answer: the formula for R_d for every d ≥ 1, together with C_44 = 3/2.

Conventions:
- {0,1}^n is `Fin n → Bool` (variables x_0, ..., x_(n-1) indexed by `Fin n`; `true` is 1 and `false`
  is 0), and a Boolean function is a map `(Fin n → Bool) → Bool`. A point x is sent to the point
  `toPoint x` of ℝ^n with coordinates 1 or 0, and the value f x is read in ℝ as 1 or 0.
- `DegreeAtMost f d` is deg(f) ≤ d: some `p : MvPolynomial (Fin n) ℝ` that is multilinear
  (`p ∈ MvPolynomial.restrictDegree (Fin n) ℝ 1`, every exponent at most 1) with
  `p.totalDegree ≤ d` agrees with f at every point of {0,1}^n. The multilinear polynomial agreeing
  with f exists and is unique, so this says exactly that its degree deg(f) is at most d.
- x_i is relevant if f depends on it: flipping coordinate i changes the value of f at some point,
  `f (Function.update x i (!(x i))) ≠ f x` for some x.
- R_{d,n} (`maxRelevantOn d n`) and R_d (`maxRelevant d`) are suprema in ℕ∞, and C_44 (`C44`) is a
  supremum in ℝ≥0∞ (`ENNReal`, with the cast `ENat.toENNReal`), so no junk value arises: an
  unbounded R_d would be ⊤ and would make C44 = ⊤. R_{d,n} is a supremum over the finitely many
  Boolean functions on n variables of degree at most d (a nonempty family: constants have degree 0),
  so it is the maximum of the source.
- n ranges over n ≥ d in R_d and d over d ≥ 1 in C_44, as in the source. The formula is stated for
  every d ≥ 1, as on the source page (the problem text on Left to Solve asks about d ≥ 2; for d = 1
  the formula reads R_1 = 1).
- In `3 * 2 ^ (d - 1) - 2` (natural numbers), d ≥ 1, so d - 1 is exact and 3 * 2^(d-1) ≥ 3: the
  subtraction does not truncate.

Not stated here: the recurrence R_d = 2 R_{d-1} + 2 of [BIMX2026] (it follows from the formula),
the equivalent description of C_44 as the smallest admissible constant C, and the bounds for
monotone Boolean functions mentioned on the source page.

Credit: @cenyejinxi
-/

namespace OMA.S_relevant_variables_bounded_degree_boolean_functions

/-- A Boolean function f : {0,1}^n → {0,1}, with {0,1} as `Bool` (`true` is 1, `false` is 0). -/
abbrev BooleanFunction (n : ℕ) : Type := (Fin n → Bool) → Bool

/-- The point of ℝ^n with coordinates in {0,1} given by `x : Fin n → Bool`. -/
def toPoint {n : ℕ} (x : Fin n → Bool) : Fin n → ℝ := fun i => if x i then 1 else 0

/-- deg(f) ≤ d: a multilinear real polynomial (every exponent at most 1) of total degree at most
`d` agrees with `f` on {0,1}^n. As that multilinear polynomial is unique, this says that its
degree deg(f) is at most `d`. -/
def DegreeAtMost {n : ℕ} (f : BooleanFunction n) (d : ℕ) : Prop :=
  ∃ p : MvPolynomial (Fin n) ℝ, p ∈ MvPolynomial.restrictDegree (Fin n) ℝ 1 ∧
    p.totalDegree ≤ d ∧
    ∀ x : Fin n → Bool, MvPolynomial.eval (toPoint x) p = if f x then 1 else 0

/-- The relevant variables of `f`: the indices `i` such that `f` depends on x_i, that is, flipping
the `i`-th coordinate changes the value of `f` at some point of {0,1}^n. -/
def relevantVars {n : ℕ} (f : BooleanFunction n) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ x : Fin n → Bool, f (Function.update x i (!(x i))) ≠ f x

/-- R_{d,n}: the maximum number of relevant variables of a Boolean function on `n` variables
of degree at most `d`. -/
noncomputable def maxRelevantOn (d n : ℕ) : ℕ∞ :=
  ⨆ (f : BooleanFunction n) (_ : DegreeAtMost f d), ((relevantVars f).card : ℕ∞)

/-- R_d = sup over n ≥ d of R_{d,n}. -/
noncomputable def maxRelevant (d : ℕ) : ℕ∞ :=
  ⨆ (n : ℕ) (_ : d ≤ n), maxRelevantOn d n

/-- C_44 = sup over d ≥ 1 of R_d / 2^d, in ℝ≥0∞. -/
noncomputable def C44 : ENNReal :=
  ⨆ (d : ℕ) (_ : 1 ≤ d), (maxRelevant d : ENNReal) / 2 ^ d

theorem main :
    (∀ d : ℕ, 1 ≤ d → maxRelevant d = ((3 * 2 ^ (d - 1) - 2 : ℕ) : ℕ∞)) ∧ C44 = 3 / 2 := by
  sorry

end OMA.S_relevant_variables_bounded_degree_boolean_functions
