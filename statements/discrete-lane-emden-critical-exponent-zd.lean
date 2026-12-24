import Mathlib

/-!
# Is the existence set of the discrete Lane–Emden equation on ℤ^d upward closed?

Source: https://arxiv.org/abs/2612.03397 (Garay and Novoa: the exponent range left open after
Theorem 1.1, in the form of the question posed on the Left to Solve page
https://lefttosolve.com/p/discrete-lane-emden-critical-exponent-zd)

For an integer d ≥ 3, let e_1, …, e_d be the standard basis of ℤ^d, and define the discrete
Laplacian by
  (Δ u)(n) = ∑_{i=1}^{d} (u(n + e_i) + u(n - e_i) - 2 u(n)),  n ∈ ℤ^d.
A positive entire solution of the discrete Lane–Emden equation is a function u : ℤ^d → (0, ∞)
satisfying -(Δ u)(n) = u(n)^p for every n ∈ ℤ^d, for some exponent p > 1.
Let E_d = {p > 1 : there exists a positive entire solution of -Δ u = u^p}, and let
p_S = d/(d-2) and p_c = (d+2)/(d-2) be the Serrin and Sobolev exponents.
Question: is it true that for every d ≥ 3 the set E_d is upward closed, that is, p ∈ E_d and
q > p imply q ∈ E_d (so that E_d is an interval (p_*(d), ∞) or [p_*(d), ∞))?

Conventions:
- The source asks a yes/no question and conjectures neither answer; `main` states the
  affirmative proposition: for every d ≥ 3, p ∈ E_d and p < q imply q ∈ E_d.
- d is a natural number with 3 ≤ d; the exponents p and q are real numbers.
- ℤ^d is `Fin d → ℤ` with its pointwise addition and subtraction; the basis vector e_i is
  `Pi.single i 1`, indexed by i : Fin d (so i runs over 0, …, d-1 in place of 1, …, d).
- The discrete Laplacian is `discreteLaplacian`, exactly the source's formula (sum over the 2d
  lattice neighbours of u(y) - u(n), with no normalising factor).
- u : ℤ^d → (0, ∞) is a real function on all of ℤ^d with 0 < u n for every n.
- u(n)^p is the real power `u n ^ p` (Real.rpow); it is only taken at u n > 0, where it is the
  usual power, so no junk values of rpow enter.
- The condition p > 1 is part of the definition of E_d (`existenceSet`), as in the source.
- The parenthetical (E_d is an interval (p_*(d), ∞) or [p_*(d), ∞)) is the source's gloss on
  upward closedness and is not stated separately; p_S and p_c are named in the source but do not
  enter the question.

Not stated here: the known results recalled with the question (Theorem 1.1 of the paper:
nonexistence for 1 < p < p_S + δ_d and existence for p_c - ε_d ≤ p < p_c, with fast-decaying
solutions u(n) ≍ (1 + |n|)^(2-d)), which are background, not part of the question.

Credit: @cenyejinxi
-/

namespace OMA.S_discrete_lane_emden_critical_exponent_zd

/-- The discrete Laplacian on ℤ^d = `Fin d → ℤ`:
(Δ u)(n) = ∑ i, (u (n + e_i) + u (n - e_i) - 2 u n), where e_i = `Pi.single i 1`. -/
def discreteLaplacian (d : ℕ) (u : (Fin d → ℤ) → ℝ) (n : Fin d → ℤ) : ℝ :=
  ∑ i : Fin d, (u (n + (Pi.single i 1 : Fin d → ℤ)) + u (n - (Pi.single i 1 : Fin d → ℤ))
    - 2 * u n)

/-- `u` is a positive entire solution of the discrete Lane–Emden equation -Δ u = u^p on ℤ^d:
u is positive at every lattice point and -(Δ u)(n) = u(n)^p at every lattice point n. -/
def IsPositiveEntireSolution (d : ℕ) (p : ℝ) (u : (Fin d → ℤ) → ℝ) : Prop :=
  (∀ n, 0 < u n) ∧ ∀ n, -discreteLaplacian d u n = u n ^ p

/-- The existence set E_d: the exponents p > 1 for which -Δ u = u^p has a positive entire
solution on ℤ^d. -/
def existenceSet (d : ℕ) : Set ℝ :=
  {p | 1 < p ∧ ∃ u : (Fin d → ℤ) → ℝ, IsPositiveEntireSolution d p u}

/-- For every d ≥ 3 the existence set E_d is upward closed: p ∈ E_d and q > p imply q ∈ E_d. -/
theorem main :
    ∀ d : ℕ, 3 ≤ d → ∀ p q : ℝ, p ∈ existenceSet d → p < q → q ∈ existenceSet d := by
  sorry

end OMA.S_discrete_lane_emden_critical_exponent_zd
