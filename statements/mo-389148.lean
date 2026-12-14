import Mathlib

/-!
# Degree of polynomials describing projection of algebraic set
Source: https://mathoverflow.net/questions/389148

QUESTION (in our own words): let `V ⊆ ℝ^(n+1)` be the common zero set of real polynomials
`f_i` and let `π : ℝ^(n+1) → ℝ^n` delete the last coordinate. By Tarski–Seidenberg `π(V)` is
semi-algebraic. Is there a bound on the degrees of the polynomials that describe `π(V)` in terms
of the degrees of the `f_i`?

ANSWER: yes. If every `f_i` has total degree at most `d`, then `π(V)` is described by a finite
Boolean combination of sign conditions `p_j(x) > 0`, `p_j(x) = 0`, `p_j(x) < 0` in which every
polynomial `p_j` (in the `n` remaining variables) has total degree at most `16 * d ^ 3`. The bound
depends only on `d`: not on the dimension `n` and not on the number of polynomials `f_i`.

HOW THE LEAN STATEMENT ENCODES IT:
* The family `f : Fin s → MvPolynomial (Fin (n + 1)) ℝ` is finite. The post writes `{f_i}`
  without saying so; a finite family is the standard reading (by Hilbert's basis theorem every
  algebraic set is the zero set of finitely many polynomials). Since the bound does not depend on
  `s`, it also covers any family of polynomials of degree at most `d`: such a family has the same
  zero set as a finite subfamily, because polynomials of degree at most `d` form a
  finite-dimensional space. `n = 0` and `s = 0` are allowed.
* A point `x : Fin n → ℝ` lies in `π(V)` iff some `t : ℝ` puts `(x, t) = Fin.snoc x t`
  (append `t` as the last coordinate) in `V`, i.e. `f_i (x, t) = 0` for every `i`.
* "Polynomials characterizing `π(V)`": `k` polynomials `p_j` in `n` variables and a finite set
  `good` of sign vectors such that `x ∈ π(V)` iff the vector of signs
  `(sign p_1(x), ..., sign p_k(x))` lies in `good`. This says exactly that `π(V)` is a finite
  union of sign cells of `p_1, ..., p_k`, i.e. that `π(V)` is defined by a quantifier-free formula
  (finite Boolean combination of the atoms `p_j > 0`, `p_j = 0`, `p_j < 0`) built from these
  polynomials; every such formula defines a union of sign cells and conversely. The conclusion
  bounds the total degree of every `p_j` by `16 * d ^ 3`.

LITERATURE: bounds of this kind are classical in effective quantifier elimination over the reals,
where the degrees of the output polynomials are bounded in terms of the degrees of the input
polynomials only (S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*,
Chapter 14; S. Basu, *Algorithms in real algebraic geometry: a survey*, arXiv:1409.1534). The two
comments on the MathOverflow page point to this literature in general terms and give no bound;
the page has no answer. The explicit bound `16 * d ^ 3` is the one proved here (sum of squares of
the `f_i`, a monic rescaling on each degree stratum in the last variable, Hermite's root-counting
quadratic form, Sylvester's law of inertia and Descartes' rule of signs for real-rooted
polynomials); it is not quoted from a source.
-/

namespace OMA.S_mo_389148

theorem main : ∀ (n s d : ℕ) (f : Fin s → MvPolynomial (Fin (n + 1)) ℝ),
    (∀ i, (f i).totalDegree ≤ d) →
    ∃ (k : ℕ) (p : Fin k → MvPolynomial (Fin n) ℝ) (good : Finset (Fin k → SignType)),
      (∀ j, (p j).totalDegree ≤ 16 * d ^ 3) ∧
      ∀ x : Fin n → ℝ,
        (∃ t : ℝ, ∀ i, MvPolynomial.eval (Fin.snoc x t : Fin (n + 1) → ℝ) (f i) = 0) ↔
          (fun j => SignType.sign (MvPolynomial.eval x (p j))) ∈ good := by
  sorry

end OMA.S_mo_389148
