import Mathlib

/-!
# On unramified automorphic forms over the projective line

Source: https://arxiv.org/abs/2301.11369
Credit: @pankajarm

What is stated: the first assertion of Theorem thm-eigenforms (Section on PGL_3 eigenforms) of
the paper: for a degree one place x of P^1 over F_q and λ_1, λ_2 in ℂ, an unramified
automorphic form f on PBun_3 P^1 with Φ_{x,1} f = λ_1 f and Φ_{x,2} f = λ_2 f is determined
by λ_1, λ_2 and f(ε_0). Rank 3 projective bundles O ⊕ O(a) ⊕ O(b) with 0 ≤ a ≤ b are encoded
by the pair (a, b), so ε_0 = (0,0), ε_d = (0,d) and ε_{d_1,d_2} = (d_1,d_2). As in the paper's
proof, the eigenvalue equations are read off from the Hecke graphs of Propositions prop-x1 and
prop-x2 (equations (1.1)-(1.4) and (2.1)-(2.4) of the paper); the predicate IsEigen below
lists exactly these eight families of equations. The statement: two functions satisfying them
for the same λ_1, λ_2 and agreeing at (0,0) agree at every vertex (a, b) with a ≤ b.
Reading choices: q is a natural number with q > 1 (the size of the finite field); functions are
ℕ → ℕ → ℂ and only their values at a ≤ b matter; the graph descriptions (cited by the paper from
earlier work) enter as the hypotheses IsEigen, exactly as the paper's proof uses them.
Asks left out: the consequence dim A^K(x, λ_1, λ_2) = 1, which also needs existence of a
nonzero eigenform (an Eisenstein series), and the corollary on cusp forms.
How it is settled: proved in the proof file by strong induction on a + b, solving the equations
for the new value as in the paper (all multiplicities q^2, q^2+q, q^2+q+1 are nonzero).
-/

namespace OMA.S_arxiv_2301_11369

/-- The eigenvalue equations (1.1)-(1.4) for Φ_{x,1} and (2.1)-(2.4) for Φ_{x,2}. -/
def IsEigen (q : ℕ) (l1 l2 : ℂ) (f : ℕ → ℕ → ℂ) : Prop :=
  (l1 * f 0 0 = ((q : ℂ) ^ 2 + q + 1) * f 1 1) ∧
  (∀ d, 0 < d → l1 * f 0 d = ((q : ℂ) ^ 2 + q) * f 1 (d + 1) + f 0 (d - 1)) ∧
  (∀ d, 0 < d → l1 * f d d = (q : ℂ) ^ 2 * f (d + 1) (d + 1) + ((q : ℂ) + 1) * f (d - 1) d) ∧
  (∀ d1 d2, 0 < d1 → d1 < d2 →
    l1 * f d1 d2 = (q : ℂ) ^ 2 * f (d1 + 1) (d2 + 1) + f d1 (d2 - 1) + (q : ℂ) * f (d1 - 1) d2) ∧
  (l2 * f 0 0 = ((q : ℂ) ^ 2 + q + 1) * f 0 1) ∧
  (∀ d, 0 < d → l2 * f 0 d = (q : ℂ) ^ 2 * f 0 (d + 1) + ((q : ℂ) + 1) * f 1 d) ∧
  (∀ d, 0 < d → l2 * f d d = ((q : ℂ) ^ 2 + q) * f d (d + 1) + f (d - 1) (d - 1)) ∧
  (∀ d1 d2, 0 < d1 → d1 < d2 →
    l2 * f d1 d2 = (q : ℂ) * f (d1 + 1) d2 + (q : ℂ) ^ 2 * f d1 (d2 + 1) + f (d1 - 1) (d2 - 1))

theorem main : ∀ (q : ℕ), 1 < q → ∀ (l1 l2 : ℂ) (f g : ℕ → ℕ → ℂ),
    IsEigen q l1 l2 f → IsEigen q l1 l2 g → f 0 0 = g 0 0 →
    ∀ a b : ℕ, a ≤ b → f a b = g a b := by
  sorry

end OMA.S_arxiv_2301_11369
