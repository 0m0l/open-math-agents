import Mathlib

/-!
# Erdős–Frankl–Rödl near-quadratic lower bounds for (17,14) and (18,15)

Source: https://www.renyi.hu/~p_erdos/1986-17.pdf#page=8 (P. Erdős, P. Frankl, V. Rödl,
Graphs and Combinatorics 2 (1986) 113-121, Problem 6.2: its lower bound for r = 3 and
ℓ = 14, 15), as posed on https://lefttosolve.com/p/efr-near-quadratic-17-14
Reference: X. Kong, C. Shangguan, X. Wang, https://arxiv.org/abs/2611.05261 (Section 1, where
the same maximum is written f_3(n, e + 3, e)).

The paper: an r-uniform hypergraph is a collection of distinct r-element sets, called edges, and
g_n(v, e, r) is the maximum number of edges in an r-uniform hypergraph on n vertices in which the
union of any e edges has size greater than v (i.e. no v vertices span e or more edges).
Problem 6.2 asks: is it true in general that for all ℓ, r ≥ 3 and ε > 0,
n^(2-ε) ≤ g_n(ℓ(r - 2) + 3, ℓ, 3) = o(n²) holds for n > n₀(ε, ℓ, r)? (The third argument is
printed as 3, the preceding sentence has r; for r = 3 they agree, and ℓ(r - 2) + 3 = ℓ + 3.)

The page: for integers v ≥ e ≥ 2, let f_3(n, v, e) be the largest number of edges in a
3-uniform hypergraph on n vertices in which the union of any e distinct edges has more than
v vertices. Prove that for every real ε > 0 there is an integer n₀ such that both
f_3(n, 17, 14) ≥ n^(2-ε) and f_3(n, 18, 15) ≥ n^(2-ε) for every integer n ≥ n₀.

Conventions:
- main states the affirmative answer, the conjunction of both bounds, as the page asks.
- A 3-uniform hypergraph on n vertices is H : Finset (Finset (Fin n)) all of whose members
  have card 3 (vertex set Fin n, isolated vertices allowed; edges are distinct since H is a
  Finset).
- Any e distinct edges form a sub-Finset S ⊆ H with S.card = e; their union is S.biUnion id,
  and having more than v vertices is the strict v < (S.biUnion id).card. IsFree v e H says H
  is 3-uniform with this property for all such S.
- f_3(n, v, e) is a maximum over finitely many H, and the empty H always qualifies, so
  f_3(n, v, e) ≥ x holds iff some qualifying H has at least x edges. Each bound is stated in
  this form (no supremum, no junk value); the two bounds may use different hypergraphs.
- n^(2-ε) is the real power (n : ℝ) ^ (2 - ε) (Real.rpow), compared non-strictly (≥, as on
  the page and in the paper) with the edge count cast to ℝ; ε ranges over reals with 0 < ε.
- n₀ and n range over ℕ (n counts vertices) with n₀ ≤ n; an integer n₀, or the paper's
  n > n₀, gives an equivalent statement.

Not stated here: the upper bound g_n(ℓ + 3, ℓ, 3) = o(n²) of Problem 6.2, and its other cases
(other ℓ, other r).

Credit: @cenyejinxi
-/

namespace OMA.S_efr_near_quadratic_17_14

/-- `H` is a `3`-uniform hypergraph on the vertex set `Fin n` (a family of distinct `3`-element
subsets of `Fin n`) in which the union of any `e` distinct edges has more than `v` vertices,
that is, `H` is `(v, e)`-free. -/
def IsFree {n : ℕ} (v e : ℕ) (H : Finset (Finset (Fin n))) : Prop :=
  (∀ h ∈ H, h.card = 3) ∧ ∀ S ⊆ H, S.card = e → v < (S.biUnion id).card

theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (∃ H : Finset (Finset (Fin n)), IsFree 17 14 H ∧ (n : ℝ) ^ (2 - ε) ≤ (H.card : ℝ)) ∧
      (∃ H : Finset (Finset (Fin n)), IsFree 18 15 H ∧ (n : ℝ) ^ (2 - ε) ≤ (H.card : ℝ)) := by
  sorry

end OMA.S_efr_near_quadratic_17_14
