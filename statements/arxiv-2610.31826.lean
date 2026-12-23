import Mathlib

/-!
# Chern-Schwartz-MacPherson classes of symmetric powers: the inverse of the constant function 1

Source: https://arxiv.org/abs/2610.31826
Credit: @pankajarm

Barbara Fantechi and Lothar Goettsche, Chern-Schwartz-MacPherson classes of symmetric powers
and applications, Section on the symmetric power scheme, Lemma inverse (label inverse):
in the ring of constructible functions on SX one has delta = one^(-1), i.e. one * delta = 1.

What is stated: points of S^n X are effective 0-cycles of degree n on X, modelled as
multisets of points of X. The product of the ring of constructible functions on SX is, by
Remark multi of the paper, (F * G)(xi) = sum over decompositions xi = xi' + xi'' of
F(xi') G(xi''); this is conv below, the sum running over the distinct pairs (xi', xi'') of
effective cycles with xi' + xi'' = xi. The function one is identically 1, and delta(xi) is
(-1)^n if xi lies in S^n_0 X (n distinct points, i.e. the multiset has no repeated point) and
0 otherwise. The unit 1 of the ring is the function equal to 1 on the empty cycle (S^0 X is a
point) and 0 elsewhere; this is unitFn. The theorem says one * delta = 1 pointwise.
Reading choices: the lemma is an identity of values at each point xi, so it is stated
pointwise on effective 0-cycles of an arbitrary set of points X (decidable equality);
constructibility and the scheme structure play no role in the identity. Values in the integers.
Asks left out: the topological ring structure on constructible functions itself.
How it is settled: proved in the proof file, following the paper: the nonzero terms are the
reduced subcycles of xi, i.e. the subsets of the support, and the alternating sum over the
subsets of a nonempty finite set vanishes.
-/

namespace OMA.S_arxiv_2610_31826

/-- The product of constructible functions on SX: (F * G)(xi) = sum over xi = xi' + xi''. -/
def conv (X : Type*) [DecidableEq X] (F G : Multiset X → ℤ) (ξ : Multiset X) : ℤ :=
  ∑ p ∈ (Multiset.antidiagonal ξ).toFinset, F p.1 * G p.2

/-- The constant function one on SX. -/
def one (X : Type*) (_ξ : Multiset X) : ℤ := 1

/-- delta(xi) = (-1)^n on reduced cycles of degree n, and 0 on non-reduced cycles. -/
def delta (X : Type*) [DecidableEq X] (ξ : Multiset X) : ℤ :=
  if ξ.Nodup then (-1) ^ Multiset.card ξ else 0

/-- The unit of the ring: 1 on the empty cycle, 0 elsewhere. -/
def unitFn (X : Type*) [DecidableEq X] (ξ : Multiset X) : ℤ := if ξ = 0 then 1 else 0

theorem main : ∀ (X : Type*) [DecidableEq X], conv X (one X) (delta X) = unitFn X := by sorry

end OMA.S_arxiv_2610_31826
