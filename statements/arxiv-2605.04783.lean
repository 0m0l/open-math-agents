import Mathlib

/-!
# Admissible crossing graphs between two copies of 2K_k are matchings, e(R) ≤ 4k

Source: https://arxiv.org/abs/2605.04783 (Wanfang Chen, Jia-Bao Yang, Leilei Zhang,
*The maximum number of triangles in graphs without vertex disjoint friendship graphs*,
Proposition 1, label prop:odd-crossing, Section 5)

> Let $k\ge 3$ be odd and $P=Q=2K_k$. If $(P,Q,R)$ is $k$-admissible, then for every
> $i,j\in\{1,2\}$ the bipartite graph $R[P_i,Q_j]$ is a matching. In particular, $e(R)\le 4k$.
> The bound is attained by taking a perfect matching between each pair $P_i,Q_j$.

with (Definition 2) $(P,Q,R)$ $k$-admissible, for $P,Q\in\mathcal P_k$, $A=V(P)$, $B=V(Q)$ and
$R$ a bipartite graph with parts $A$ and $B$, if
$d_P(a)+\nu(Q[N_R(a)])\le k-1$ for every $a\in A$ and $d_Q(b)+\nu(P[N_R(b)])\le k-1$ for every
$b\in B$; here $P=P_1\cup P_2$, $Q=Q_1\cup Q_2$ with each $P_i,Q_j$ a copy of $K_k$.

What is stated: the proposition as in the paper: for odd k ≥ 3, every admissible R has each
R[P_i, Q_j] a matching (every vertex has at most one R-neighbour in each clique of the other side)
and e(R) ≤ 4k; and the bound 4k is attained by some admissible R.

Conventions: both A = V(P) and B = V(Q) are modelled by `V k = Fin 2 × Fin k`, where `(i, x)` is
vertex `x` of the `i`-th copy of K_k; `adj` is the adjacency of 2K_k (same copy, different
vertex), `deg` the degree in 2K_k. The bipartite graph R is a finset of pairs `(a, b)` with `a ∈ A`,
`b ∈ B`; `NA R a` is N_R(a) ⊆ B, `NB R b` is N_R(b) ⊆ A, and e(R) is `R.card`. The matching number
ν(G[S]) of the subgraph of 2K_k induced by S is `nu S`, the largest size of a set of pairwise
vertex-disjoint edges of 2K_k with both ends in S (an edge is an ordered pair of adjacent
vertices; two different elements of a matching share no vertex, so each edge is counted once).
The membership P = Q = 2K_k ∈ 𝒫_k required in the definition of admissibility is a property of
the fixed graph 2K_k (it holds since k is odd) and is not a condition on R, so admissibility of R is
the two displayed inequalities.
-/

namespace OMA.S_arxiv_2605_04783

/-- Vertices of 2K_k: `(i, x)` is vertex `x` of the `i`-th copy of K_k. -/
abbrev V (k : ℕ) := Fin 2 × Fin k

/-- Adjacency in 2K_k: same copy of K_k, different vertices. -/
def adj {k : ℕ} (u v : V k) : Prop := u.1 = v.1 ∧ u.2 ≠ v.2

instance {k : ℕ} : DecidableRel (@adj k) := fun u v => by unfold adj; infer_instance

/-- Degree of a vertex in 2K_k. -/
def deg {k : ℕ} (u : V k) : ℕ := (Finset.univ.filter (fun v => adj u v)).card

/-- `M` is a matching of the subgraph of 2K_k induced by `S`. -/
def IsMatchingIn {k : ℕ} (S : Finset (V k)) (M : Finset (V k × V k)) : Prop :=
  (∀ e ∈ M, e.1 ∈ S ∧ e.2 ∈ S ∧ adj e.1 e.2) ∧
  (∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2)

/-- The matching number ν of the subgraph of 2K_k induced by `S`. -/
noncomputable def nu {k : ℕ} (S : Finset (V k)) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset (V k × V k))).filter (IsMatchingIn S)).sup Finset.card

/-- N_R(a) ⊆ B for `a ∈ A`. -/
def NA {k : ℕ} (R : Finset (V k × V k)) (a : V k) : Finset (V k) :=
  (R.filter (fun p => p.1 = a)).image Prod.snd

/-- N_R(b) ⊆ A for `b ∈ B`. -/
def NB {k : ℕ} (R : Finset (V k × V k)) (b : V k) : Finset (V k) :=
  (R.filter (fun p => p.2 = b)).image Prod.fst

/-- `(2K_k, 2K_k, R)` is k-admissible. -/
def Admissible {k : ℕ} (R : Finset (V k × V k)) : Prop :=
  (∀ a : V k, deg a + nu (NA R a) ≤ k - 1) ∧ (∀ b : V k, deg b + nu (NB R b) ≤ k - 1)

theorem main : ∀ k : ℕ, 3 ≤ k → Odd k →
    (∀ R : Finset (V k × V k), Admissible R →
      (∀ a b b' : V k, (a, b) ∈ R → (a, b') ∈ R → b.1 = b'.1 → b = b') ∧
      (∀ a a' b : V k, (a, b) ∈ R → (a', b) ∈ R → a.1 = a'.1 → a = a') ∧
      R.card ≤ 4 * k) ∧
    (∃ R : Finset (V k × V k), Admissible R ∧ R.card = 4 * k) := by
  sorry

end OMA.S_arxiv_2605_04783
