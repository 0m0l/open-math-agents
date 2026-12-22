import Mathlib

/-!
# The clique gap for the Cheapest-Hub problem behind Wasserstein barycenter hardness

Source: https://arxiv.org/abs/2101.01100, Lemma 10 (ii), (iii) and equations (3.3), (3.5), (3.6)
in the proof of Lemma 9 (Jason M. Altschuler and Enric Boix-Adserà, "Wasserstein barycenters are
NP-hard to compute")

Let G be a D-regular graph on n vertices and k > 0. The coordinates of the ambient space are the
tuples (l, u, l', u') with l < l' in [k] and u, u' vertices, so the dimension is C(k,2) n^2. The
embedding (3.1) sends (i, v) to the 0/1 vector whose entry at (l, u, l', u') is 1 exactly when
u ~ u' and ((l, u) = (i, v) or (l', u') = (i, v)).

The theorem states, for the points x_{i,j} = phi(i, j):
* Lemma 10 (ii): for i ≠ i' the inner product of phi(i, v) and phi(i', v') is 1 if v ~ v', else 0;
* Lemma 10 (iii): the squared Euclidean norm of phi(i, v) is D (k - 1);
* (3.3): for every tuple (j_1, ..., j_k), the minimum over y of the sum of squared distances
  from the x_{i, j_i} to y equals M - (2/k) |E(j_1, ..., j_k)|, where M = D (k - 1)^2 and
  |E(j)| counts the pairs i < i' with j_i ~ j_{i'};
* (3.5): if G has a clique of size k, the Cheapest-Hub value F* (the minimum over all tuples of
  the quantity above) equals M - k + 1;
* (3.6): if G has no clique of size k, then F* ≥ M - k + 1 + 2/k.

Modelling notes. Vectors are real functions on the coordinate type and squared distances are
sums of squares of coordinate differences. The minima are written as infima (they are attained).
The paper displays (3.6) as F* ≥ M - k + 1 - 2/k, but its derivation, M - (2/k)(C(k,2) - 1),
gives the bound with + 2/k stated here, which is stronger and is the one that yields the 1/k
additive gap used for Lemma 9. The NP-hardness conclusions of the paper are not stated here.
-/

namespace OMA.S_arxiv_2101_01100

/-- The coordinates (l, u, l', u') with l < l' in [k] and u, u' in [n]. -/
abbrev Coord (k n : ℕ) : Type := {p : Fin k × Fin k // p.1 < p.2} × Fin n × Fin n

/-- The embedding (3.1) of the pair (i, v). -/
def phi {k n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin k) (v : Fin n) :
    Coord k n → ℝ :=
  fun c => if G.Adj c.2.1 c.2.2 ∧ ((c.1.1.1 = i ∧ c.2.1 = v) ∨ (c.1.1.2 = i ∧ c.2.2 = v))
    then 1 else 0

/-- The sum over i of the squared Euclidean distances from x_{i, j_i} = phi(i, j_i) to y. -/
def cost {k n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (j : Fin k → Fin n)
    (y : Coord k n → ℝ) : ℝ :=
  ∑ i : Fin k, ∑ c : Coord k n, (phi G i (j i) c - y c) ^ 2

/-- The number |E(j_1, ..., j_k)| of pairs i < i' whose vertices j_i, j_{i'} are adjacent. -/
def edgeCount {k n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (j : Fin k → Fin n) : ℕ :=
  (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧ G.Adj (j p.1) (j p.2)).card

/-- The Cheapest-Hub value F* of (3.2) for the points x_{i,j} = phi(i, j). -/
noncomputable def Fstar {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) : ℝ :=
  ⨅ j : Fin k → Fin n, ⨅ y : Coord k n → ℝ, cost G j y

theorem main : ∀ (n k D : ℕ), 0 < k → 0 < n → ∀ (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj], G.IsRegularOfDegree D →
    (∀ i i' : Fin k, i ≠ i' → ∀ v v' : Fin n,
      ∑ c : Coord k n, phi G i v c * phi G i' v' c = if G.Adj v v' then 1 else 0) ∧
    (∀ (i : Fin k) (v : Fin n), ∑ c : Coord k n, phi G i v c ^ 2 = (D : ℝ) * ((k : ℝ) - 1)) ∧
    (∀ j : Fin k → Fin n, ⨅ y : Coord k n → ℝ, cost G j y =
      (D : ℝ) * ((k : ℝ) - 1) ^ 2 - 2 / (k : ℝ) * (edgeCount G j : ℝ)) ∧
    ((∃ s : Finset (Fin n), G.IsNClique k s) →
      Fstar G k = (D : ℝ) * ((k : ℝ) - 1) ^ 2 - (k : ℝ) + 1) ∧
    (G.CliqueFree k →
      Fstar G k ≥ (D : ℝ) * ((k : ℝ) - 1) ^ 2 - (k : ℝ) + 1 + 2 / (k : ℝ)) := by
  sorry

end OMA.S_arxiv_2101_01100
