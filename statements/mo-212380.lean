import Mathlib

/-!
# Pulling back H^i(O) from M̄_g to products of M̄_{1,n_i}: when do the gluing maps exist?

Source: https://mathoverflow.net/questions/212380
Question (quoted): "If we decompose $g = 1 + \frac{ \sum_{i=1}^k n_i}{2}$ for positive natural numbers
$n_1,\dots, n_k$, then there are several natural maps
$\overline{\mathcal M}_{1,n_1} \times \dots \times \overline{\mathcal M}_{1, n_k} \to \overline{\mathcal M}_{g}$
one for each perfect matching of the $\sum_{i=1}^k n_i$ marked points that connects the $k$ elliptic curves.
Is the functoriality map $H^i(\overline{\mathcal M}_{g}, \mathcal O) \to H^i(\overline{\mathcal M}_{1,n_1}
\times \dots \times \overline{\mathcal M}_{1, n_k}, \mathcal O)$ ever nontrivial for $i>0$?"
Proved here: for `k ≥ 1` and positive `n_1, …, n_k`, a perfect matching of the `∑ n_i` marked points
(a fixed-point-free involution of the set of marked points) whose gluing connects all `k` curves exists
if and only if there is a natural number `g` with `2g = ∑ n_i + 2` (that is, `g = 1 + ∑ n_i / 2` is an
integer) and `k ≤ g`.
Relation to the question: a structural fact about the gluing data of the post. It says exactly for which
`(n_1, …, n_k)` the family of maps the question is about is non-empty: the genus must be at least the
number of elliptic components (for instance four copies of `M̄_{1,1}` can never be glued into a connected
curve, while `g ≥ k` always suffices).
Not settled here: the question itself, whether the pull-back on `H^i(-, 𝒪)` for `i > 0` is ever non-zero;
nothing about cohomology or moduli spaces is formalized.
Modelling choices: the marked points of the `i`-th curve are `Fin (n i)`, so all marked points form the
sigma type `Σ i, Fin (n i)`; a perfect matching is a permutation `σ` with `σ (σ x) = x` and `σ x ≠ x`
(a point may be matched with another point of the same curve, giving a self-node; the post does
not exclude this). "Connects the `k` elliptic curves" means that the dual graph `gluingGraph n σ` on the
components, with an edge between two distinct components when some matched pair joins them, is
connected (self-nodes do not affect connectivity, so they are left out of this simple graph).
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_212380

/-- The dual graph (without loops or multiplicities) on the `k` elliptic components obtained by gluing
the marked points along `σ`: distinct components `i`, `j` are adjacent when some marked point on `i` is
matched with a marked point on `j`. -/
def gluingGraph {k : ℕ} (n : Fin k → ℕ) (σ : Equiv.Perm (Σ i : Fin k, Fin (n i))) :
    SimpleGraph (Fin k) :=
  SimpleGraph.fromRel fun i j => ∃ x : Σ i : Fin k, Fin (n i), x.1 = i ∧ (σ x).1 = j

theorem main : ∀ (k : ℕ), 0 < k → ∀ (n : Fin k → ℕ), (∀ i, 0 < n i) →
    ((∃ σ : Equiv.Perm (Σ i : Fin k, Fin (n i)),
        (∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x) ∧ (gluingGraph n σ).Connected) ↔
      ∃ g : ℕ, 2 * g = ∑ i, n i + 2 ∧ k ≤ g) := by
  sorry

end OMA.S_mo_212380
