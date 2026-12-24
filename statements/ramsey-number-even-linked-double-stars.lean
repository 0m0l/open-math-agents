import Mathlib

/-!
# Ramsey numbers of even-linked double stars

Source: https://arxiv.org/html/2611.19632v1#Thmconjecture1 (Conjecture 1 in Section 4)

C. Karamchedu, M. Karamchedu, M. Klawe and A. R. Vindas-Meléndez, Ramsey Numbers of Most
Even-Linked Double Stars (arXiv:2611.19632v1, November 2026). For `n ≥ m ≥ 0` the linked double
star `S_c(n, m)` is the graph on the vertices `a_1, …, a_c, v_1, …, v_n, w_1, …, w_m` with the
edges `{a_1, v_i}`, `{a_1, a_2}, {a_2, a_3}, …, {a_{c-1}, a_c}` and `{a_c, w_j}` for `1 ≤ i ≤ n`
and `1 ≤ j ≤ m`: two disjoint stars `K_{1,n}` and `K_{1,m}` whose centres `a_1` and `a_c` are
linked by a path on `c` vertices. It is even-linked when `c = 2p`. The Ramsey number `r(G)` of a
graph `G` is the smallest positive integer `r` such that every 2-edge-colouring of the complete
graph `K_r` contains a monochromatic copy of `G`.

Conjecture 1. The Ramsey numbers of even-linked double stars `S_{2p}(n, m)` are given by
`r(S_{2p}(n, m)) = max(2n + 2p - 1, n + 2m + 3p - 1)` for all `n, m, p ≥ 2`.

Conventions:
- `n`, `m`, `p` are natural numbers. The paper defines `S_c(n, m)` for `n ≥ m` only (`n` is the
  larger star), so the hypotheses are `m ≤ n`, `2 ≤ m` and `2 ≤ p`: the range `n ≥ m ≥ 2`,
  `p ≥ 2` of the conjecture and of the site statement. The order of `n` and `m` matters: the
  formula is not symmetric in them, while `S_{2p}(n, m)` and `S_{2p}(m, n)` are isomorphic
  (reverse the path), so without `m ≤ n` the claim would contradict itself.
- `evenLinkedDoubleStar n m p` is `S_{2p}(n, m)` on the vertex type `Fin (2 * p) ⊕ (Fin n ⊕ Fin m)`.
  The link `a_1, …, a_{2p}` is the Mathlib `pathGraph (2 * p)` on `Fin (2 * p)`, 0-indexed: `a_1` is
  the vertex with value `0` and `a_{2p}` the vertex `i` with `i.val + 1 = 2 * p`. The `n` leaves
  (`Fin n`) are joined to `a_1` only, the `m` leaves (`Fin m`) to `a_{2p}` only, and there are no
  other edges. `SimpleGraph.fromRel` symmetrizes the relation.
- A red-blue colouring of the edges of `K_N` is a graph `G : SimpleGraph (Fin N)`, its red edges;
  the blue edges form `Gᶜ`. A monochromatic copy of `T` is `T ⊑ G ∨ T ⊑ Gᶜ`, where `⊑` is
  `SimpleGraph.IsContained` (an injective homomorphism), so the copy need not be induced: extra
  edges among its vertices are allowed.
- `r(T) = r` is stated as `IsLeast (ramseyOrders T) r`, where `ramseyOrders T` is the set of
  positive `N` such that every colouring of `K_N` has a monochromatic copy of `T`: `r` is such an
  order and no smaller one is, as in the definition of the paper.
- The natural subtractions in `2 * n + 2 * p - 1` and `n + 2 * m + 3 * p - 1` do not truncate,
  since both minuends are at least 4 when `p ≥ 2`.

Credit: @cenyejinxi
-/

namespace OMA.S_ramsey_number_even_linked_double_stars

open SimpleGraph

/-- The even-linked double star `S_{2p}(n, m)`. The path `Fin (2 * p)` includes both star centres:
the `n` leaves (`Fin n`) hang from the vertex with value `0`, the `m` leaves (`Fin m`) from the
last vertex, the one with value `2 * p - 1`. The relation is symmetrized by `fromRel`. -/
def evenLinkedDoubleStar (n m p : ℕ) :
    SimpleGraph (Fin (2 * p) ⊕ (Fin n ⊕ Fin m)) :=
  SimpleGraph.fromRel fun u v =>
    match u, v with
    | .inl i, .inl j => (pathGraph (2 * p)).Adj i j
    | .inl i, .inr (.inl _) => i.val = 0
    | .inl i, .inr (.inr _) => i.val + 1 = 2 * p
    | _, _ => False

/-- The red edges form `G` and the blue edges form its complement.
Containment via an injective homomorphism allows extra edges in either colour. -/
def ramseyOrders {V : Type} (T : SimpleGraph V) : Set ℕ :=
  {N | 0 < N ∧ ∀ G : SimpleGraph (Fin N), T ⊑ G ∨ T ⊑ Gᶜ}

/-- Conjecture 1: for `n ≥ m ≥ 2` and `p ≥ 2`, the least positive order forcing a monochromatic
copy of `S_{2p}(n, m)` is `max (2n + 2p - 1) (n + 2m + 3p - 1)`. -/
theorem main :
    ∀ n m p : ℕ, m ≤ n → 2 ≤ m → 2 ≤ p →
      IsLeast (ramseyOrders (evenLinkedDoubleStar n m p))
        (max (2 * n + 2 * p - 1) (n + 2 * m + 3 * p - 1)) := by
  sorry

end OMA.S_ramsey_number_even_linked_double_stars
