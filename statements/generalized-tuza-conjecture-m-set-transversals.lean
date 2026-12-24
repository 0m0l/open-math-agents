import Mathlib

/-!
# Generalized Tuza conjecture for $m$-set transversals in $k$-uniform hypergraphs

Source: https://arxiv.org/abs/1611.07497 (Conjecture 1.4, latest revision v7)

R. Aharoni and S. Zerbib, A generalization of Tuza's conjecture. Let k and m be integers with
1 ≤ m ≤ k. A hypergraph H = (V, E) consists of a vertex set V and a set E of subsets of V,
the edges; here hypergraphs are finite, have at least one edge and no repeated edges.
H is k-uniform if every edge is a k-element subset of V.
A family of edges is an m-matching if no two of its edges share m or more vertices, and
ν^(m)(H) is the maximum size of an m-matching F ⊆ E. An m-cover of H is a family C of
m-element subsets of V such that every edge of H contains at least one member of C, and
τ^(m)(H) is the minimum size of an m-cover. (The paper phrases this through the hypergraph
H^(m) whose vertices are the m-subsets of V and whose edges are the families of m-subsets of
the edges of H: ν^(m)(H) = ν(H^(m)) and τ^(m)(H) = τ(H^(m)).) For fixed k and m let
  g(k,m) = max { τ^(m)(G) : G a k-uniform hypergraph with ν^(m)(G) = 1 },
  h(k,m) = sup { τ^(m)(H) / ν^(m)(H) : H a k-uniform hypergraph }.
Conjecture 1.4 (Aharoni and Zerbib): h(k,m) = g(k,m) for all m ≤ k. That is, the largest
ratio τ^(m)/ν^(m) over k-uniform hypergraphs is already attained when ν^(m) = 1.

Conventions:
- A finite hypergraph with n vertices is taken on the vertex set `Fin n` and given by its edge
  set `H : Finset (Finset (Fin n))`; every finite hypergraph is isomorphic to one of these and
  both parameters are invariant under isomorphism. A Finset of edges has no repeated edges.
  The vertex set is all of `Fin n`, so vertices in no edge are allowed, as in the source.
- k-uniform is Mathlib's `Set.Sized k` of the edge set; at least one edge is `H.Nonempty`.
- `IsMMatching m F`: `Set.Pairwise` with `(e ∩ f).card < m` for distinct edges e, f of F
  (they share at most m - 1 vertices). `IsMCover m H C`: every member of C has exactly m
  elements and every edge of H contains a member of C.
- `nu m H` is the `sSup` in ℕ of the sizes of m-matchings F ⊆ H; this set contains 0 and is
  bounded by `H.card`, so it is the maximum. `tau m H` is the `sInf` in ℕ of the sizes of
  m-covers; for a k-uniform H with m ≤ k the m-subsets of all edges form an m-cover, so the
  set is nonempty and this is the minimum.
- `g k m` is the `sSup` in ℕ of the values τ^(m)(G): the set is nonempty (a single edge gives
  τ^(m) = 1) and bounded by k choose m (the m-subsets of any one edge cover G when
  ν^(m)(G) = 1), so it is the maximum used in the source.
- `h k m` is the `sSup` in ℝ of the real quotients τ^(m)(H) / ν^(m)(H) over k-uniform H with
  at least one edge (then ν^(m)(H) ≥ 1, so no division by zero). The set is nonempty and
  bounded above by k choose m (the m-subsets of the edges of a maximum m-matching form an
  m-cover), so this is the true supremum, not a junk value.
- The conjecture is stated literally as the real equality h k m = g k m. Since g ≤ h holds
  trivially, it is equivalent to τ^(m)(H) ≤ g(k,m) ν^(m)(H) for every k-uniform H.
- k and m range over natural numbers with 1 ≤ m ≤ k: the paper takes m to be a positive
  integer and Conjecture 1.4 says for all m ≤ k. The paper introduces g and h for m < k,
  but the same definitions make sense for m = k, where both sides equal 1, so that case is
  included as in the conjecture and on the problem page.

Not stated here: Conjecture 1.2 of the paper, τ^(2)(H) ≤ 2 ν^(2)(H) for every 3-uniform H. It
follows from main for k = 3, m = 2 together with g(3,2) = 2, which the paper proves as the case
k = 3 of its Proposition 3.7, g(k,k-1) = ⌈(k+1)/2⌉.

Credit: @cenyejinxi
-/

namespace OMA.S_generalized_tuza_conjecture_m_set_transversals

/-- `F` is an `m`-matching: any two distinct edges of `F` share at most `m - 1` vertices. -/
def IsMMatching {n : ℕ} (m : ℕ) (F : Finset (Finset (Fin n))) : Prop :=
  (F : Set (Finset (Fin n))).Pairwise (fun e f => (e ∩ f).card < m)

/-- `C` is an `m`-cover of `H`: a family of `m`-element vertex sets such that every edge of `H`
contains at least one member of `C`. -/
def IsMCover {n : ℕ} (m : ℕ) (H C : Finset (Finset (Fin n))) : Prop :=
  (C : Set (Finset (Fin n))).Sized m ∧ ∀ e ∈ H, ∃ c ∈ C, c ⊆ e

/-- `ν^(m)(H)`: the maximum size of an `m`-matching contained in `H`. -/
noncomputable def nu {n : ℕ} (m : ℕ) (H : Finset (Finset (Fin n))) : ℕ :=
  sSup {r : ℕ | ∃ F ⊆ H, IsMMatching m F ∧ F.card = r}

/-- `τ^(m)(H)`: the minimum size of an `m`-cover of `H`. -/
noncomputable def tau {n : ℕ} (m : ℕ) (H : Finset (Finset (Fin n))) : ℕ :=
  sInf {r : ℕ | ∃ C : Finset (Finset (Fin n)), IsMCover m H C ∧ C.card = r}

/-- `g(k,m)`: the maximum of `τ^(m)(G)` over finite `k`-uniform hypergraphs `G` with
`ν^(m)(G) = 1`. -/
noncomputable def g (k m : ℕ) : ℕ :=
  sSup {t : ℕ | ∃ (n : ℕ) (G : Finset (Finset (Fin n))), G.Nonempty ∧
    (G : Set (Finset (Fin n))).Sized k ∧ nu m G = 1 ∧ tau m G = t}

/-- `h(k,m)`: the supremum of `τ^(m)(H) / ν^(m)(H)` over finite `k`-uniform hypergraphs `H`
with at least one edge. -/
noncomputable def h (k m : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ (n : ℕ) (H : Finset (Finset (Fin n))), H.Nonempty ∧
    (H : Set (Finset (Fin n))).Sized k ∧ x = (tau m H : ℝ) / (nu m H : ℝ)}

/-- Conjecture 1.4 of Aharoni and Zerbib: `h(k,m) = g(k,m)` for all `1 ≤ m ≤ k`. -/
theorem main : ∀ k m : ℕ, 1 ≤ m → m ≤ k → h k m = (g k m : ℝ) := by
  sorry

end OMA.S_generalized_tuza_conjecture_m_set_transversals
