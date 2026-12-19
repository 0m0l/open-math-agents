import Mathlib

/-!
# Signed sums over cores of a graph, complete graphs
Source: https://mathoverflow.net/questions/143710

A core of a connected simple graph `G` is a connected subgraph `C` such that deleting the vertices
of `C` leaves no edge, i.e. every edge of `G` has an endpoint in `C` (a single vertex covering all
edges is allowed, as it is for stars). The asker studies
`f_k(G) = (-1)^(v(G)+1) * sum over cores C of v(C)^k * (-1)^(e(C))`, notes `f_1 = 0`
and that `f_2(K_n) = n!` from data, and wonders whether these integers are nonnegative and count
something.  Here `f` is defined with Mathlib subgraphs, and the claim is the exact value on every
complete graph and every exponent:  `f_(k+1)(K_n) = n! * (n^k - (n-1)^k)` for `n >= 2`.
This gives `f_1(K_n) = 0`, `f_2(K_n) = n!`, `f_3(K_n) = n! (2n-1)`, and shows `f_k(K_n) >= 0`.
-/

namespace OMA.S_mo_143710

open scoped Classical in
/-- The asker's sum over cores: `f_k(G)`. -/
noncomputable def f {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℤ :=
  (-1 : ℤ) ^ (Fintype.card V + 1) *
    ∑ C ∈ (Finset.univ : Finset G.Subgraph).filter
        (fun C => C.Connected ∧ ∀ e ∈ G.edgeSet, ∃ v ∈ e, v ∈ C.verts),
      ((C.verts.ncard : ℤ) ^ k * (-1) ^ C.edgeSet.ncard)

theorem main : ∀ n k : ℕ, 2 ≤ n →
    f (⊤ : SimpleGraph (Fin n)) (k + 1) = (n.factorial : ℤ) * ((n : ℤ) ^ k - ((n : ℤ) - 1) ^ k) := by
  sorry

end OMA.S_mo_143710
