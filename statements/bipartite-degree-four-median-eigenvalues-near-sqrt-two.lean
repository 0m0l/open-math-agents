import Mathlib

/-!
# Are there infinitely many degree-four alternant molecules with frontier levels near ±√2?

Source: https://arxiv.org/abs/2502.13139
Credit: @MLGSW4G

Let λ₁ ≥ λ₂ ≥ ⋯ ≥ λₙ be the eigenvalues of the adjacency matrix of a finite simple graph on n
vertices. The median eigenvalues are λ_h and λ_l with h = floor((n+1)/2) and l = ceil((n+1)/2).
The question is: for every ε > 0, are there infinitely many pairwise non-isomorphic finite
connected bipartite graphs with maximum degree 4 whose median eigenvalues satisfy
|λ_h| > √2 - ε and |λ_l| > √2 - ε?

We encode eigenvalues using Mathlib's sorted real eigenvalues of the Hermitian adjacency matrix.
`Good n G ε` says G is a nonempty connected bipartite graph on Fin n of maximum degree at most 4
with the median eigenvalue condition. Infinitely many pairwise non-isomorphic such graphs are
expressed as: no finite set of finite simple graphs contains an isomorphic copy of every one.
-/

namespace OMA.S_bipartite_degree_four_median_eigenvalues_near_sqrt_two

open Matrix

open Classical in
/-- The median-eigenvalue condition for a graph on `Fin n`; false when `n = 0`. -/
noncomputable def medianCondition (n : ℕ) (G : SimpleGraph (Fin n)) (ε : ℝ) : Prop :=
  if hN : 1 ≤ n then
    let hG : (G.adjMatrix ℝ).IsHermitian := G.isHermitian_adjMatrix ℝ
    let h := (n + 1) / 2
    let l := (n + 2) / 2
    have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
    Real.sqrt 2 - ε < |hG.eigenvalues₀ ⟨h - 1, by rw [hcard]; omega⟩| ∧
      Real.sqrt 2 - ε < |hG.eigenvalues₀ ⟨l - 1, by rw [hcard]; omega⟩|
  else False

open Classical in
/-- A finite simple graph on `Fin n` with the required graph-theoretic and median-eigenvalue
properties. -/
noncomputable def Good (n : ℕ) (G : SimpleGraph (Fin n)) (ε : ℝ) : Prop :=
  1 ≤ n ∧ G.Connected ∧ G.IsBipartite ∧ (∀ v, G.degree v ≤ 4) ∧ medianCondition n G ε

/-- Isomorphism of finite simple graphs on possibly different finite vertex types. -/
noncomputable def IsoGraph (G H : Σ n : ℕ, SimpleGraph (Fin n)) : Prop :=
  ∃ e : Fin G.1 ≃ Fin H.1, Nonempty (G.2 ≃g H.2.comap e)

open Classical in
/-- For every ε > 0 and every finite list of finite simple graphs, there is a graph satisfying
the conditions that is not isomorphic to any graph in the list. -/
theorem main :
    ∀ ε : ℝ, 0 < ε → ∀ B : Finset (Σ n : ℕ, SimpleGraph (Fin n)),
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)), Good n G ε ∧
        ∀ H ∈ B, ¬ IsoGraph ⟨n, G⟩ H := by
  sorry

end OMA.S_bipartite_degree_four_median_eigenvalues_near_sqrt_two
