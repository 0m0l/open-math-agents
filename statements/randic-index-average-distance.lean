import Mathlib

/-!
# Is the Randić index always at least the average distance?

Source: https://arxiv.org/abs/0906.5230
Credit: @vmancier

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_randic_index_average_distance

/-- The Randić index `R(G) = ∑_{uv ∈ E(G)} 1/√(d_u d_v)`, written as half the sum over ordered
adjacent pairs. -/
noncomputable def randic {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  (∑ u, ∑ v, if G.Adj u v then 1 / Real.sqrt ((G.degree u : ℝ) * G.degree v) else 0) / 2

/-- The average distance `μ(G)`: the mean of `d(u, v)` over the `n(n-1)/2` unordered pairs of
distinct vertices, written with the sum over ordered pairs. -/
noncomputable def avgDist {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  ((∑ u, ∑ v, (G.dist u v : ℝ)) / 2) / (n.choose 2 : ℝ)

/-- Fajtlowicz's conjecture (Graffiti): `R(G) ≥ μ(G)` for every finite connected simple graph with
at least two vertices. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
    avgDist G ≤ randic G := by
  sorry

end OMA.S_randic_index_average_distance
