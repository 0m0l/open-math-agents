import Mathlib

/-!
https://mathoverflow.net/questions/158334

The mathematical question is whether the number of n-step self-avoiding
walks from a fixed origin has a limiting nth root on any periodic
tiling. A walk uses the adjacency graph of the tiling. Its vertices may
be the tiles with adjacency across edges, or the vertices of the
tiling with its edges. The graph is infinite, connected and locally finite.
The translations preserving a periodic tiling preserve its adjacency
graph, and there are finitely many vertex orbits because a compact
fundamental domain meets only finitely many cells. The statement
encodes periodicity by those two graph properties, a finite set of
orbit representatives and adjacency-preserving maps from their orbits.
The mathematical claim is that the limit exists and is independent
of the vertex used as the origin.
Already answered on MathOverflow: yes, existence asserted in comments.
This is the quasi-transitive case of Hammersley's classical theorem on the
connective constant; the question's later requests for references and
simulations are not formalized.
Credit: @mjkang-estrella
-/

open Filter Topology

namespace OMA.S_mo_158334

structure Paths {V : Type*} (G : SimpleGraph V) (x : V) (n : ℕ) where
  endpoint : V
  walk : G.Walk x endpoint
  path : walk.IsPath
  length : walk.length = n

noncomputable def walkCount {V : Type*} (G : SimpleGraph V) (x : V) (n : ℕ) : ℕ :=
  Nat.card (Paths G x n)

theorem main : ∀ {V : Type*} [Infinite V] (G : SimpleGraph V) [G.LocallyFinite],
    G.Connected →
    (∃ representatives : Finset V, ∀ x : V, ∃ y ∈ representatives, ∃ e : G ≃g G, e y = x) →
    ∃ μ : ℝ, ∀ x : V,
      Tendsto (fun n : ℕ => (walkCount G x n : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 μ) := by
  sorry

end OMA.S_mo_158334
