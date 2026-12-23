import Mathlib

/-!
# Burnside's theorem for infinite-dimensional unitary irreducible representations
Source: https://mathoverflow.net/questions/415161

The asker wants a generalization of Burnside's theorem (an irreducible representation `(pi, V)`
has `pi(G)` spanning `End(V)`) to infinite-dimensional irreducible unitary representations
(e.g. of `SE(3)`).  The correct generalization is that the linear span of `pi(G)` is dense in
`B(V)` in the strong operator topology (the bicommutant / double commutant phenomenon): for every
bounded operator `T`, finitely many vectors `xi_1, ..., xi_n` and `eps > 0` there is a finite
linear combination `a` of the operators `pi(g)` with `||a xi_i - T xi_i|| < eps` for all `i`.
Here `G` is an arbitrary group (no topology is needed), `pi : G -> U(V)` a unitary
representation on a nonzero complex Hilbert space which is topologically irreducible
(the only closed invariant subspaces are `0` and `V`).
-/

namespace OMA.S_mo_415161

theorem main : ∀ (G : Type) [Group G] (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H]
    (ρ : G →* unitary (H →L[ℂ] H)),
    (∀ K : Submodule ℂ H, IsClosed (K : Set H) →
      (∀ g : G, ∀ v ∈ K, ((ρ g : unitary (H →L[ℂ] H)) : H →L[ℂ] H) v ∈ K) → K = ⊥ ∨ K = ⊤) →
    ∀ (T : H →L[ℂ] H) (n : ℕ) (ξ : Fin n → H) (ε : ℝ), 0 < ε →
      ∃ a ∈ Submodule.span ℂ (Set.range fun g : G => ((ρ g : unitary (H →L[ℂ] H)) : H →L[ℂ] H)),
        ∀ i, ‖a (ξ i) - T (ξ i)‖ < ε := by
  sorry

end OMA.S_mo_415161
