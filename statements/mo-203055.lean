import Mathlib

/-!
# The action of G on the unitary group U(H) by multiplication is continuous (strong topology)
Source: https://mathoverflow.net/questions/203055

The asker takes a unitary representation `ρ : G → U(H)` (injective, so `G` acts freely on `U(H)` by
multiplication) and asks, being unsure about the topology on `U(H)`, whether this action is
continuous.

Claim.  Give `U(H)` the strong operator topology (the topology induced by the maps `u ↦ u v`,
`v ∈ H`, i.e. pointwise convergence).  If `ρ` is strongly continuous (`g ↦ ρ g v` continuous for
every `v`; this is what a continuous unitary representation means), then
`G × U(H) → U(H)`, `(g, u) ↦ ρ g * u` is jointly continuous.  The same holds for right
multiplication by a fixed unitary, and `U(H)` is a topological group in this topology (the
multiplication `U(H) × U(H) → U(H)` and the inverse are continuous), so this is the topology in
which the question makes sense.  Everything is stated for a general complex Hilbert space.
-/

namespace OMA.S_mo_203055

/-- The strong operator topology on the unitary group of a Hilbert space `H`. -/
abbrev strongTop (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    TopologicalSpace (unitary (H →L[ℂ] H)) :=
  TopologicalSpace.induced (fun (u : unitary (H →L[ℂ] H)) (v : H) => (u : H →L[ℂ] H) v)
    inferInstance

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : Type) [Group G] [TopologicalSpace G] (ρ : G →* unitary (H →L[ℂ] H))
    (_ : ∀ v : H, Continuous fun g : G => (ρ g : H →L[ℂ] H) v),
    (@Continuous (G × unitary (H →L[ℂ] H)) (unitary (H →L[ℂ] H))
      (@instTopologicalSpaceProd _ _ _ (strongTop H)) (strongTop H)
      (fun q => ρ q.1 * q.2)) ∧
    (@Continuous (unitary (H →L[ℂ] H) × unitary (H →L[ℂ] H)) (unitary (H →L[ℂ] H))
      (@instTopologicalSpaceProd _ _ (strongTop H) (strongTop H)) (strongTop H)
      (fun q => q.1 * q.2)) ∧
    (@Continuous (unitary (H →L[ℂ] H)) (unitary (H →L[ℂ] H)) (strongTop H) (strongTop H)
      (fun u => star u)) := by
  sorry

end OMA.S_mo_203055
