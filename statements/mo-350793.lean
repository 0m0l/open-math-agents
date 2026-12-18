import Mathlib

/-!
# Carathéodory boundary extension in a compact Riemann surface

Source: https://mathoverflow.net/questions/350793
Credit: @nixhound
-/

namespace OMA.S_mo_350793

open scoped Manifold
open Set Metric

/-- A biholomorphic uniformization of a simply connected Jordan domain in a compact
Riemann surface extends to a homeomorphism of its closure with the closed disk. -/
theorem main : ∀ (X : Type*) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [CompactSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    (G : Set X) (hG : IsOpen G) (hsc : SimplyConnectedSpace G)
    (hJordan : Nonempty (Circle ≃ₜ ↥(frontier G)))
    (f : OpenPartialHomeomorph ℂ X) (hs : f.source = ball 0 1) (ht : f.target = G)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f f.source)
    (hi : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f.symm f.target),
    ∃ F : ↥(closedBall (0 : ℂ) 1) ≃ₜ ↥(closure G),
      ∀ (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1),
        (F ⟨z, ball_subset_closedBall hz⟩ : X) = f z := by
  sorry

end OMA.S_mo_350793
