import Mathlib

/-!
# Henderson-type embedding fails for Banach manifolds that are not second countable
Source: https://mathoverflow.net/questions/512481
The asker defines a Banach manifold modelled on `E` as a paracompact Hausdorff space that is locally
homeomorphic to `E` (no restriction on the number of components) and asks whether Henderson's
theorem (every second countable `H`-manifold is an open subset of `H`) has an analogue without
second countability. Claim: for every real normed space `E`, in particular every Banach or Hilbert
space, there is a paracompact Hausdorff space `M`, every point of which has an open neighbourhood
homeomorphic to `E`, such that `M` is not homeomorphic to any open subset of `E`. So the analogue
fails for the asker's definition; it can only hold under a restriction on the number of components
(or a weight bound), which is exactly what second countability supplies in the separable case.
-/

namespace OMA.S_mo_512481

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E],
    ∃ (M : Type) (_ : TopologicalSpace M), T2Space M ∧ ParacompactSpace M ∧
      (∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ E)) ∧
      ¬ ∃ U : Set E, IsOpen U ∧ Nonempty (M ≃ₜ U) := by
  sorry

end OMA.S_mo_512481
