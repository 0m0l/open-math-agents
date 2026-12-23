import Mathlib
/-! # The Lie subgroup corresponding to inner derivations
https://mathoverflow.net/questions/337933 -/
namespace OMA.S_mo_337933
open scoped Topology
open Filter
/-- In exponential coordinates on the connected immersed subgroup, its inclusion has
 differential with image ad(g). We use its intrinsic topology, not the subspace topology. -/
theorem main : ∀ (𝕜 : Type*) [RCLike 𝕜] (L : Type*) [NormedAddCommGroup L]
    [NormedSpace 𝕜 L] [FiniteDimensional 𝕜 L]
    (adL : L →ₗ[𝕜] (L →L[𝕜] L)) (alternating : ∀ x, adL x x = 0)
    (jacobi : ∀ x y z, adL x (adL y z) = adL (adL x y) z + adL y (adL x z))
    (H : Type*) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [ConnectedSpace H]
    (ι : H →* (L →L[𝕜] L)ˣ) (hinj : Function.Injective ι)
    (E : Type*) [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    (dι : E →ₗ[𝕜] (L →L[𝕜] L)) (hr : LinearMap.range dι = LinearMap.range adL)
    (expH : E → H), Set.range expH ∈ 𝓝 (1 : H) →
    (∀ v, (ι (expH v)).val = NormedSpace.exp (dι v)) →
    ι.range = Subgroup.closure {u | ∃ x : L, u.val = NormedSpace.exp (adL x)} := by sorry
end OMA.S_mo_337933
