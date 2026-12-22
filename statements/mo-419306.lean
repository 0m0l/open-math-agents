import Mathlib

/-!
# Smooth path lifting for a compact Lie group quotient

Source: https://mathoverflow.net/questions/419306

Let a compact Lie group G act smoothly and freely on a smooth manifold M.
Equip the orbit space with its smooth manifold structure for which the canonical
projection π is a surjective submersion. Every smooth path γ on a compact real
interval has a smooth lift η on the same interval with π (η t) = γ t there.

The interval is a nonempty closed interval [a,b], including a singleton.
Paths are represented by total functions with smoothness and equality required
only on [a,b]. Values off the interval have no role. The projection has the
quotient topology and the supplied manifold charts make it a submersion at
each point. Its surjectivity follows from the orbit quotient construction.
-/

open scoped Manifold ContDiff
open Set

namespace OMA.S_mo_419306

/-- The canonical map to the orbit quotient. -/
def orbitProjection (G M : Type*) [Group G] [MulAction G M] :
    M → MulAction.orbitRel.Quotient G M :=
  Quotient.mk (MulAction.orbitRel G M)

theorem main :
    ∀ (EG EM EB G M : Type*)
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
    [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
    [MulAction G M] [ContMDiffSMul 𝓘(ℝ, EG) 𝓘(ℝ, EM) ∞ G M]
    [T2Space (MulAction.orbitRel.Quotient G M)]
    [SecondCountableTopology (MulAction.orbitRel.Quotient G M)]
    [ChartedSpace EB (MulAction.orbitRel.Quotient G M)]
    [IsManifold 𝓘(ℝ, EB) ∞ (MulAction.orbitRel.Quotient G M)]
    (_free : ∀ (g : G) (x : M), g • x = x → g = 1)
    (hπ : ∀ x : M, Manifold.IsSubmersionAt 𝓘(ℝ, EM) 𝓘(ℝ, EB) ∞ (orbitProjection G M) x)
    (a b : ℝ) (_hab : a ≤ b) (γ : ℝ → MulAction.orbitRel.Quotient G M)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EB) ∞ γ (Icc a b)),
    ∃ η : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EM) ∞ η (Icc a b) ∧
      ∀ t ∈ Icc a b, orbitProjection G M (η t) = γ t := by
  sorry

end OMA.S_mo_419306
