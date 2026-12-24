import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Duality of local and compactly supported Sobolev spaces
Source: https://mathoverflow.net/questions/477409
An alternative to the parametrix proof cited there (Shubin, 2001).

Use bilinear distributional pairings for complex scalars. X and Y are
H^s_loc and H^s_comp respectively, Z and W are H^(-s)_comp and H^(-s)_loc.
We prove the two identifications of continuous linear functionals. We make
no assertion about a particular topology on either dual.

The hypotheses describe the usual chart operations, for any real order s.
Use a locally finite relatively compact refinement with partition φᵢ
and slightly larger locally finite cutoffs ψᵢ equal to one on supp φᵢ.
H is Euclidean H^s. A and D localize by φᵢ into H, B and E transplant
back using ψᵢ. Their partial sums reconstruct a distribution locally,
and stabilize on compact supports. Bᵢ uᵢ escapes every compact set, for
arbitrary input uᵢ. These facts use the seminorm and final topologies.
For the compact support norm sum over the active partition supports:
local finiteness of the supports need not give a last chart meeting K.

F and G are the natural pairings, separately continuous by Euclidean
Sobolev duality, cutoffs and coordinate changes, and separated by smooth
compact tests. U and V transpose single chart localizations, i.e. pull
back a Euclidean dual element, including the density factor, and multiply
by φᵢ. They are compactly supported. Arbitrary such terms sum locally
in W by local finiteness. These local inputs require no global duality.

The key extra step for X is to prove that a continuous functional kills
the entire range of Bᵢ for all sufficiently large i, uniformly in the
chart input. Hence the representing distribution really is compact.
-/

open Filter Finset
open scoped Topology

namespace OMA.S_mo_477409

theorem main : ∀ {H X Y Z W : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    (A : ℕ → X →L[ℂ] H) (B : ℕ → H →L[ℂ] X)
    (D : ℕ → Y →L[ℂ] H) (E : ℕ → H →L[ℂ] Y)
    (F : Z →ₗ[ℂ] (X →L[ℂ] ℂ)) (G : W →ₗ[ℂ] (Y →L[ℂ] ℂ))
    (U : ℕ → (H →L[ℂ] ℂ) → Z) (V : ℕ → (H →L[ℂ] ℂ) → W),
    (∀ x, Tendsto (fun m => ∑ i ∈ range m, B i (A i x)) atTop (𝓝 x)) →
    (∀ y, ∀ᶠ m in atTop, ∑ i ∈ range m, E i (D i y) = y) →
    (∀ u : ℕ → H, Tendsto (fun i => B i (u i)) atTop (𝓝 0)) →
    (∀ i g x, F (U i g) x = g (A i x)) →
    (∀ i g y, G (V i g) y = g (D i y)) →
    (∀ g : ℕ → H →L[ℂ] ℂ, ∃ w, Tendsto (fun m => ∑ i ∈ range m, V i (g i)) atTop (𝓝 w)) →
    (∀ y, Continuous (fun w => G w y)) →
    (∀ z, (∀ x, F z x = 0) → z = 0) → (∀ w, (∀ y, G w y = 0) → w = 0) →
    Function.Bijective F ∧ Function.Bijective G := by
  sorry

end OMA.S_mo_477409
