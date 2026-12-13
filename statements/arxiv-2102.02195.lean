import Mathlib

/-!
# Maximal rank of iterates of nondegenerate holomorphic endomorphisms

Leandro Arosio and Finnur Lárusson, *Dynamics of generic endomorphisms of Oka-Stein
manifolds*, Lemma 1.
https://arxiv.org/abs/2102.02195

Use the dense local biholomorphism locus formulation of nondegeneracy from the
paper. Each positive iterate is locally biholomorphic on an open dense set,
so its manifold derivative has maximal rank there.
-/

open Set Function
open scoped Manifold ContDiff

namespace OMA.S_arxiv_2102_02195

theorem main :
    ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓘(ℂ, E)) ω M]
    (g : M → M), ContMDiff (𝓘(ℂ, E)) (𝓘(ℂ, E)) ω g →
    Dense {x | IsLocalDiffeomorphAt (𝓘(ℂ, E)) (𝓘(ℂ, E)) ω g x} →
    ∀ m : ℕ, 1 ≤ m →
    ∃ V : Set M, IsOpen V ∧ Dense V ∧
      ∀ x ∈ V, Function.Bijective (mfderiv (𝓘(ℂ, E)) (𝓘(ℂ, E)) (g^[m]) x) := by
  sorry

end OMA.S_arxiv_2102_02195
