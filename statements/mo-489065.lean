import Mathlib

/-!
# A continuous global section of a submersion can be approximated by smooth global sections

Source: https://mathoverflow.net/questions/489065 (Akerbeltz, 8 March 2025)
Credit: @sobrien032

> Let $p:M\rightarrow N$ be a smooth submersion between two smooth
> manifolds, such that
> there exists a continuous global section $f:N\rightarrow M$ of it
> (meaning $p\circ f=\text{Id}_N$). Then there always exists a smooth
> global section $g:N\rightarrow M$ that is sufficiently close to $f$ in
> the strong topology of $\mathcal C^0(N,M)$.

`main` states that each continuous section can be approximated arbitrarily closely by smooth sections.

Conventions
* Smooth manifolds have their usual finite-dimensional, real, Hausdorff, second-countable,
  boundaryless meaning, with identity models on their model spaces. The index `∞` means C^∞.
* The smooth submersion condition uses Mathlib's `IsSubmersionAt` at every point. In finite
  dimensions its local projection form is equivalent to smoothness and surjectivity of the
  differential at each point, by the submersion theorem.
* `Function.LeftInverse p f` means `p (f x) = x` for every `x : N`, and similarly for `g`.
* Strong C⁰ closeness uses the graph description of the Whitney C⁰ topology. For every open
  `W ⊆ N × M` containing the graph of `f`, the graph of `g` must lie in `W`.
* The suggested use of partitions of unity concerns the proof method. The section identity
  encodes fiber preservation, and `g : N → M` gives the global domain.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_489065

theorem main :
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
      (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
        [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      (N : Type*) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
        [ChartedSpace B N] [IsManifold 𝓘(ℝ, B) ∞ N]
      (p : M → N), (∀ m, Manifold.IsSubmersionAt 𝓘(ℝ, E) 𝓘(ℝ, B) ∞ p m) →
      ∀ f : N → M, Continuous f → Function.LeftInverse p f →
      ∀ W : Set (N × M), IsOpen W → (∀ x, (x, f x) ∈ W) →
      ∃ g : N → M, ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, E) ∞ g ∧ Function.LeftInverse p g ∧
        ∀ x, (x, g x) ∈ W := by
  sorry

end OMA.S_mo_489065
