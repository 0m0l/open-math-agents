import Mathlib
/-! # Dimension of Laplacian eigenspaces along a smooth 1-parameter family of metrics
https://mathoverflow.net/questions/458692

Spectral formulation: use continuity of the ordered Laplace eigenvalues of a smooth
metric family, and encode listing with multiplicity by an independent eigenbasis
with one vector per index. The linear space intended by the union is its span.
-/
namespace OMA.S_mo_458692
open Filter Topology
noncomputable def eig {V : Type*} [AddCommGroup V] [Module ℝ V]
    (l : ℕ → ℝ) (v : ℕ → V) (i : ℕ) : Submodule ℝ V :=
  Submodule.span ℝ (v '' {a | l a = l i})
theorem main : ∀ {V : Type*} [AddCommGroup V] [Module ℝ V]
    (l : ℝ → ℕ → ℝ) (v : ℝ → ℕ → V) (j k : ℕ),
    0 < j → j ≤ k → l 0 j = l 0 k → l 0 (j-1) < l 0 j →
    (∀ i, ContinuousAt (fun t => l t i) 0) →
    (∀ t, Monotone (l t)) → (∀ t, LinearIndependent ℝ (v t)) →
    ∀ᶠ t in 𝓝 (0 : ℝ), Module.finrank ℝ ↥(⨆ i : Fin j, eig (l t) (v t) i : Submodule ℝ V) = j := by sorry
end OMA.S_mo_458692
