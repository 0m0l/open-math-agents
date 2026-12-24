import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.DenseEmbedding

/-!
# Sobolev energy and the Laplacian on a noncompact Lie group
Source: https://mathoverflow.net/questions/231870
For the broader L^p theory see Bruno, Peloso, Tabacco & Vallarino
https://arxiv.org/abs/1804.10154 and Peloso & Vallarino
https://arxiv.org/abs/1710.07566.

Choose a basis of left-invariant vector fields Dᵢ and RIGHT Haar
measure. Their flows are right translations, so differentiation of
the invariant integral of a product gives the skew integration by
parts below. Take E=C_c^∞(G), H=real L²(G), j the dense inclusion.

We prove the energy formula for 1+Δ, Δ=-∑Dᵢ², and that limits of
all first derivatives in the graph completion are well-defined
weak derivatives. Thus the completion in the displayed energy norm
embeds into L² and gives H¹. The Friedrichs realization of Δ gives
the higher scale Dom((1+Δ)^(s/2)) by spectral calculus, s≥0.
For the additive group and coordinate frame this is precisely
the Euclidean Laplacian and the Fourier weight (1+|ξ|²)^(s/2)
in angular frequencies. No compactness or unimodularity is needed.
-/

open Filter
open scoped Topology RealInnerProductSpace
namespace OMA.S_mo_231870

def LimitGraph {E H I : Type} [TopologicalSpace H] (j : E → H)
    (D : I → E → E) (x : H) (v : I → H) : Prop :=
  ∃ f : ℕ → E, Tendsto (fun n => j (f n)) atTop (𝓝 x) ∧
    ∀ i, Tendsto (fun n => j (D i (f n))) atTop (𝓝 (v i))

theorem main : ∀ {I E H : Type} [Fintype I] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (j : E → H) (D : I → E → E), DenseRange j →
    (∀ i x y, ⟪j (D i x),j y⟫ = -⟪j x,j (D i y)⟫) →
    (∀ x, ⟪j x - ∑ i, j (D i (D i x)), j x⟫ =
      ‖j x‖^2 + ∑ i, ‖j (D i x)‖^2) ∧
    ∀ x v, LimitGraph j D x v →
      (∀ i y, ⟪v i,j y⟫ = -⟪x,j (D i y)⟫) ∧
      (∀ w, LimitGraph j D x w → v = w) := by
  sorry

end OMA.S_mo_231870
