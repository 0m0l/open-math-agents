import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.Connected.Clopen

/-!
Changing J to -J. For a holomorphic line bundle L on a compact connected
complex manifold take the conjugate dual on the conjugate manifold.
A Hermitian metric identifies this with the same smooth complex line bundle.
A nonzero holomorphic section s for J precludes any nonzero holomorphic
section for this opposite structure exactly when s has a zero.

Use connected trivializing coordinate charts c i from the model into X.
In arbitrary pointwise bases (no continuity needed), write s x for the
coefficient of s and u i z for the nonzero change to a local holomorphic
frame. Thus local coefficients are s(c i z) * u i z. In the conjugate
dual write the coefficient as conj (t x). In conjugate coordinates its
local expression is conj (t(c i z) / u i z), analytic precisely when the
unconjugated quotient is analytic in the original coordinates. The result
needs no assumptions on changes of charts beyond these local tests.
-/

namespace OMA.S_mo_226247

theorem main :
    ∀ (X E ι : Type) [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
      [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      (c : ι → OpenPartialHomeomorph E X) (u : ι → E → ℂ),
    (∀ x, ∃ i, x ∈ (c i).target) →
    (∀ i, IsPreconnected (c i).source) →
    (∀ i z, z ∈ (c i).source → u i z ≠ 0) →
    ∀ s : X → ℂ,
    (∀ i, AnalyticOnNhd ℂ (fun z => s (c i z) * u i z) (c i).source) →
    (∃ x, s x ≠ 0) →
    ((∃ t : X → ℂ, (∀ i, AnalyticOnNhd ℂ (fun z => t (c i z) / u i z) (c i).source) ∧
      ∃ x, t x ≠ 0) ↔ ∀ x, s x ≠ 0) := by
  sorry

end OMA.S_mo_226247
