import Mathlib

/-!
# Coarsest and finest reasonable topologies on the line embedding space

Source: https://mathoverflow.net/questions/447815

We answer the pointwise order question for the proposed disk test. Here
`d = 1`, the target is the real line, and no restriction or descent axioms
are imposed on topologies for different source manifolds. A smooth map of
the line into itself with nowhere-zero derivative is strictly monotone and
is a smooth embedding onto an open interval. Conversely a smooth embedding
is an immersion and has nowhere-zero derivative. A frame is the image and
nonzero derivative at zero.
-/

open scoped ContDiff

namespace OMA.S_mo_447815

def LineEmbedding := {f : ℝ → ℝ // ContDiff ℝ ∞ f ∧ ∀ x, deriv f x ≠ 0}

abbrev LineFrame := ℝ × {v : ℝ // v ≠ 0}

noncomputable def frame (f : LineEmbedding) : LineFrame :=
  (f.val 0, ⟨deriv f.val 0, f.property.2 0⟩)

noncomputable abbrev frameTopology : TopologicalSpace LineEmbedding :=
  TopologicalSpace.induced frame inferInstance

def Reasonable (T : TopologicalSpace LineEmbedding) : Prop :=
  letI : TopologicalSpace LineEmbedding := T
  ∃ e : ContinuousMap.HomotopyEquiv LineEmbedding LineFrame, ∀ f, e f = frame f

/-- Lean orders topologies with finer topologies smaller. -/
def ReasonableExtrema : Prop :=
  Reasonable frameTopology ∧
    (∀ T, Reasonable T → T ≤ frameTopology) ∧
    ¬ ∃ T, Reasonable T ∧ ∀ T', Reasonable T' → T ≤ T'

theorem main : ReasonableExtrema := by
  sorry

end OMA.S_mo_447815
