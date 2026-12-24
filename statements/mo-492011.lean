import Mathlib

/-!
# Are admissible topological rings compactly generated?

Source: https://mathoverflow.net/questions/492011/generalization-of-formal-schemes

We formalize the second question as the claim that the underlying space of every
admissible commutative unital topological ring is compactly generated. The first
question asks for a generalization without specifying its required properties.

Admissibility uses the convention of https://stacks.math.columbia.edu/tag/07E8:
the additive uniformity is complete and the topology is Hausdorff and has a
basis of ideals at zero. There is an open ideal whose powers are eventually
contained in every neighbourhood of zero. The powers need not be open.
Compact generation is a property of the underlying topological space.
-/

open Filter Topology

namespace OMA.S_mo_492011

/-- Admissibility for a commutative unital topological ring. -/
def Admissible (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] : Prop :=
  T2Space R ∧
  @CompleteSpace R (IsTopologicalAddGroup.rightUniformSpace R) ∧
  (∀ U ∈ 𝓝 (0 : R), ∃ J : Ideal R, IsOpen (J : Set R) ∧ (J : Set R) ⊆ U) ∧
  ∃ I : Ideal R, IsOpen (I : Set R) ∧
    ∀ U ∈ 𝓝 (0 : R), ∃ n : ℕ, (↑(I ^ n) : Set R) ⊆ U

theorem main : ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R],
    Admissible R → CompactlyGeneratedSpace R := by
  sorry

end OMA.S_mo_492011
