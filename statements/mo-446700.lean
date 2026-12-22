import Mathlib

/-!
# Monodromy action on homogeneous spaces

Source: https://mathoverflow.net/questions/446700

The question asks whether the monodromy of `G/H → BH → BG` gives an action of
`π₁(BG) ≅ π₀(G)` on the homotopy groups of `G/H` by lifting a component of
the Lie group `G` to an element and applying left translation.

We formalize the claim on the homotopy groups with the fixed basepoint `1H`:
for every component, some representative acts by a translation whose
unpointed homotopy class admits a basepoint-preserving representative.
This allows a homotopy before taking the induced map on based homotopy groups.
The bundle setting uses a closed embedded Lie subgroup `H`. The unpointed
monodromy formula uses the endpoint convention in which a loop lifted from
`e` to `eg` acts by left translation by `g`.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_446700

/-- Left translation on the space of left cosets of a subgroup. -/
def leftTranslation {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (H : Subgroup G) (g : G) : C(G ⧸ H, G ⧸ H) :=
  ⟨fun x => g • x, continuous_const_smul g⟩

/-- Each component's translation can be represented by a self-map fixing the identity coset. -/
theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (G : Type) [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace E G]
      [LieGroup 𝓘(ℝ, E) ∞ G] (H : Subgroup G) (_hH : IsClosed (H : Set G)),
    letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
    ∀ c : ZerothHomotopy G, ∃ g : G, ZerothHomotopy.mk g = c ∧
      ∃ f : C(G ⧸ H, G ⧸ H),
        f (QuotientGroup.mk (1 : G)) = QuotientGroup.mk (1 : G) ∧
        (leftTranslation H g).Homotopic f := by
  sorry

end OMA.S_mo_446700
