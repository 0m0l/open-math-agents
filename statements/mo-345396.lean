import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.Homeomorph.Lemmas

/-!
Source: https://mathoverflow.net/questions/345396
Credit: @Kay0k1

Rigidity obstruction for a shape model structure on a category containing
Stone spaces. Degree zero sheaf cohomology with constant coefficients
Z/2 is the group of clopens under symmetric difference (take the fiber
of one). Pullback is preimage. For a continuous map of compact Hausdorff
totally disconnected spaces, injectivity on this group is equivalent
to surjectivity of the map, and surjectivity on it to injectivity of
the map. Thus any proposed weak equivalence between these spaces that
preserves this cohomology is already a homeomorphism. This treats
individual maps, not zigzags through general spaces or the Polish circle.
-/

namespace OMA.S_mo_345396

open Set

def HZero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f) :
    {s : Set Y // IsClopen s} → {s : Set X // IsClopen s} :=
  fun s => ⟨f ⁻¹' s.val, s.property.preimage hf⟩

theorem main :
    ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
      [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
      [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y]
      (f : X → Y) (hf : Continuous f),
      (Function.Injective (HZero f hf) ↔ Function.Surjective f) ∧
      (Function.Surjective (HZero f hf) ↔ Function.Injective f) ∧
      (Function.Bijective (HZero f hf) ↔ ∃ e : X ≃ₜ Y, ⇑e = f) := by
  sorry

end OMA.S_mo_345396
