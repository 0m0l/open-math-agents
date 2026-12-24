import Mathlib

/-!
# Infinite Galois correspondence according to Artin

Source: https://mathoverflow.net/questions/62724
Credit: @marcusbuffett

Compactness is for pointwise convergence on the discrete field. Start
with an arbitrary field and a compact group of field automorphisms.
The fixed field gives a Galois extension, recovers the original group
as the full group over that field, and gives the Krull correspondence.
-/

namespace OMA.S_mo_62724

def PointwiseCompact (L : Type*) [Field L] (H : Subgroup (L ≃+* L)) : Prop :=
  letI : TopologicalSpace L := ⊥
  IsCompact (Set.range fun g : H => (g.val : L → L))

theorem main : ∀ (L : Type*) [Field L] (H : Subgroup (L ≃+* L)),
    PointwiseCompact L H →
    let K := FixedPoints.subfield H L
    IsGalois K L ∧
      (∀ g : L ≃ₐ[K] L, g.toRingEquiv ∈ H) ∧
      Nonempty (IntermediateField K L ≃o
        (ClosedSubgroup (L ≃ₐ[K] L))ᵒᵈ) := by
  sorry

end OMA.S_mo_62724
