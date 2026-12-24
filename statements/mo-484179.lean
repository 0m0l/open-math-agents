import Mathlib

/-! Source: https://mathoverflow.net/questions/484179 -/

namespace OMA.S_mo_484179

open Set Topology

/-- The powerset of any topological space has a functorial topology generated
by the conditions of being contained in an open set and meeting an open set.
At compact subsets its neighborhoods agree with those from the Hausdorff
uniformity whenever the ambient space has a compatible uniformity. -/
theorem main : ∀ (X : Type) [tX : TopologicalSpace X],
    ∃ T : TopologicalSpace (Set X),
      T = TopologicalSpace.generateFrom
        (powerset '' {U : Set X | IsOpen U} ∪
          (fun U : Set X => {S | (S ∩ U).Nonempty}) '' {U | IsOpen U}) ∧
      (∀ (Y : Type) [tY : TopologicalSpace Y] (f : X → Y), Continuous f →
        @Continuous (Set X) (Set Y) T (.vietoris Y) (f '' ·)) ∧
      ∀ (u : UniformSpace X), u.toTopologicalSpace = tX →
        ∀ K : Set X, IsCompact K →
          @nhds (Set X) (@UniformSpace.hausdorff X u).toTopologicalSpace K =
            @nhds (Set X) T K := by sorry

end OMA.S_mo_484179
