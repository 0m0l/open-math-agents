import Mathlib

/-! # Compatibility of Kirillov-Kostant-Souriau form and Killing form
https://mathoverflow.net/questions/323013

After identifying the coadjoint point with `x` via the Killing form, the tangent
space to the orbit is the range of `ad x`. Using `[x,a]` instead of `[a,x]`
negates both tangent generators and hence leaves the KKS pairing unchanged.
-/
namespace OMA.S_mo_323013

theorem main : ∀ (L : Type*) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsSemisimple ℝ L] (f : Module.Dual ℝ L),
    ∃ x : L, killingForm ℝ L x = f ∧
      ∃ ω : LinearMap.BilinForm ℝ (LinearMap.range (LieAlgebra.ad ℝ L x)),
        ω.IsAlt ∧ ω.Nondegenerate ∧ ∀ a b : L,
          ω ((LieAlgebra.ad ℝ L x).rangeRestrict a) ((LieAlgebra.ad ℝ L x).rangeRestrict b) = f ⁅a,b⁆ ∧
          f ⁅a,b⁆ = killingForm ℝ L ⁅x,a⁆ b := by sorry

end OMA.S_mo_323013
