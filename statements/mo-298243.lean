import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-! Source: https://mathoverflow.net/questions/298243 -/

namespace OMA.S_mo_298243

open CategoryTheory HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

/-- The matching map of the bisimplicial mapping object of a Kan complex is a Kan fibration. -/
theorem main : ∀ (Y : SSet) [SSet.KanComplex Y] (n : ℕ),
    Fibration ((MonoidalClosed.pre (∂Δ[n]).ι).app Y) := by sorry

end OMA.S_mo_298243
