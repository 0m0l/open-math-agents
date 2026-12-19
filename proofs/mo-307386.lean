import OMAStatements.S_mo_307386
import Mathlib

open CategoryTheory HomotopicalAlgebra Limits SSet.modelCategoryQuillen in
theorem OMA.solution : type_of% @OMA.S_mo_307386.main := by
  intro X _ R adj hX A B i _ hi f
  obtain ⟨K, hK, s, r, hsr⟩ := hX
  have hfib : HomotopicalAlgebra.fibrations SSet (terminal.from K) := hK.mem
  have hl : HasLiftingProperty (OMA.S_mo_307386.diagonal.map i) (terminal.from K) := hi _ hfib
  have sq : CommSq ((adj.homEquiv A K).symm (f ≫ s)) (OMA.S_mo_307386.diagonal.map i)
      (terminal.from K) (terminal.from _) := ⟨by simp⟩
  refine ⟨adj.homEquiv B K sq.lift ≫ r, ?_⟩
  rw [← Category.assoc, ← adj.homEquiv_naturality_left, sq.fac_left]
  simp [hsr]
