import OMAStatements.S_mo_122751
import Mathlib

-- Problem: mo-122751
-- Upstream: https://mathoverflow.net/questions/122751
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_122751

theorem split {k A B : Type} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] {f : A →ₗ[k] B} {g : B →ₗ[k] A}
    (h : Function.Exact f g) :
    Nonempty (B ≃ₗ[k] LinearMap.range g × LinearMap.range f) := by
  obtain ⟨e⟩ := quotient_prod_linearEquiv (LinearMap.ker g)
  exact ⟨e.symm.trans (g.quotKerEquivRange.prodCongr
    (LinearEquiv.ofEq _ _ h.linearMap_ker_eq))⟩

end OMA.Aux_mo_122751

theorem OMA.solution : type_of% @OMA.S_mo_122751.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k A B _ _ _ _ _ f g h ha
    have hz (x : B) : x = 0 := by
      obtain ⟨a, rfl⟩ := (h x).mp (Subsingleton.elim _ _)
      rw [Subsingleton.elim a 0, map_zero]
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩
  · intro k A B _ _ _ _ _ f g h ha
    obtain ⟨e⟩ := OMA.Aux_mo_122751.split h
    refine ⟨Module.Finite.equiv e.symm, ?_⟩
    rw [e.finrank_eq, Module.finrank_prod, two_mul]
    exact Nat.add_le_add (LinearMap.range g).finrank_le f.finrank_range_le
  · intro k A B _ _ _ _ _ f g h hf hg
    obtain ⟨e⟩ := OMA.Aux_mo_122751.split h
    exact ⟨e.trans ((LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hg)).prodCongr
      (LinearEquiv.ofInjective f hf).symm)⟩
