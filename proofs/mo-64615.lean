import OMAStatements.S_mo_64615

open OMA.S_mo_64615

namespace OMA.P_mo_64615

def dual {K D : Type} [CommGroup K] [TopologicalSpace K]
    [CommMonoid D] [TopologicalSpace D] [ContinuousMul D]
    (e : K ≃* K) (he : Continuous e) (hinv : Continuous e.symm) :
    MulAut (ContinuousMonoidHom K D) where
  toFun χ := χ.comp ⟨e.toMonoidHom, he⟩
  invFun χ := χ.comp ⟨e.symm.toMonoidHom, hinv⟩
  left_inv χ := ContinuousMonoidHom.ext fun k =>
    congrArg χ (e.apply_symm_apply k)
  right_inv χ := ContinuousMonoidHom.ext fun k =>
    congrArg χ (e.symm_apply_apply k)
  map_mul' χ ψ := ContinuousMonoidHom.ext fun k => rfl

end OMA.P_mo_64615

theorem OMA.solution : type_of% @OMA.S_mo_64615.main := by
  intro K _ _ _ α β F hα hαinv hβ hβinv hF hFinv
  exact ⟨OMA.P_mo_64615.dual α hα hαinv, OMA.P_mo_64615.dual β hβ hβinv,
    OMA.P_mo_64615.dual F hF hFinv, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun h χ => ContinuousMonoidHom.ext fun k => congrArg χ (h k)⟩
