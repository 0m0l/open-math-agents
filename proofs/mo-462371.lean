import OMAStatements.S_mo_462371
import Mathlib.LinearAlgebra.Span.Basic

theorem OMA.solution : type_of% @OMA.S_mo_462371.main := by
  intro R M N _ _ _ _ _ π hπ
  have hr (S : Submodule R N) : S ≤ LinearMap.range π := by
    rw [LinearMap.range_eq_top.mpr hπ]
    exact le_top
  let e : Submodule R N ≃o {L : Submodule R M // LinearMap.ker π ≤ L} :=
    { toFun := fun S => ⟨S.comap π, LinearMap.ker_le_comap π⟩
      invFun := fun L => L.val.map π
      left_inv := fun S => Submodule.map_comap_eq_self (hr S)
      right_inv := fun L => Subtype.ext (Submodule.comap_map_eq_self L.property)
      map_rel_iff' := by
        intro S T
        change S.comap π ≤ T.comap π ↔ S ≤ T
        rw [← Submodule.map_le_iff_le_comap, Submodule.map_comap_eq_self (hr S)] }
  exact ⟨e, fun _ => rfl, fun _ => rfl⟩
