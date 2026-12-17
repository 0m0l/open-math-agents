import OMAStatements.S_mo_358820
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_358820.main := by
  intro R _ n g
  refine ⟨PUnit, fun _ => 1, ?_, fun _ => ?_⟩
  · unfold OMA.S_mo_358820.IsZariskiCover
    rw [Ideal.eq_top_iff_one]
    exact Ideal.subset_span ⟨PUnit.unit, rfl⟩
  · obtain ⟨g0, rfl⟩ := ProjGenLinGroup.mk_surjective g
    exact ⟨GeneralLinearGroup.map _ g0, (ProjGenLinGroup.map_mk _ g0).symm⟩
