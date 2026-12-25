import OMAStatements.S_mo_264017
import Mathlib

namespace OMA.P_mo_264017

open OMA.S_mo_264017

private lemma dp_refl_0 : IsSmoothReflexive [(1, 0), (0, 1), (-1, -1)] := by
  refine ⟨by decide, by decide, fun i => ?_⟩
  fin_cases i
  · exact ⟨(-1, -1), by decide⟩
  · exact ⟨(2, -1), by decide⟩
  · exact ⟨(-1, 2), by decide⟩

private lemma dp_refl_1 : IsSmoothReflexive [(1, 0), (0, 1), (-1, 0), (0, -1)] := by
  refine ⟨by decide, by decide, fun i => ?_⟩
  fin_cases i
  · exact ⟨(-1, -1), by decide⟩
  · exact ⟨(1, -1), by decide⟩
  · exact ⟨(1, 1), by decide⟩
  · exact ⟨(-1, 1), by decide⟩

private lemma dp_refl_2 : IsSmoothReflexive [(1, 0), (0, 1), (-1, 0), (-1, -1)] := by
  refine ⟨by decide, by decide, fun i => ?_⟩
  fin_cases i
  · exact ⟨(-1, -1), by decide⟩
  · exact ⟨(1, -1), by decide⟩
  · exact ⟨(1, 0), by decide⟩
  · exact ⟨(-1, 2), by decide⟩

private lemma dp_refl_3 : IsSmoothReflexive [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1)] := by
  refine ⟨by decide, by decide, fun i => ?_⟩
  fin_cases i
  · exact ⟨(-1, 0), by decide⟩
  · exact ⟨(0, -1), by decide⟩
  · exact ⟨(1, -1), by decide⟩
  · exact ⟨(1, 0), by decide⟩
  · exact ⟨(-1, 2), by decide⟩

private lemma dp_refl_4 :
    IsSmoothReflexive [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)] := by
  refine ⟨by decide, by decide, fun i => ?_⟩
  fin_cases i
  · exact ⟨(-1, 0), by decide⟩
  · exact ⟨(0, -1), by decide⟩
  · exact ⟨(1, -1), by decide⟩
  · exact ⟨(1, 0), by decide⟩
  · exact ⟨(0, 1), by decide⟩
  · exact ⟨(-1, 1), by decide⟩

end OMA.P_mo_264017

theorem OMA.solution : type_of% @OMA.S_mo_264017.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro rays hr
    simp only [OMA.S_mo_264017.dpFans, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact OMA.P_mo_264017.dp_refl_0
    · exact OMA.P_mo_264017.dp_refl_1
    · exact OMA.P_mo_264017.dp_refl_2
    · exact OMA.P_mo_264017.dp_refl_3
    · exact OMA.P_mo_264017.dp_refl_4
  · intro rays hr
    simp only [OMA.S_mo_264017.dpFans, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
