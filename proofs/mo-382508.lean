import OMAStatements.S_mo_382508
import Mathlib
open OMA.S_mo_382508

theorem OMA.solution : type_of% @OMA.S_mo_382508.main := by
  classical
  exact ⟨fun n l u d => Finset.univ.filter (Valid l u d), fun n _ l u d => ⟨fun a => by simp, fun ⟨a, ha⟩ => ⟨PMF.uniformOfFinset (Finset.univ.filter (Valid l u d)) ⟨a, by simpa using ha⟩, fun b => (PMF.uniformOfFinset_apply _ b).trans (by congr)⟩⟩⟩
