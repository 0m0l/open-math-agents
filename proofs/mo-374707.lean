import OMAStatements.S_mo_374707
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_374707.main := by
  intro C D _ _ F
  refine ⟨{ obj := fun p => (p.1, F.obj p.1), map := fun f => (f.1, F.map f.1),
            map_id := ?_, map_comp := ?_ }, ?_, fun _ => rfl, fun _ _ _ => HEq.rfl⟩
  · intro p
    exact Prod.ext rfl (F.map_id _)
  · intro p q r f g
    exact Prod.ext rfl (F.map_comp _ _)
  · rfl
