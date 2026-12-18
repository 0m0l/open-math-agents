import OMAStatements.S_mo_481299
import Mathlib.Data.Set.Defs

open OMA.S_mo_481299

theorem OMA.solution : type_of% @OMA.S_mo_481299.main := by
  intro α r s
  constructor
  · intro hacc
    induction hacc with
    | intro x _ ih =>
      rintro ⟨X, hxX, hdesc⟩
      obtain ⟨z, hzX, hzx⟩ := hdesc x hxX
      exact ih z hzx ⟨X, hzX, hdesc⟩
  · intro hno
    exact Classical.byContradiction fun hnot =>
      hno ⟨{y : α | ¬ Acc r y}, hnot, fun y hy =>
        Classical.byContradiction fun hmin =>
          hy (Acc.intro y fun z hzy =>
            Classical.byContradiction fun hznot =>
              hmin ⟨z, hznot, hzy⟩)⟩
