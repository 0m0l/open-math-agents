import OMAStatements.S_mo_159418

open OMA.S_mo_159418

namespace OMA.P_mo_159418

def heights (a b c : ℤ) (i : Facet) : ℤ :=
  match i.val with
  | 6 => a
  | 7 => b
  | 8 => c
  | _ => 10

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem modelX : isSmoothModel (heights 16 18 25) = true := by
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem modelY : isSmoothModel (heights 18 16 27) = true := by
  rfl

end OMA.P_mo_159418

open OMA.P_mo_159418

theorem OMA.solution : type_of% @OMA.S_mo_159418.main := by
  refine ⟨heights 16 18 25, heights 18 16 27, (2, 6, 8), (7, 8, 0), 2, 1,
    modelX, modelY, ?_, ?_, by decide, by decide, ?_, by decide⟩
  · rfl
  · rfl
  · rfl
