import OMAStatements.S_mo_275039
import Mathlib

open Set Matrix OMA.S_mo_275039

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_275039.main) := by
  rintro ⟨n, hn, hd, hne, A, _, _, _, h⟩
  apply h univ 0 id id isOpen_univ (fun _ _ _ _ _ _ _ => Set.mem_univ _)
  refine ⟨contDiff_id.contDiffOn, contDiff_id.contDiffOn, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
  intro x hx
  simp
