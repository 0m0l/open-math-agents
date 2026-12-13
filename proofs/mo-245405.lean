import OMAStatements.S_mo_245405
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_245405.main := by
  refine ⟨?_, fun α β γ s a f g => ⟨Multiset.singleton_bind _ _,
    (Multiset.bind_singleton s (fun x => x)).trans (Multiset.map_id' s), Multiset.bind_assoc⟩⟩
  rintro ⟨join, h1, h2⟩
  have hp := (h1 [true, false] [false, true]).2 (List.Perm.swap true false [])
  rw [h2] at hp
  simp at hp
