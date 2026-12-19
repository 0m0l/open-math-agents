import OMAStatements.S_mo_51819

open OMA.S_mo_51819

theorem OMA.solution : type_of% @OMA.S_mo_51819.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro L inst r h
    have all_le (y z : L) : y ≤ z :=
      le_trans le_sup_right ((h (r y z) y z).mpr le_rfl)
    exact ⟨fun a b => le_antisymm (all_le a b) (all_le b a)⟩
  · refine ⟨fun y z => y → z, ?_⟩
    intro x y z
    change (x ∧ y → z) ↔ (x → y → z)
    exact ⟨fun h hx hy => h ⟨hx, hy⟩, fun h hxy => h hxy.1 hxy.2⟩
  · rintro ⟨r, h⟩
    have hh : r 0 0 + 1 ≤ r 0 0 :=
      (h (r 0 0 + 1) 0 0).mp (by simp)
    omega
