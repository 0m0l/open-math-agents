import OMAStatements.S_mo_478470

open OMA.S_mo_478470

theorem OMA.solution : type_of% @OMA.S_mo_478470.main := by
  rintro ⟨C, m, ⟨u, hu, hU⟩, ⟨o, ho, hO⟩, hs, hE⟩
  obtain ⟨s, hset, hS⟩ := hs u hu
  have hcl (z : C) : Closure m u z ↔ Closure m s z :=
    ⟨fun h => h.head ((hS u).2 rfl), fun h => h.head ((hU s).2 hset)⟩
  have eq := hE u s hu hset
    ⟨⟨fun z => ⟨z.val, (hcl _).1 z.property⟩,
      fun z => ⟨z.val, (hcl _).2 z.property⟩, fun _ => rfl, fun _ => rfl⟩,
      fun _ _ => Iff.rfl⟩
  have hou := (hU o).2 ho
  exact hO o ((hS o).1 (eq ▸ hou) ▸ hou)
