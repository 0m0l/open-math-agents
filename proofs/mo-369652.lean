import OMAStatements.S_mo_369652

open OMA.S_mo_369652

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369652.main) := by
  classical
  intro h
  let root : ℤ × ℤ := (0, 0)
  let candidates : Finset (ℤ × ℤ) :=
    {(-2,0),(-1,-1),(-1,0),(-1,1),(-1,2),(0,-2),(0,-1),(0,0),
      (0,2),(1,-2),(1,-1),(1,0),(1,1),(2,-1),(2,0)}
  let outer : Finset (ℤ × ℤ) :=
    {(-2,0),(-1,-1),(-1,1),(-1,2),(0,-2),(0,2),(1,-2),(1,1),(2,-1),(2,0)}
  have hc : (neighbors root).biUnion neighbors = candidates := by decide
  have hs : secondShell root ⊆ outer := by
    intro v hv
    have hv' := Finset.mem_filter.mp hv
    rw [hc] at hv'
    have hd := hv'.2
    have hm := hv'.1
    simp only [candidates, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | decide
      | exfalso
        have hn := (SimpleGraph.edist_eq_two_iff.mp hd)
        first
        | exact hn.1 rfl
        | apply hn.2.1
          norm_num [root, tilingGraph, upwardEdge]
  have hn := Finset.card_le_card hs
  have ho : outer.card = 10 := by decide
  have hp : proposedDistanceTwo 5 1 faceSizes = 12 := by decide
  have he := h root
  rw [ho] at hn
  rw [hp] at he
  omega
