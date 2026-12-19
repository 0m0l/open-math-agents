import OMAStatements.S_mo_265143

open OMA.S_mo_265143 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265143.main) := by
  intro h
  let e (i j : Fin 3) := decide (j = i)
  let B := Finset.univ.image e
  have hbound := h 3 2 B (by decide) (by decide) (e 0) (by decide) (by decide)
  have hz : (Z B (e 0) 1).card = 2 := by decide
  have hw : wt (e 0) = 1 := by decide
  have hs : (B.erase (e 0)).sup wt = 1 := by decide
  norm_num [hz, hw, hs] at hbound
