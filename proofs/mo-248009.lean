import OMAStatements.S_mo_248009

theorem OMA.solution : type_of% @OMA.S_mo_248009.main := by
  intro T R S H B plusR plusS zeroR zeroS a ξ η left right cl pull eps alb ha hR hS hc hglue hcl he hal hinj
  apply hinj
  rw [he, hal]
  apply hcl
  intro t x
  have h := congrArg Prod.snd (hglue t (x, zeroR))
  simp only [OMA.S_mo_248009.changeChart, OMA.S_mo_248009.liftMap, ha, hR, hS] at h
  rw [hc (ξ t (a t x))]
  exact h
