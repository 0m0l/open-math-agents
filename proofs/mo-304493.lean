import OMAStatements.S_mo_304493

/-!
Source: https://mathoverflow.net/questions/304493
Credit: @Kay0k1

Cotangent tangent-space model over any field, including nonarchimedean fields. The canonical evaluation pairing is alternating and nondegenerate on a vector space with separating dual. No rigid sheaf construction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_304493.main := by
  intro K V _ _ _ sep w
  refine ⟨fun a => sub_self _, ?_⟩
  rintro ⟨x,f⟩ h
  have hx := sep x (fun g => by simpa [w] using h (0,g))
  have hf : f = 0 := by
    ext y
    simpa [w] using h (y,0)
  simp [hx,hf]
