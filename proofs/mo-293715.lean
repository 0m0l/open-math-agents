import OMAStatements.S_mo_293715

open OMA.S_mo_293715

theorem OMA.solution : type_of% @OMA.S_mo_293715.main := by
  intro M _
  constructor
  · intro h x
    obtain ⟨⟨a, y⟩, hp⟩ := h.2 (x, 1)
    have ha : a = x := congrArg Prod.fst hp
    subst a
    have hxy : x * y = 1 := congrArg Prod.snd hp
    have he : shear (x, y * x) = shear (x, 1) := by
      simp [shear, ← mul_assoc, hxy]
    exact ⟨y, hxy, congrArg Prod.snd (h.1 he)⟩
  · intro h
    constructor
    · rintro ⟨x, y⟩ ⟨a, z⟩ hp
      have ha : x = a := congrArg Prod.fst hp
      subst a
      have hm : x * y = x * z := congrArg Prod.snd hp
      obtain ⟨b, _, hbx⟩ := h x
      have hy : y = z := by
        simpa only [← mul_assoc, hbx, one_mul] using congrArg (fun t => b * t) hm
      subst z
      rfl
    · rintro ⟨x, z⟩
      obtain ⟨b, hxb, _⟩ := h x
      exact ⟨(x, b * z), by simp [shear, ← mul_assoc, hxb]⟩
