import OMAStatements.S_mo_328668

open OMA.S_mo_328668

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328668.main) := by
  intro h
  obtain ⟨D, hD⟩ := h (ZMod 2 × ZMod 2)
  have h1 := hD (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2))
    (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)) (1, 0)
  have h2 := hD (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2))
    (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)) (0, 1)
  have h3 := hD (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2))
    (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)) (1, 1)
  have hadd : ((1 : ZMod 2), (1 : ZMod 2)) = (1, 0) + (0, 1) := by
    ext <;> simp
  rw [hadd, map_add, h1, h2] at h3
  simp at h3
