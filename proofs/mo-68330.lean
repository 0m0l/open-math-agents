import OMAStatements.S_mo_68330

open OMA.S_mo_68330

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_68330.main) := by
  intro h
  let ρ : Representation ℤ (Equiv.Perm (Fin 2)) (Fin 2 → ℤ) :=
    { toFun := fun g =>
        { toFun := fun f i => f (g.symm i)
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      map_one' := by ext f i; rfl
      map_mul' := by intros; ext f i; rfl }
  obtain ⟨d, V, W, A, e, he⟩ := h _ _ ρ
  let g : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let m : Fin 2 → ℤ := fun i => i.val
  have hs : ρ g m 0 = 1 := by
    change m ((Equiv.swap (0 : Fin 2) 1).symm 0) = 1
    rw [Equiv.symm_swap, Equiv.swap_apply_left]
    rfl
  have hm : m 0 = 0 := rfl
  have H := he g m
  unfold orientationAction at H
  split at H
  · have H0 := congrFun (e.injective H) 0
    simp [hs, hm] at H0
  · rw [← map_neg] at H
    have H0 := congrFun (e.injective H) 0
    simp [hs, hm] at H0
