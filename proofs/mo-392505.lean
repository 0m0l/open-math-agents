import OMAStatements.S_mo_392505

open OMA.S_mo_392505

private theorem rearrange {M : Type} [AddCommGroup M] (a b c d : M) :
    a + b = c + d ↔ a - c = d - b := by
  rw [sub_eq_sub_iff_add_eq_add,add_comm d c]

theorem OMA.solution : type_of% @OMA.S_mo_392505.main := by
  intro K _
  constructor
  · rintro A B C D _ _ _ _ _ _ _ _ d e f g v w h k hf hv ⟨ha,hb⟩ ⟨kc,kz⟩
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
    · intro a
      change f (h (d a)) - k (g (d a)) = 0
      rw [ha,← hf,kc,sub_self]
    · intro b
      change e (f (h b) - k (g b)) = 0
      rw [map_sub,hf,hb,kz,sub_self]
    · intro c
      change v (k (e c)) - h (w (e c)) = 0
      rw [kc,← hv,ha,sub_self]
    · intro z
      change d (v (k z) - h (w z)) = 0
      rw [map_sub,hv,kz,hb,sub_self]
    intro u t
    simp only [Witness,Descends,Coherent,LinearMap.add_apply,map_add,ha,hb,kc,kz,
      add_eq_left,rearrange]
  · refine ⟨LinearMap.id,LinearMap.id,0,0,LinearMap.id,0,?_,?_,?_⟩
    · simp [Witness]
    · simp [Witness]
    · intro h
      have bad := h.1 1
      exact one_ne_zero bad
