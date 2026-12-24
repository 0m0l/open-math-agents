import OMAStatements.S_mo_390216

open OMA.S_mo_390216

theorem OMA.solution : type_of% @OMA.S_mo_390216.main := by
  intro a b ha hb ha0 hb0 hlt
  refine ⟨fun p => a p.1 + (b p.1 - a p.1) * p.2, ?_, ?_, ?_⟩
  · exact (ha.comp continuous_fst).add
      (((hb.comp continuous_fst).sub (ha.comp continuous_fst)).mul continuous_snd)
  · intro x
    simp [ha0, hb0]
  · intro t
    refine ⟨by simp, by ring, ?_⟩
    have hc : b t - a t ≠ 0 := ne_of_gt (sub_pos.mpr (hlt t))
    constructor
    · intro x y h
      exact mul_left_cancel₀ hc (add_left_cancel h)
    · intro y
      refine ⟨(y - a t) / (b t - a t), ?_⟩
      change a t + (b t - a t) * ((y - a t) / (b t - a t)) = y
      field_simp
      <;> ring
