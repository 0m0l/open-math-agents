import OMAStatements.S_mo_408681

open OMA.S_mo_408681

theorem OMA.solution : type_of% @OMA.S_mo_408681.main := by
  intro K _ s t F l
  constructor
  · intro h
    have diag (x y : K) : F (x,y) = (x * l 0, y * l 1) := by
      have d : (x,y) = x • arrows s 0 + y • arrows s 1 := by
        simp [arrows, Prod.smul_mk]
      rw [d, map_add, map_smul, map_smul, h, h]
      simp [arrows, Prod.smul_mk]
    have h2 := h 2
    have h3 := h 3
    change F (1,1) = l 2 • ((1,1) : K × K) at h2
    change F (1,s) = l 3 • ((1,t) : K × K) at h3
    rw [diag] at h2 h3
    simp [Prod.smul_mk] at h2 h3
    have a := h2.2.trans h2.1.symm
    refine ⟨l 0, ?_, ?_, ?_⟩
    · have eq : (s - t) * l 0 = 0 := by
        rw [sub_mul, ← a, h3.2, a, h3.1, mul_comm]
        exact sub_self _
      exact (mul_eq_zero.mp eq).imp_left sub_eq_zero.mp
    · rintro ⟨x,y⟩
      rw [diag, a]
      simp [Prod.smul_mk, mul_comm]
    · intro i
      match i with
      | 0 => rfl
      | 1 => exact a
      | 2 => exact h2.1.symm
      | 3 => exact h3.1.symm
  · rintro ⟨c, hc, hF, hl⟩ i
    rw [hF, hl]
    rcases hc with rfl | rfl <;> simp
