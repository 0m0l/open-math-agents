import OMAStatements.S_mo_184826

open OMA.S_mo_184826

theorem OMA.solution : type_of% @OMA.S_mo_184826.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ p q
    change (p.1 = q.1 ∧ p.1 * (p.2 - q.2) = 0) ↔
      (p.1, p.1 * p.2) = (q.1, q.1 * q.2)
    rw [Prod.mk.injEq]
    constructor
    · rintro ⟨h, e⟩
      exact ⟨h, by simpa only [mul_sub, sub_eq_zero, h] using e⟩
    · rintro ⟨h, e⟩
      exact ⟨h, by simpa only [mul_sub, sub_eq_zero, h] using e⟩
  · intro R _ x z
    constructor
    · rintro ⟨p, h⟩
      change (p.1, p.1 * p.2) = (x, z) at h
      rw [Prod.mk.injEq] at h
      exact ⟨p.2, by simpa only [h.1] using h.2.symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(x, y), rfl⟩
  · intro k _ _
    dsimp only
    refine ⟨by simp [mul2], by simp [mul2], ?_⟩
    rintro ⟨⟨a, b, c⟩, ⟨d, e, f⟩, h₁, h₂, h₃, h₄⟩
    change (a, b) = (0, 1) at h₁
    change (a, c) = (0, 1) at h₂
    rw [Prod.mk.injEq] at h₁ h₂
    have ha := h₁.1
    have hb := h₁.2
    have hc := h₂.2
    subst a
    subst b
    subst c
    have hd₀ : d = 0 := by
      simpa [first, mul3] using congrArg Prod.snd h₃
    have hd₁ : d = 1 := by
      simpa [second, mul3] using congrArg Prod.snd h₄
    exact zero_ne_one (hd₀.symm.trans hd₁)
