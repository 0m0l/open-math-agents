import OMAStatements.S_mo_300516

theorem OMA.solution : type_of% @OMA.S_mo_300516.main := by
  intro V _ _ α hadd hsmul hinv hanti
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c v₁ v₂ w
    refine ⟨by rw [hadd, inner_add_left], ?_⟩
    rw [hsmul, inner_smul_left]
    simp
  · intro c v w₁ w₂
    exact ⟨inner_add_right _ _ _, inner_smul_right _ _ _⟩
  · intro v w
    calc inner ℂ (α v) w = inner ℂ (α v) (α (α w)) := by rw [hinv]
      _ = inner ℂ (α w) v := hanti v (α w)
  · intro v hv
    have h0 : inner ℂ (α v) (α v) = 0 := hv (α v)
    have hαv : α v = 0 := inner_self_eq_zero.mp h0
    have hα0 : α 0 = 0 := by
      have := hsmul 0 0
      simpa using this
    calc v = α (α v) := (hinv v).symm
      _ = α 0 := by rw [hαv]
      _ = 0 := hα0
  · intro V₁ V₂ _ _ _ _ p
    rcases p with ⟨v, w⟩
    simp only [Prod.neg_mk, Prod.mk.injEq, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul,
      neg_neg, and_self]
