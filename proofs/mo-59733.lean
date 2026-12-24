import OMAStatements.S_mo_59733

open OMA.S_mo_59733

theorem OMA.solution : type_of% @OMA.S_mo_59733.main := by
  intro N d e hd he div
  have classify : (∃ u v, NormalData N d e 0 0 u v) ↔
      (N = 3 ∧ d = 4 ∧ e = 24) ∨
      (N = 4 ∧ ((d = 4 ∧ e = 24) ∨ (d = 6 ∧ e = 24) ∨ (d = 10 ∧ e = 0))) := by
    constructor
    · rintro ⟨u, v, h₁, h₂, (⟨rfl, hu, hv⟩ | ⟨rfl, hv⟩)⟩
      · have eq : d * (d - 4) = 0 := by nlinarith
        have h := (mul_eq_zero.mp eq).resolve_left hd.ne'
        exact Or.inl ⟨rfl, by linarith, by linarith⟩
      · right
        refine ⟨rfl, ?_⟩
        have eq : e = d * (10 - d) := by nlinarith
        have le : d ≤ 10 := by
          by_contra! h
          nlinarith
        obtain ⟨t, ht⟩ := div
        interval_cases d <;> norm_num at eq ⊢ <;> omega
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)
      · exact ⟨16, 0, by norm_num [NormalData]⟩
      · exact ⟨20, 16, by norm_num [NormalData]⟩
      · exact ⟨30, 36, by norm_num [NormalData]⟩
      · exact ⟨50, 100, by norm_num [NormalData]⟩
  refine ⟨classify, ?_⟩
  intro u v h hz k m hk hm
  have eq : d = 10 := by have := classify.mp ⟨u, v, h⟩; omega
  have pos : 0 < m := by
    by_contra! hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) hn]
  have le : k ≤ 3 := by
    by_contra! hg
    nlinarith [mul_nonneg (sq_nonneg k) (show 0 ≤ m - 1 by omega)]
  interval_cases k <;> norm_num at hm ⊢ <;> omega
