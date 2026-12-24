import OMAStatements.S_mo_345135

open OMA.S_mo_345135 in
theorem OMA.solution : type_of% @OMA.S_mo_345135.main := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k1, k2, k3⟩ hk
    simp only [OMA.S_mo_345135.S, Set.mem_setOf_eq] at hk
    refine ⟨k1 % 2, k1 / 2, k2 / 2, ?_⟩
    simp only [Prod.mk.injEq]
    omega
  · rintro ⟨k1, k2, k3⟩ hk
    simp only [OMA.S_mo_345135.S, Set.mem_setOf_eq] at hk
    constructor
    · rintro ⟨hne, h⟩
      by_contra hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hn
      have hne' : ¬ (k1 = 0 ∧ k2 = 0 ∧ k3 = 0) := fun ⟨a, b, c⟩ => hne (by simp [a, b, c])
      by_cases h1 : 2 ≤ k1
      · have := h (2, 0, 1) (by simp [OMA.S_mo_345135.S]) (k1 - 2, k2, k3 - 1) (by simp [OMA.S_mo_345135.S]; omega) (by simp only [Prod.mk_add_mk, Prod.mk.injEq]; omega)
        simp only [Prod.mk_eq_zero] at this
        omega
      · by_cases h2 : 2 ≤ k2
        · have := h (0, 2, 1) (by simp [OMA.S_mo_345135.S]) (k1, k2 - 2, k3 - 1) (by simp [OMA.S_mo_345135.S]; omega) (by simp only [Prod.mk_add_mk, Prod.mk.injEq]; omega)
          simp only [Prod.mk_eq_zero] at this
          omega
        · omega
    · intro hm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hm
      refine ⟨?_, ?_⟩
      · intro h0
        simp only [Prod.mk_eq_zero] at h0
        omega
      · rintro ⟨x1, x2, x3⟩ hx ⟨y1, y2, y3⟩ hy hxy
        simp only [OMA.S_mo_345135.S, Set.mem_setOf_eq] at hx hy
        simp only [Prod.mk_add_mk, Prod.mk.injEq] at hxy
        simp only [Prod.mk_eq_zero]
        omega
