import OMAStatements.S_mo_345135

open OMA.S_mo_345135

lemma irr_aux (p q r : ℕ) (hk : ((p, q, r) : ℕ × ℕ × ℕ) ∈
    ({(1, 1, 1), (2, 0, 1), (0, 2, 1)} : Set (ℕ × ℕ × ℕ))) : Irreducible' (p, q, r) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hk
  refine ⟨?_, ?_⟩
  · intro h
    simp only [Prod.mk_eq_zero] at h
    omega
  · rintro ⟨x1, x2, x3⟩ hx ⟨y1, y2, y3⟩ hy hxy
    simp only [S, Set.mem_setOf_eq] at hx hy
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at hxy
    simp only [Prod.mk_eq_zero]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_345135.main := by
  refine ⟨?_, ?_⟩
  · rintro ⟨p, q, r⟩ hk
    simp only [S, Set.mem_setOf_eq] at hk
    refine ⟨p % 2, p / 2, q / 2, ?_⟩
    simp only [Prod.mk.injEq]
    omega
  · rintro ⟨p, q, r⟩ hk
    constructor
    · rintro ⟨hne, hirr⟩
      simp only [S, Set.mem_setOf_eq] at hk
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      simp only [ne_eq, Prod.mk_eq_zero] at hne
      by_contra hcon
      -- split off a generator
      by_cases h1 : 1 ≤ p ∧ 1 ≤ q
      · have := hirr (1, 1, 1) (by simp [S]) (p - 1, q - 1, r - 1)
          (by simp only [S, Set.mem_setOf_eq]; omega)
          (by simp only [Prod.mk_add_mk, Prod.mk.injEq]; omega)
        simp only [Prod.mk_eq_zero] at this
        omega
      · by_cases h2 : 2 ≤ p
        · have := hirr (2, 0, 1) (by simp [S]) (p - 2, q, r - 1)
            (by simp only [S, Set.mem_setOf_eq]; omega)
            (by simp only [Prod.mk_add_mk, Prod.mk.injEq]; omega)
          simp only [Prod.mk_eq_zero] at this
          omega
        · have := hirr (0, 2, 1) (by simp [S]) (p, q - 2, r - 1)
            (by simp only [S, Set.mem_setOf_eq]; omega)
            (by simp only [Prod.mk_add_mk, Prod.mk.injEq]; omega)
          simp only [Prod.mk_eq_zero] at this
          omega
    · exact irr_aux p q r
