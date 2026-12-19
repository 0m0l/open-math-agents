import OMAStatements.S_mo_345135
import Mathlib

open OMA.S_mo_345135

theorem OMA.solution : type_of% @OMA.S_mo_345135.main := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k1, k2, k3⟩ hk
    simp only [S, Set.mem_setOf_eq] at hk
    rcases le_total k1 k2 with h | h
    · refine ⟨k1, 0, (k2 - k1) / 2, ?_⟩
      simp only [Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> omega
    · refine ⟨k2, (k1 - k2) / 2, 0, ?_⟩
      simp only [Prod.mk.injEq]
      refine ⟨?_, ?_, ?_⟩ <;> omega
  · rintro ⟨k1, k2, k3⟩ hk
    simp only [S, Set.mem_setOf_eq] at hk
    constructor
    · rintro ⟨hne, hirr⟩
      have hk0 : ¬ (k1 = 0 ∧ k2 = 0 ∧ k3 = 0) := by
        rintro ⟨rfl, rfl, rfl⟩
        exact hne rfl
      by_cases h3 : k3 ≤ 1
      · have : k3 = 1 := by omega
        subst this
        have : (k1 = 0 ∧ k2 = 2) ∨ (k1 = 1 ∧ k2 = 1) ∨ (k1 = 2 ∧ k2 = 0) := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · exfalso
        by_cases h1 : 1 ≤ k1 ∧ 1 ≤ k2
        · have := hirr (1, 1, 1) (by simp [S]) (k1 - 1, k2 - 1, k3 - 1)
            (by simp only [S, Set.mem_setOf_eq]; omega)
            (by simp only [Prod.mk_add_mk, Prod.mk.injEq]; omega)
          simp only [Prod.mk_eq_zero, Prod.mk.injEq] at this
          omega
        · by_cases h1' : k1 = 0
          · have := hirr (0, 2, 1) (by simp [S]) (k1, k2 - 2, k3 - 1)
              (by simp only [S, Set.mem_setOf_eq]; omega)
              (by simp only [Prod.mk_add_mk, Prod.mk.injEq]; omega)
            simp only [Prod.mk_eq_zero, Prod.mk.injEq] at this
            omega
          · have := hirr (2, 0, 1) (by simp [S]) (k1 - 2, k2, k3 - 1)
              (by simp only [S, Set.mem_setOf_eq]; omega)
              (by simp only [Prod.mk_add_mk, Prod.mk.injEq]; omega)
            simp only [Prod.mk_eq_zero, Prod.mk.injEq] at this
            omega
    · intro hmem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      refine ⟨?_, ?_⟩
      · rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
      · rintro ⟨x1, x2, x3⟩ hx ⟨y1, y2, y3⟩ hy hxy
        simp only [S, Set.mem_setOf_eq] at hx hy
        simp only [Prod.mk_add_mk, Prod.mk.injEq] at hxy
        simp only [Prod.mk_eq_zero]
        omega
