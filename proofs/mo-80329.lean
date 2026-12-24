import OMAStatements.S_mo_80329
import Mathlib

open OMA.S_mo_80329

theorem OMA.solution : type_of% @OMA.S_mo_80329.main := by
  intro K _ h2 h3
  have h1 : (1 : K) ≠ -1 := by
    intro h
    apply h2
    linear_combination h
  refine ⟨?_, ?_⟩
  · ext ⟨x, y, z⟩
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
      F, Fx, Fy, Fz]
    constructor
    · rintro ⟨hF, hx, hy, hz⟩
      have hz0 : z = 0 := by
        have : z ^ 2 = 0 := by
          rcases mul_eq_zero.1 hz with h | h
          · exact absurd h h3
          · exact h
        exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      subst hz0
      have hy' : (3 * y ^ 2 - x ^ 2) * (x - 1) = 0 := by linear_combination -hy
      have hx' : y * (y ^ 2 - 3 * x ^ 2 + 2 * x) = 0 := by linear_combination -hx
      have hF' : y * (y ^ 2 - x ^ 2) * (x - 1) = 0 := by linear_combination -hF
      rcases mul_eq_zero.1 hy' with ha | hb
      · -- 3 y^2 = x^2
        have hg : (2 : K) * (y ^ 3 * (x - 1)) = 0 := by linear_combination -hF' + y * (x - 1) * ha
        rcases mul_eq_zero.1 hg with h | h
        · exact absurd h h2
        rcases mul_eq_zero.1 h with h | h
        · have hy0 : y = 0 := pow_eq_zero_iff (by norm_num) |>.1 h
          subst hy0
          have : x ^ 2 = 0 := by linear_combination -ha
          have hx0 : x = 0 := pow_eq_zero_iff two_ne_zero |>.1 this
          subst hx0
          left; simp
        · have hx1 : x = 1 := by linear_combination h
          subst hx1
          rcases mul_eq_zero.1 hx' with h' | h'
          · subst h'
            exfalso; apply one_ne_zero (α := K); linear_combination -ha
          · exfalso; apply h2; linear_combination ha - 3 * h'
      · have hx1 : x = 1 := by linear_combination hb
        subst hx1
        have : y * (y - 1) * (y + 1) = 0 := by linear_combination hx'
        rcases mul_eq_zero.1 this with h | h
        · rcases mul_eq_zero.1 h with h | h
          · subst h; right; left; simp
          · right; right; left; refine ⟨rfl, by linear_combination h, rfl⟩
        · right; right; right; refine ⟨rfl, by linear_combination h, rfl⟩
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;>
        refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · have hne : (1 : K) ≠ 0 := one_ne_zero
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair]
    · intro h
      simp only [Prod.mk.injEq] at h
      exact h1 h.2.1
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, not_or]
      exact ⟨fun h => hne h.2.1.symm, fun h => hne (by linear_combination h.2.1)⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, not_or]
      exact ⟨fun h => hne h.1.symm, fun h => hne h.1.symm, fun h => hne h.1.symm⟩
