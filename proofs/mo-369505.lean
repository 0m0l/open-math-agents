import OMAStatements.S_mo_369505
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_369505.main := by
  refine ⟨fun p => if p.natDegree = 0 then C (2 ^ (p.coeff 0).toNat) else 0, ?_, ?_, ?_⟩
  · intro p _
    simp only [OMA.S_mo_369505.Rplus, Set.mem_setOf_eq]
    split_ifs
    · right; rw [leadingCoeff_C]; positivity
    · left; rfl
  · simp
  · intro p hp
    simp only [OMA.S_mo_369505.Rplus, Set.mem_setOf_eq] at hp
    have hd : (p + 1).natDegree = p.natDegree := by
      rw [← C_1, natDegree_add_C]
    simp only [hd]
    split_ifs with h0
    · have hc : 0 ≤ p.coeff 0 := by
        rcases hp with hp | hp
        · simp [hp]
        · rw [leadingCoeff, h0] at hp; exact hp.le
      rw [coeff_add, coeff_one_zero, ← C_ofNat, ← C_mul]
      congr 1
      rw [show (p.coeff 0 + 1).toNat = (p.coeff 0).toNat + 1 by omega, pow_succ]; ring
    · simp
