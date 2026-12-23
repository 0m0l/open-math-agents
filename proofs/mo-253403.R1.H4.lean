import OMAReductions.R_mo_253403_R1
import Mathlib

/-! Agent: codex
Model: gpt-6.2-astra
-/

open OMA.R_mo_253403_R1
open scoped BigOperators

private theorem involution_moves_i : H4 := by
  intro K G _ _ _ _ _ _ g i hg hi hgi
  apply smul_left_injective' (α := K)
  funext x
  by_contra h
  simp only [one_smul] at h ⊢
  let a := g • x - x
  have ha : a ≠ 0 := sub_ne_zero.mpr h
  have hga : g • a = -a := by
    change g • (g • x - x) = -(g • x - x)
    rw [smul_sub, ← mul_smul, ← pow_two, hg, one_smul, neg_sub]
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < 2)
  have hb0 : b ≠ 0 := by intro h0; exact ha (by simpa [h0] using hb.symm)
  have heq : (g • b) ^ 2 = (i * b) ^ 2 := by
    rw [← smul_pow', mul_pow, hi, hb, hga, neg_one_mul]
  have hor : g • b = i * b ∨ g • b = -(i * b) := by
    have hm : (g • b - i * b) * (g • b + i * b) = 0 := by
      linear_combination heq
    exact (mul_eq_zero.mp hm).imp (fun h => sub_eq_zero.mp h) (fun h => eq_neg_of_add_eq_zero_left h)
  have hh : g • (g • b) = -b := by
    rcases hor with h' | h'
    · calc
        g • (g • b) = g • (i * b) := congrArg (fun t => g • t) h'
        _ = -b := by rw [smul_mul', hgi, h', ← mul_assoc, ← pow_two, hi, neg_one_mul]
    · calc
        g • (g • b) = g • (-(i * b)) := congrArg (fun t => g • t) h'
        _ = -b := by rw [smul_neg, smul_mul', hgi, h']; rw [mul_neg, neg_neg, ← mul_assoc,
          ← pow_two, hi, neg_one_mul]
  rw [← mul_smul, ← pow_two, hg, one_smul] at hh
  exact hb0 (by linear_combination (1 / 2 : K) * hh)


theorem OMA.solution : OMA.R_mo_253403_R1.H4 := involution_moves_i
