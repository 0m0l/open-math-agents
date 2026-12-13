import OMAReductions.R_Erdos50_erdos_50_R2_H2_R2
import Mathlib

-- Step Erdos50.erdos_50.R2.H2.R2.H1: hypothesis H1 of reduction Erdos50.erdos_50.R2.H2.R2

/-!
# Erdos50.erdos_50.R2.H2.R2.H1

A rational in the open unit interval with denominator at most three is one of 1/2, 1/3, 2/3,
which are the totient ratios at 2, 6 and 3.
-/

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R2_H2_R2.H1 := by
  intro q h0 h1 hd
  have hq0 : (0 : ℚ) < q := by exact_mod_cast h0
  have hq1 : q < 1 := by exact_mod_cast h1
  have hnum0 : 0 < q.num := Rat.num_pos.mpr hq0
  have hden : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have e : q = q.num / q.den := (Rat.num_div_den q).symm
  have hlt : (q.num : ℚ) < q.den := by
    have h := hq1
    rw [e, div_lt_one hden] at h
    exact h
  have hlt' : q.num < (q.den : ℤ) := by exact_mod_cast hlt
  have hdpos := q.den_pos
  generalize q.num = n at hnum0 hlt' e
  generalize q.den = d at hd hlt' e hdpos hden hlt
  subst e
  have hn : n = 1 ∨ n = 2 := by omega
  have hd' : d = 2 ∨ d = 3 := by omega
  rcases hn with rfl | rfl <;> rcases hd' with rfl | rfl
  · refine ⟨2, by norm_num, ?_⟩
    have : Nat.totient 2 = 1 := by decide
    rw [this]; push_cast; norm_num
  · refine ⟨6, by norm_num, ?_⟩
    have : Nat.totient 6 = 2 := by decide
    rw [this]; push_cast; norm_num
  · omega
  · refine ⟨3, by norm_num, ?_⟩
    have : Nat.totient 3 = 2 := by decide
    rw [this]; push_cast; norm_num
