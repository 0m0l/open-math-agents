import OMAReductions.R_oeis_a324245_R1
import Mathlib

-- Step oeis-a324245.R1.H2: case split on n mod 64; each class drops within four steps.

open OMA.S_oeis_a324245 in
theorem OMA.solution : OMA.R_oeis_a324245_R1.H2 := by
  intro n hn hr
  obtain ⟨q, r, hr64, rfl⟩ : ∃ q r, r < 64 ∧ n = 64 * q + r := ⟨n / 64, n % 64, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 64).symm⟩
  have hmod : (64 * q + r) % 64 = r := by omega
  rw [hmod] at hr
  interval_cases r
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 0) = 48 * q + 0 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 1) = 96 * q + 2 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e1 : OMA.S_oeis_a324245.a (96 * q + 2) = 24 * q + 0 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨2, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0, e1]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 2) = 16 * q + 0 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 3) = 96 * q + 5 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e1 : OMA.S_oeis_a324245.a (96 * q + 5) = 144 * q + 8 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e2 : OMA.S_oeis_a324245.a (144 * q + 8) = 108 * q + 6 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e3 : OMA.S_oeis_a324245.a (108 * q + 6) = 27 * q + 1 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨4, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0, e1, e2, e3]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 4) = 48 * q + 3 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 5) = 96 * q + 8 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e1 : OMA.S_oeis_a324245.a (96 * q + 8) = 72 * q + 6 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e2 : OMA.S_oeis_a324245.a (72 * q + 6) = 18 * q + 1 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨3, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0, e1, e2]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 6) = 16 * q + 1 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 7) = 96 * q + 11 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e1 : OMA.S_oeis_a324245.a (96 * q + 11) = 144 * q + 17 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e2 : OMA.S_oeis_a324245.a (144 * q + 17) = 216 * q + 26 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e3 : OMA.S_oeis_a324245.a (216 * q + 26) = 54 * q + 6 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨4, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0, e1, e2, e3]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 8) = 48 * q + 6 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 9) = 96 * q + 14 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e1 : OMA.S_oeis_a324245.a (96 * q + 14) = 24 * q + 3 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨2, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0, e1]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 10) = 16 * q + 2 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 11) = 96 * q + 17 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e1 : OMA.S_oeis_a324245.a (96 * q + 17) = 144 * q + 26 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e2 : OMA.S_oeis_a324245.a (144 * q + 26) = 36 * q + 6 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨3, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0, e1, e2]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 12) = 48 * q + 9 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · simp at hr
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 14) = 16 * q + 3 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · simp at hr
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 16) = 48 * q + 12 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 17) = 96 * q + 26 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e1 : OMA.S_oeis_a324245.a (96 * q + 26) = 24 * q + 6 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨2, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0, e1]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 18) = 16 * q + 4 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · simp at hr
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 20) = 48 * q + 15 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 21) = 96 * q + 32 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e1 : OMA.S_oeis_a324245.a (96 * q + 32) = 72 * q + 24 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e2 : OMA.S_oeis_a324245.a (72 * q + 24) = 54 * q + 18 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨3, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0, e1, e2]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 22) = 16 * q + 5 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · simp at hr
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 24) = 48 * q + 18 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 25) = 96 * q + 38 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e1 : OMA.S_oeis_a324245.a (96 * q + 38) = 24 * q + 9 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨2, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0, e1]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 26) = 16 * q + 6 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 27) = 96 * q + 41 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e1 : OMA.S_oeis_a324245.a (96 * q + 41) = 144 * q + 62 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e2 : OMA.S_oeis_a324245.a (144 * q + 62) = 36 * q + 15 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨3, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0, e1, e2]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 28) = 48 * q + 21 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 29) = 96 * q + 44 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e1 : OMA.S_oeis_a324245.a (96 * q + 44) = 72 * q + 33 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e2 : OMA.S_oeis_a324245.a (72 * q + 33) = 108 * q + 50 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e3 : OMA.S_oeis_a324245.a (108 * q + 50) = 27 * q + 12 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨4, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0, e1, e2, e3]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 30) = 16 * q + 7 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · simp at hr
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 32) = 48 * q + 24 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 33) = 96 * q + 50 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e1 : OMA.S_oeis_a324245.a (96 * q + 50) = 24 * q + 12 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨2, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0, e1]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 34) = 16 * q + 8 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · simp at hr
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 36) = 48 * q + 27 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 37) = 96 * q + 56 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e1 : OMA.S_oeis_a324245.a (96 * q + 56) = 72 * q + 42 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e2 : OMA.S_oeis_a324245.a (72 * q + 42) = 18 * q + 10 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨3, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0, e1, e2]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 38) = 16 * q + 9 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 39) = 96 * q + 59 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e1 : OMA.S_oeis_a324245.a (96 * q + 59) = 144 * q + 89 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e2 : OMA.S_oeis_a324245.a (144 * q + 89) = 216 * q + 134 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e3 : OMA.S_oeis_a324245.a (216 * q + 134) = 54 * q + 33 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨4, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0, e1, e2, e3]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 40) = 48 * q + 30 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 41) = 96 * q + 62 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e1 : OMA.S_oeis_a324245.a (96 * q + 62) = 24 * q + 15 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨2, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0, e1]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 42) = 16 * q + 10 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 43) = 96 * q + 65 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e1 : OMA.S_oeis_a324245.a (96 * q + 65) = 144 * q + 98 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e2 : OMA.S_oeis_a324245.a (144 * q + 98) = 36 * q + 24 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨3, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0, e1, e2]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 44) = 48 * q + 33 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · simp at hr
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 46) = 16 * q + 11 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · simp at hr
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 48) = 48 * q + 36 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 49) = 96 * q + 74 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e1 : OMA.S_oeis_a324245.a (96 * q + 74) = 24 * q + 18 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨2, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0, e1]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 50) = 16 * q + 12 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · simp at hr
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 52) = 48 * q + 39 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 53) = 96 * q + 80 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e1 : OMA.S_oeis_a324245.a (96 * q + 80) = 72 * q + 60 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e2 : OMA.S_oeis_a324245.a (72 * q + 60) = 54 * q + 45 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨3, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0, e1, e2]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 54) = 16 * q + 13 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · simp at hr
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 56) = 48 * q + 42 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 57) = 96 * q + 86 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e1 : OMA.S_oeis_a324245.a (96 * q + 86) = 24 * q + 21 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨2, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0, e1]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 58) = 16 * q + 14 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 59) = 96 * q + 89 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e1 : OMA.S_oeis_a324245.a (96 * q + 89) = 144 * q + 134 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    have e2 : OMA.S_oeis_a324245.a (144 * q + 134) = 36 * q + 33 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨3, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0, e1, e2]
    omega
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 60) = 48 * q + 45 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · simp at hr
  · have e0 : OMA.S_oeis_a324245.a (64 * q + 62) = 16 * q + 15 := by unfold OMA.S_oeis_a324245.a; split_ifs <;> omega
    refine ⟨1, by norm_num, ?_⟩
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [e0]
    omega
  · simp at hr
