import OMAReductions.R_oeis_a155114_R1_H2_R1
import Mathlib

/-
  Every m with 150 ≤ m ≤ 300 satisfies A155114 H2.
  The leftover is every m > 300.
-/

namespace OMA.R_oeis_a155114_R1_H2_R1_H2_R1

private lemma fib_1 : Nat.fib 1 = 1 := by decide
private lemma fib_2 : Nat.fib 2 = 1 := by decide
private lemma fib_3 : Nat.fib 3 = 2 := by decide
private lemma fib_4 : Nat.fib 4 = 3 := by decide
private lemma fib_5 : Nat.fib 5 = 5 := by decide
private lemma fib_6 : Nat.fib 6 = 8 := by decide
private lemma fib_7 : Nat.fib 7 = 13 := by decide
private lemma fib_8 : Nat.fib 8 = 21 := by decide
private lemma fib_9 : Nat.fib 9 = 34 := by decide
private lemma fib_10 : Nat.fib 10 = 55 := by decide
private lemma fib_11 : Nat.fib 11 = 89 := by decide
private lemma fib_12 : Nat.fib 12 = 144 := by decide
private lemma fib_13 : Nat.fib 13 = 233 := by decide
private lemma fib_14 : Nat.fib 14 = 377 := by decide
private lemma fib_15 : Nat.fib 15 = 610 := by decide
private lemma fib_16 : Nat.fib 16 = 987 := by decide
private lemma fib_17 : Nat.fib 17 = 1597 := by decide

private theorem exists_150 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (150 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 9, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_9]; norm_num⟩
private theorem exists_151 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (151 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_152 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (152 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩
private theorem exists_153 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (153 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_154 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (154 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_155 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (155 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_156 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (156 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_157 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (157 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_158 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (158 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_159 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (159 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_160 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (160 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_161 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (161 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_162 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (162 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩
private theorem exists_163 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (163 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_164 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (164 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_165 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (165 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 9, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_9]; norm_num⟩
private theorem exists_166 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (166 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_167 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (167 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_168 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (168 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_169 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (169 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_170 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (170 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_171 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (171 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_172 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (172 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 9, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_9]; norm_num⟩
private theorem exists_173 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (173 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_174 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (174 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_175 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (175 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_176 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (176 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_177 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (177 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_178 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (178 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_179 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (179 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_180 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (180 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_181 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (181 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_182 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (182 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_183 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (183 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 10, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_10]; norm_num⟩
private theorem exists_184 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (184 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_185 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (185 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_186 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (186 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_187 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (187 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_188 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (188 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_189 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (189 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_190 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (190 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_191 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (191 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_192 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (192 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_193 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (193 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_194 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (194 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_195 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (195 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_196 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (196 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_197 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (197 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_198 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (198 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 12, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_12]; norm_num⟩
private theorem exists_199 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (199 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_200 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (200 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_201 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (201 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_202 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (202 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_203 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (203 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_204 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (204 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_205 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (205 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_206 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (206 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_207 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (207 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_208 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (208 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_209 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (209 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_210 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (210 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_211 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (211 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_212 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (212 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_213 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (213 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_214 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (214 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_215 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (215 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_216 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (216 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_217 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (217 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_218 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (218 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_219 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (219 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_220 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (220 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_221 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (221 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_222 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (222 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_223 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (223 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_224 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (224 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_225 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (225 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_226 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (226 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_227 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (227 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_228 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (228 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_229 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (229 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_230 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (230 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_231 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (231 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_232 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (232 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_233 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (233 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_234 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (234 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_235 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (235 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_236 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (236 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_237 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (237 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_238 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (238 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_239 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (239 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_240 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (240 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_241 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (241 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_242 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (242 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_243 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (243 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_244 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (244 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_245 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (245 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_246 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (246 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_247 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (247 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_248 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (248 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_249 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (249 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩
private theorem exists_250 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (250 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_251 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (251 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_252 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (252 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_253 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (253 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_254 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (254 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_255 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (255 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_256 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (256 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_257 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (257 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_258 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (258 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_259 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (259 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_260 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (260 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩
private theorem exists_261 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (261 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_262 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (262 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_263 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (263 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_264 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (264 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_265 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (265 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_266 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (266 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_267 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (267 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_268 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (268 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_269 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (269 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_270 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (270 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩
private theorem exists_271 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (271 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_272 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (272 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_273 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (273 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_274 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (274 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_275 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (275 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_276 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (276 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_277 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (277 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 9, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_9]; norm_num⟩
private theorem exists_278 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (278 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_279 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (279 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_280 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (280 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_281 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (281 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_282 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (282 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_283 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (283 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_284 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (284 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_285 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (285 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_286 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (286 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_287 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (287 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_288 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (288 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_289 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (289 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_290 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (290 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_291 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (291 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_292 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (292 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_293 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (293 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_294 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (294 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_295 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (295 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_296 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (296 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_297 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (297 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_298 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (298 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_299 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (299 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_300 : ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (300 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_block_150_169 (m : ℕ) (hlo : 150 ≤ m) (hhi : m ≤ 169) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
  · exact exists_150
  · exact exists_151
  · exact exists_152
  · exact exists_153
  · exact exists_154
  · exact exists_155
  · exact exists_156
  · exact exists_157
  · exact exists_158
  · exact exists_159
  · exact exists_160
  · exact exists_161
  · exact exists_162
  · exact exists_163
  · exact exists_164
  · exact exists_165
  · exact exists_166
  · exact exists_167
  · exact exists_168
  · exact exists_169
private theorem exists_block_170_189 (m : ℕ) (hlo : 170 ≤ m) (hhi : m ≤ 189) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
  · exact exists_170
  · exact exists_171
  · exact exists_172
  · exact exists_173
  · exact exists_174
  · exact exists_175
  · exact exists_176
  · exact exists_177
  · exact exists_178
  · exact exists_179
  · exact exists_180
  · exact exists_181
  · exact exists_182
  · exact exists_183
  · exact exists_184
  · exact exists_185
  · exact exists_186
  · exact exists_187
  · exact exists_188
  · exact exists_189
private theorem exists_block_190_209 (m : ℕ) (hlo : 190 ≤ m) (hhi : m ≤ 209) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
  · exact exists_190
  · exact exists_191
  · exact exists_192
  · exact exists_193
  · exact exists_194
  · exact exists_195
  · exact exists_196
  · exact exists_197
  · exact exists_198
  · exact exists_199
  · exact exists_200
  · exact exists_201
  · exact exists_202
  · exact exists_203
  · exact exists_204
  · exact exists_205
  · exact exists_206
  · exact exists_207
  · exact exists_208
  · exact exists_209
private theorem exists_block_210_229 (m : ℕ) (hlo : 210 ≤ m) (hhi : m ≤ 229) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
  · exact exists_210
  · exact exists_211
  · exact exists_212
  · exact exists_213
  · exact exists_214
  · exact exists_215
  · exact exists_216
  · exact exists_217
  · exact exists_218
  · exact exists_219
  · exact exists_220
  · exact exists_221
  · exact exists_222
  · exact exists_223
  · exact exists_224
  · exact exists_225
  · exact exists_226
  · exact exists_227
  · exact exists_228
  · exact exists_229
private theorem exists_block_230_249 (m : ℕ) (hlo : 230 ≤ m) (hhi : m ≤ 249) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
  · exact exists_230
  · exact exists_231
  · exact exists_232
  · exact exists_233
  · exact exists_234
  · exact exists_235
  · exact exists_236
  · exact exists_237
  · exact exists_238
  · exact exists_239
  · exact exists_240
  · exact exists_241
  · exact exists_242
  · exact exists_243
  · exact exists_244
  · exact exists_245
  · exact exists_246
  · exact exists_247
  · exact exists_248
  · exact exists_249
private theorem exists_block_250_269 (m : ℕ) (hlo : 250 ≤ m) (hhi : m ≤ 269) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
  · exact exists_250
  · exact exists_251
  · exact exists_252
  · exact exists_253
  · exact exists_254
  · exact exists_255
  · exact exists_256
  · exact exists_257
  · exact exists_258
  · exact exists_259
  · exact exists_260
  · exact exists_261
  · exact exists_262
  · exact exists_263
  · exact exists_264
  · exact exists_265
  · exact exists_266
  · exact exists_267
  · exact exists_268
  · exact exists_269
private theorem exists_block_270_289 (m : ℕ) (hlo : 270 ≤ m) (hhi : m ≤ 289) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
  · exact exists_270
  · exact exists_271
  · exact exists_272
  · exact exists_273
  · exact exists_274
  · exact exists_275
  · exact exists_276
  · exact exists_277
  · exact exists_278
  · exact exists_279
  · exact exists_280
  · exact exists_281
  · exact exists_282
  · exact exists_283
  · exact exists_284
  · exact exists_285
  · exact exists_286
  · exact exists_287
  · exact exists_288
  · exact exists_289
private theorem exists_block_290_300 (m : ℕ) (hlo : 290 ≤ m) (hhi : m ≤ 300) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
  · exact exists_290
  · exact exists_291
  · exact exists_292
  · exact exists_293
  · exact exists_294
  · exact exists_295
  · exact exists_296
  · exact exists_297
  · exact exists_298
  · exact exists_299
  · exact exists_300

private theorem exists_of_range (m : ℕ) (hn : 149 < m) (hN : m ≤ 300) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  rcases Nat.lt_or_ge m 170 with h170 | h170
  · exact exists_block_150_169 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h170)
  rcases Nat.lt_or_ge m 190 with h190 | h190
  · exact exists_block_170_189 m h170 (Nat.lt_succ_iff.mp h190)
  rcases Nat.lt_or_ge m 210 with h210 | h210
  · exact exists_block_190_209 m h190 (Nat.lt_succ_iff.mp h210)
  rcases Nat.lt_or_ge m 230 with h230 | h230
  · exact exists_block_210_229 m h210 (Nat.lt_succ_iff.mp h230)
  rcases Nat.lt_or_ge m 250 with h250 | h250
  · exact exists_block_230_249 m h230 (Nat.lt_succ_iff.mp h250)
  rcases Nat.lt_or_ge m 270 with h270 | h270
  · exact exists_block_250_269 m h250 (Nat.lt_succ_iff.mp h270)
  rcases Nat.lt_or_ge m 290 with h290 | h290
  · exact exists_block_270_289 m h270 (Nat.lt_succ_iff.mp h290)
  exact exists_block_290_300 m h290 hN

def H1 : Prop :=
  ∀ m : ℕ, 150 ≤ m → m ≤ 300 → ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime

theorem H1_holds : H1 := by
  intro m hm hN
  exact exists_of_range m (by omega) hN

theorem main : H1 → H2 → OMA.R_oeis_a155114_R1_H2_R1.H2 := by
  intro h1 h2 m hm
  rcases Nat.lt_or_ge 300 m with h | h
  · exact h2 m h
  · exact h1 m hm h

end OMA.R_oeis_a155114_R1_H2_R1_H2_R1
