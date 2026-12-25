import OMAReductions.R_oeis_a155114_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a155114.R1.H2.R1.H2.R1 at m = 450 (cases in [301, 450]). -/

namespace OMA.R_oeis_a155114_R1_H2_R1_H2_R1_H2_R1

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

private theorem exists_301 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (301 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_302 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (302 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_303 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (303 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_304 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (304 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_305 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (305 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_306 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (306 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_307 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (307 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_308 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (308 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_309 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (309 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_310 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (310 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_311 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (311 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_312 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (312 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_313 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (313 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_314 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (314 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_315 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (315 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 9, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_9]; norm_num⟩
private theorem exists_316 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (316 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_317 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (317 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_318 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (318 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_319 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (319 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_320 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (320 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_321 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (321 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_322 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (322 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_323 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (323 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_324 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (324 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_325 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (325 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_326 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (326 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_327 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (327 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_328 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (328 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_329 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (329 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_330 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (330 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_331 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (331 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_332 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (332 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_333 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (333 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_334 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (334 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_335 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (335 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_336 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (336 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_337 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (337 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_338 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (338 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_339 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (339 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_340 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (340 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_341 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (341 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_342 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (342 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_343 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (343 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_344 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (344 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_345 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (345 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨1, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 1 + (⟨0, by decide⟩ : Fin 2).val + 1 = 4 by rfl, fib_4, fib_4]; norm_num⟩
private theorem exists_346 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (346 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_347 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (347 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_348 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (348 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_349 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (349 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_350 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (350 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_351 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (351 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_352 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (352 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_353 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (353 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_354 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (354 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_355 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (355 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_356 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (356 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_357 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (357 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_358 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (358 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_359 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (359 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_360 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (360 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_361 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (361 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_362 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (362 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_363 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (363 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_364 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (364 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_365 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (365 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_366 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (366 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_367 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (367 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_368 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (368 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_369 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (369 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_370 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (370 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_371 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (371 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_372 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (372 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_373 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (373 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_374 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (374 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_375 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (375 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩
private theorem exists_376 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (376 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_377 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (377 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_378 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (378 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_379 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (379 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_380 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (380 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_381 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (381 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_382 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (382 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_383 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (383 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_384 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (384 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_385 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (385 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_386 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (386 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_387 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (387 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_388 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (388 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_389 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (389 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_390 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (390 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩
private theorem exists_391 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (391 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_392 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (392 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_393 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (393 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_394 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (394 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_395 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (395 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_396 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (396 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_397 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (397 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_398 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (398 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_399 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (399 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_400 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (400 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_401 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (401 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_402 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (402 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨1, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 1 + (⟨0, by decide⟩ : Fin 2).val + 1 = 4 by rfl, fib_4, fib_4]; norm_num⟩
private theorem exists_403 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (403 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_404 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (404 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 11, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_11]; norm_num⟩
private theorem exists_405 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (405 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_406 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (406 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_407 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (407 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_408 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (408 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_409 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (409 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_410 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (410 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_411 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (411 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_412 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (412 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_413 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (413 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_414 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (414 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_415 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (415 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_416 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (416 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_417 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (417 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_418 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (418 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_419 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (419 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_420 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (420 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_421 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (421 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_422 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (422 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_423 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (423 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_424 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (424 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_425 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (425 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩
private theorem exists_426 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (426 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 7, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_7]; norm_num⟩
private theorem exists_427 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (427 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_428 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (428 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_429 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (429 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_430 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (430 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_431 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (431 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_432 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (432 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_433 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (433 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_434 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (434 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_435 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (435 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩
private theorem exists_436 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (436 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_437 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (437 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_438 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (438 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 9, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_9]; norm_num⟩
private theorem exists_439 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (439 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_440 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (440 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_441 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (441 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_442 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (442 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_443 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (443 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_444 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (444 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 1, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_1]; norm_num⟩
private theorem exists_445 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (445 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 3, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_3]; norm_num⟩
private theorem exists_446 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (446 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 4, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_4]; norm_num⟩
private theorem exists_447 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (447 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩
private theorem exists_448 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (448 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 5, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_5]; norm_num⟩
private theorem exists_449 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (449 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 6, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_6]; norm_num⟩
private theorem exists_450 :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (450 - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime :=
  ⟨0, 8, ⟨0, by decide⟩, by norm_num, by simp only [show 3 * 0 + (⟨0, by decide⟩ : Fin 2).val + 1 = 1 by rfl, fib_1, fib_8]; norm_num⟩

private theorem block_301_325 (m : ℕ) (hlo : 301 ≤ m) (hhi : m ≤ 325) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
  · exact exists_301
  · exact exists_302
  · exact exists_303
  · exact exists_304
  · exact exists_305
  · exact exists_306
  · exact exists_307
  · exact exists_308
  · exact exists_309
  · exact exists_310
  · exact exists_311
  · exact exists_312
  · exact exists_313
  · exact exists_314
  · exact exists_315
  · exact exists_316
  · exact exists_317
  · exact exists_318
  · exact exists_319
  · exact exists_320
  · exact exists_321
  · exact exists_322
  · exact exists_323
  · exact exists_324
  · exact exists_325
private theorem block_326_350 (m : ℕ) (hlo : 326 ≤ m) (hhi : m ≤ 350) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
  · exact exists_326
  · exact exists_327
  · exact exists_328
  · exact exists_329
  · exact exists_330
  · exact exists_331
  · exact exists_332
  · exact exists_333
  · exact exists_334
  · exact exists_335
  · exact exists_336
  · exact exists_337
  · exact exists_338
  · exact exists_339
  · exact exists_340
  · exact exists_341
  · exact exists_342
  · exact exists_343
  · exact exists_344
  · exact exists_345
  · exact exists_346
  · exact exists_347
  · exact exists_348
  · exact exists_349
  · exact exists_350
private theorem block_351_375 (m : ℕ) (hlo : 351 ≤ m) (hhi : m ≤ 375) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
  · exact exists_351
  · exact exists_352
  · exact exists_353
  · exact exists_354
  · exact exists_355
  · exact exists_356
  · exact exists_357
  · exact exists_358
  · exact exists_359
  · exact exists_360
  · exact exists_361
  · exact exists_362
  · exact exists_363
  · exact exists_364
  · exact exists_365
  · exact exists_366
  · exact exists_367
  · exact exists_368
  · exact exists_369
  · exact exists_370
  · exact exists_371
  · exact exists_372
  · exact exists_373
  · exact exists_374
  · exact exists_375
private theorem block_376_400 (m : ℕ) (hlo : 376 ≤ m) (hhi : m ≤ 400) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
  · exact exists_376
  · exact exists_377
  · exact exists_378
  · exact exists_379
  · exact exists_380
  · exact exists_381
  · exact exists_382
  · exact exists_383
  · exact exists_384
  · exact exists_385
  · exact exists_386
  · exact exists_387
  · exact exists_388
  · exact exists_389
  · exact exists_390
  · exact exists_391
  · exact exists_392
  · exact exists_393
  · exact exists_394
  · exact exists_395
  · exact exists_396
  · exact exists_397
  · exact exists_398
  · exact exists_399
  · exact exists_400
private theorem block_401_425 (m : ℕ) (hlo : 401 ≤ m) (hhi : m ≤ 425) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
  · exact exists_401
  · exact exists_402
  · exact exists_403
  · exact exists_404
  · exact exists_405
  · exact exists_406
  · exact exists_407
  · exact exists_408
  · exact exists_409
  · exact exists_410
  · exact exists_411
  · exact exists_412
  · exact exists_413
  · exact exists_414
  · exact exists_415
  · exact exists_416
  · exact exists_417
  · exact exists_418
  · exact exists_419
  · exact exists_420
  · exact exists_421
  · exact exists_422
  · exact exists_423
  · exact exists_424
  · exact exists_425
private theorem block_426_450 (m : ℕ) (hlo : 426 ≤ m) (hhi : m ≤ 450) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  interval_cases m
  · exact exists_426
  · exact exists_427
  · exact exists_428
  · exact exists_429
  · exact exists_430
  · exact exists_431
  · exact exists_432
  · exact exists_433
  · exact exists_434
  · exact exists_435
  · exact exists_436
  · exact exists_437
  · exact exists_438
  · exact exists_439
  · exact exists_440
  · exact exists_441
  · exact exists_442
  · exact exists_443
  · exact exists_444
  · exact exists_445
  · exact exists_446
  · exact exists_447
  · exact exists_448
  · exact exists_449
  · exact exists_450

private theorem of_range (m : ℕ) (hlo : 301 ≤ m) (hN : m ≤ 450) :
    ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime := by
  rcases Nat.lt_or_ge m 326 with h326 | h326
  · exact block_301_325 m hlo (Nat.lt_succ_iff.mp h326)
  rcases Nat.lt_or_ge m 351 with h351 | h351
  · exact block_326_350 m h326 (Nat.lt_succ_iff.mp h351)
  rcases Nat.lt_or_ge m 376 with h376 | h376
  · exact block_351_375 m h351 (Nat.lt_succ_iff.mp h376)
  rcases Nat.lt_or_ge m 401 with h401 | h401
  · exact block_376_400 m h376 (Nat.lt_succ_iff.mp h401)
  rcases Nat.lt_or_ge m 426 with h426 | h426
  · exact block_401_425 m h401 (Nat.lt_succ_iff.mp h426)
  exact block_426_450 m h426 hN

def H1 : Prop := ∀ m : ℕ, 300 < m → m ≤ 450 → ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime

def H2 : Prop := ∀ m : ℕ, 450 < m → ∃ k j : ℕ, ∃ r : Fin 2, 0 < j ∧ (2 * (m - (Nat.fib (3 * k + (r : ℕ) + 1) / 2 + Nat.fib j)) + 1).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi
  have hl : 301 ≤ m := by omega
  exact of_range m hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a155114_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 450
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a155114_R1_H2_R1_H2_R1_H2_R1
