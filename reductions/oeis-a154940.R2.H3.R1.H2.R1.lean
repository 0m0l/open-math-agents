import OMAReductions.R_oeis_a154940_R2_H3_R1
import Mathlib

/-! Threshold split for H2 of oeis-a154940.R2.H3.R1 at n = 603 (cases in [305, 603]). -/

namespace OMA.R_oeis_a154940_R2_H3_R1_H2_R1

open OMA.S_oeis_a154940

private lemma luc_0 : lucas 0 = 2 := by decide
private lemma luc_1 : lucas 1 = 1 := by decide
private lemma luc_2 : lucas 2 = 3 := by decide
private lemma luc_3 : lucas 3 = 4 := by decide
private lemma luc_4 : lucas 4 = 7 := by decide
private lemma luc_5 : lucas 5 = 11 := by decide
private lemma luc_6 : lucas 6 = 18 := by decide
private lemma luc_9 : lucas 9 = 76 := by decide
private lemma cat_0 : catalan 0 = 1 := catalan_zero
private lemma cat_2 : catalan 2 = 2 := by rw [catalan_eq_centralBinom_div]; decide
private lemma cat_3 : catalan 3 = 5 := by rw [catalan_eq_centralBinom_div]; decide
private lemma cat_4 : catalan 4 = 14 := by rw [catalan_eq_centralBinom_div]; decide
private lemma cat_5 : catalan 5 = 42 := by rw [catalan_eq_centralBinom_div]; decide
private lemma cat_6 : catalan 6 = 132 := by rw [catalan_eq_centralBinom_div]; decide
private lemma cat_7 : catalan 7 = 429 := by rw [catalan_eq_centralBinom_div]; decide
private lemma pow2_0 : ∃ k : ℕ, 0 + 1 = 2 ^ k := ⟨0, by norm_num⟩
private lemma not_pow2_2 : ¬ ∃ k : ℕ, 2 + 1 = 2 ^ k := by
  rintro ⟨k, hk⟩
  have hlt : k < 3 := by
    by_contra hge
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> norm_num at hk
private lemma pow2_3 : ∃ k : ℕ, 3 + 1 = 2 ^ k := ⟨2, by norm_num⟩
private lemma not_pow2_4 : ¬ ∃ k : ℕ, 4 + 1 = 2 ^ k := by
  rintro ⟨k, hk⟩
  have hlt : k < 4 := by
    by_contra hge
    have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> norm_num at hk
private lemma not_pow2_5 : ¬ ∃ k : ℕ, 5 + 1 = 2 ^ k := by
  rintro ⟨k, hk⟩
  have hlt : k < 4 := by
    by_contra hge
    have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> norm_num at hk
private lemma not_pow2_6 : ¬ ∃ k : ℕ, 6 + 1 = 2 ^ k := by
  rintro ⟨k, hk⟩
  have hlt : k < 4 := by
    by_contra hge
    have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> norm_num at hk
private lemma pow2_7 : ∃ k : ℕ, 7 + 1 = 2 ^ k := ⟨3, by norm_num⟩

private theorem case_305 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (305 - (lucas s + catalan t)).Prime :=
  ⟨4, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_4, cat_3]; norm_num⟩
private theorem case_307 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (307 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_309 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (309 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_311 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (311 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_313 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (313 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_315 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (315 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_317 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (317 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_319 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (319 - (lucas s + catalan t)).Prime :=
  ⟨1, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
private theorem case_321 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (321 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_323 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (323 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_325 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (325 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_327 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (327 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_329 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (329 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_331 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (331 - (lucas s + catalan t)).Prime :=
  ⟨0, 6, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_6⟩, by rw [luc_0, cat_6]; norm_num⟩
private theorem case_333 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (333 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_335 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (335 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_337 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (337 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_339 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (339 - (lucas s + catalan t)).Prime :=
  ⟨1, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
private theorem case_341 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (341 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_343 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (343 - (lucas s + catalan t)).Prime :=
  ⟨1, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_1, cat_3]; norm_num⟩
private theorem case_345 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (345 - (lucas s + catalan t)).Prime :=
  ⟨0, 6, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_6⟩, by rw [luc_0, cat_6]; norm_num⟩
private theorem case_347 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (347 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_349 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (349 - (lucas s + catalan t)).Prime :=
  ⟨1, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
private theorem case_351 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (351 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_353 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (353 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_355 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (355 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_357 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (357 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_359 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (359 - (lucas s + catalan t)).Prime :=
  ⟨1, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_1, cat_3]; norm_num⟩
private theorem case_361 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (361 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_363 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (363 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_365 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (365 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_367 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (367 - (lucas s + catalan t)).Prime :=
  ⟨0, 6, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_6⟩, by rw [luc_0, cat_6]; norm_num⟩
private theorem case_369 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (369 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_371 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (371 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_373 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (373 - (lucas s + catalan t)).Prime :=
  ⟨0, 6, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_6⟩, by rw [luc_0, cat_6]; norm_num⟩
private theorem case_375 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (375 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_377 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (377 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_379 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (379 - (lucas s + catalan t)).Prime :=
  ⟨1, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_1, cat_3]; norm_num⟩
private theorem case_381 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (381 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_383 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (383 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_385 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (385 - (lucas s + catalan t)).Prime :=
  ⟨0, 6, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_6⟩, by rw [luc_0, cat_6]; norm_num⟩
private theorem case_387 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (387 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_389 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (389 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_391 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (391 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_393 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (393 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_395 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (395 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_397 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (397 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_399 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (399 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_401 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (401 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_403 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (403 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_405 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (405 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_407 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (407 - (lucas s + catalan t)).Prime :=
  ⟨1, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_1, cat_3]; norm_num⟩
private theorem case_409 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (409 - (lucas s + catalan t)).Prime :=
  ⟨2, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_2, cat_3]; norm_num⟩
private theorem case_411 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (411 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_413 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (413 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_415 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (415 - (lucas s + catalan t)).Prime :=
  ⟨0, 6, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_6⟩, by rw [luc_0, cat_6]; norm_num⟩
private theorem case_417 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (417 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_419 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (419 - (lucas s + catalan t)).Prime :=
  ⟨3, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 3) h, fun h => absurd h not_pow2_4⟩, by rw [luc_3, cat_4]; norm_num⟩
private theorem case_421 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (421 - (lucas s + catalan t)).Prime :=
  ⟨1, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
private theorem case_423 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (423 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_425 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (425 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_427 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (427 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_429 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (429 - (lucas s + catalan t)).Prime :=
  ⟨2, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_2, cat_3]; norm_num⟩
private theorem case_431 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (431 - (lucas s + catalan t)).Prime :=
  ⟨4, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_4, cat_3]; norm_num⟩
private theorem case_433 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (433 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_435 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (435 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_437 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (437 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_439 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (439 - (lucas s + catalan t)).Prime :=
  ⟨1, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_1, cat_3]; norm_num⟩
private theorem case_441 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (441 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_443 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (443 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_445 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (445 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_447 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (447 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_449 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (449 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_451 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (451 - (lucas s + catalan t)).Prime :=
  ⟨0, 6, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_6⟩, by rw [luc_0, cat_6]; norm_num⟩
private theorem case_453 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (453 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_455 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (455 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_457 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (457 - (lucas s + catalan t)).Prime :=
  ⟨2, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_2, cat_3]; norm_num⟩
private theorem case_459 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (459 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_461 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (461 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_463 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (463 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_465 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (465 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_467 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (467 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_469 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (469 - (lucas s + catalan t)).Prime :=
  ⟨1, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
private theorem case_471 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (471 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_473 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (473 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_475 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (475 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_477 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (477 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_479 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (479 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_481 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (481 - (lucas s + catalan t)).Prime :=
  ⟨0, 6, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_6⟩, by rw [luc_0, cat_6]; norm_num⟩
private theorem case_483 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (483 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_485 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (485 - (lucas s + catalan t)).Prime :=
  ⟨1, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_1, cat_3]; norm_num⟩
private theorem case_487 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (487 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_489 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (489 - (lucas s + catalan t)).Prime :=
  ⟨1, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
private theorem case_491 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (491 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_493 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (493 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_495 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (495 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_497 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (497 - (lucas s + catalan t)).Prime :=
  ⟨1, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_1, cat_3]; norm_num⟩
private theorem case_499 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (499 - (lucas s + catalan t)).Prime :=
  ⟨2, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_2, cat_3]; norm_num⟩
private theorem case_501 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (501 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_503 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (503 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_505 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (505 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_507 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (507 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_509 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (509 - (lucas s + catalan t)).Prime :=
  ⟨1, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_1, cat_3]; norm_num⟩
private theorem case_511 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (511 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_513 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (513 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_515 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (515 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_517 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (517 - (lucas s + catalan t)).Prime :=
  ⟨0, 6, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_6⟩, by rw [luc_0, cat_6]; norm_num⟩
private theorem case_519 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (519 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_521 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (521 - (lucas s + catalan t)).Prime :=
  ⟨2, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_2, cat_7]; norm_num⟩
private theorem case_523 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (523 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_525 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (525 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_527 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (527 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_529 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (529 - (lucas s + catalan t)).Prime :=
  ⟨1, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_1, cat_3]; norm_num⟩
private theorem case_531 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (531 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_533 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (533 - (lucas s + catalan t)).Prime :=
  ⟨1, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_1, cat_7]; norm_num⟩
private theorem case_535 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (535 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_537 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (537 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_539 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (539 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_541 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (541 - (lucas s + catalan t)).Prime :=
  ⟨2, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_2, cat_7]; norm_num⟩
private theorem case_543 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (543 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_545 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (545 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_547 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (547 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_549 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (549 - (lucas s + catalan t)).Prime :=
  ⟨1, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
private theorem case_551 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (551 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_553 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (553 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_555 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (555 - (lucas s + catalan t)).Prime :=
  ⟨0, 6, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_6⟩, by rw [luc_0, cat_6]; norm_num⟩
private theorem case_557 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (557 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_559 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (559 - (lucas s + catalan t)).Prime :=
  ⟨1, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
private theorem case_561 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (561 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_563 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (563 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_565 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (565 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_567 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (567 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_569 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (569 - (lucas s + catalan t)).Prime :=
  ⟨1, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_1, cat_3]; norm_num⟩
private theorem case_571 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (571 - (lucas s + catalan t)).Prime :=
  ⟨1, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
private theorem case_573 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (573 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_575 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (575 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_577 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (577 - (lucas s + catalan t)).Prime :=
  ⟨0, 6, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_6⟩, by rw [luc_0, cat_6]; norm_num⟩
private theorem case_579 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (579 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_581 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (581 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_583 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (583 - (lucas s + catalan t)).Prime :=
  ⟨0, 6, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_6⟩, by rw [luc_0, cat_6]; norm_num⟩
private theorem case_585 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (585 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_587 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (587 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_589 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (589 - (lucas s + catalan t)).Prime :=
  ⟨1, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
private theorem case_591 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (591 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_593 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (593 - (lucas s + catalan t)).Prime :=
  ⟨0, 4, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_4⟩, by rw [luc_0, cat_4]; norm_num⟩
private theorem case_595 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (595 - (lucas s + catalan t)).Prime :=
  ⟨0, 6, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_6⟩, by rw [luc_0, cat_6]; norm_num⟩
private theorem case_597 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (597 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩
private theorem case_599 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (599 - (lucas s + catalan t)).Prime :=
  ⟨1, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_1, cat_3]; norm_num⟩
private theorem case_601 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (601 - (lucas s + catalan t)).Prime :=
  ⟨0, 5, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_5⟩, by rw [luc_0, cat_5]; norm_num⟩
private theorem case_603 : ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (603 - (lucas s + catalan t)).Prime :=
  ⟨0, 2, ⟨fun h => absurd (by norm_num : 3 ∣ 0) h, fun h => absurd h not_pow2_2⟩, by rw [luc_0, cat_2]; norm_num⟩

private theorem block_305_329 (n : ℕ) (hlo : 305 ≤ n) (hhi : n ≤ 329) (hpar : n % 2 = 1) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exact case_305
  · exfalso; exact absurd hpar (by decide)
  · exact case_307
  · exfalso; exact absurd hpar (by decide)
  · exact case_309
  · exfalso; exact absurd hpar (by decide)
  · exact case_311
  · exfalso; exact absurd hpar (by decide)
  · exact case_313
  · exfalso; exact absurd hpar (by decide)
  · exact case_315
  · exfalso; exact absurd hpar (by decide)
  · exact case_317
  · exfalso; exact absurd hpar (by decide)
  · exact case_319
  · exfalso; exact absurd hpar (by decide)
  · exact case_321
  · exfalso; exact absurd hpar (by decide)
  · exact case_323
  · exfalso; exact absurd hpar (by decide)
  · exact case_325
  · exfalso; exact absurd hpar (by decide)
  · exact case_327
  · exfalso; exact absurd hpar (by decide)
  · exact case_329
private theorem block_330_354 (n : ℕ) (hlo : 330 ≤ n) (hhi : n ≤ 354) (hpar : n % 2 = 1) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exfalso; exact absurd hpar (by decide)
  · exact case_331
  · exfalso; exact absurd hpar (by decide)
  · exact case_333
  · exfalso; exact absurd hpar (by decide)
  · exact case_335
  · exfalso; exact absurd hpar (by decide)
  · exact case_337
  · exfalso; exact absurd hpar (by decide)
  · exact case_339
  · exfalso; exact absurd hpar (by decide)
  · exact case_341
  · exfalso; exact absurd hpar (by decide)
  · exact case_343
  · exfalso; exact absurd hpar (by decide)
  · exact case_345
  · exfalso; exact absurd hpar (by decide)
  · exact case_347
  · exfalso; exact absurd hpar (by decide)
  · exact case_349
  · exfalso; exact absurd hpar (by decide)
  · exact case_351
  · exfalso; exact absurd hpar (by decide)
  · exact case_353
  · exfalso; exact absurd hpar (by decide)
private theorem block_355_379 (n : ℕ) (hlo : 355 ≤ n) (hhi : n ≤ 379) (hpar : n % 2 = 1) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exact case_355
  · exfalso; exact absurd hpar (by decide)
  · exact case_357
  · exfalso; exact absurd hpar (by decide)
  · exact case_359
  · exfalso; exact absurd hpar (by decide)
  · exact case_361
  · exfalso; exact absurd hpar (by decide)
  · exact case_363
  · exfalso; exact absurd hpar (by decide)
  · exact case_365
  · exfalso; exact absurd hpar (by decide)
  · exact case_367
  · exfalso; exact absurd hpar (by decide)
  · exact case_369
  · exfalso; exact absurd hpar (by decide)
  · exact case_371
  · exfalso; exact absurd hpar (by decide)
  · exact case_373
  · exfalso; exact absurd hpar (by decide)
  · exact case_375
  · exfalso; exact absurd hpar (by decide)
  · exact case_377
  · exfalso; exact absurd hpar (by decide)
  · exact case_379
private theorem block_380_404 (n : ℕ) (hlo : 380 ≤ n) (hhi : n ≤ 404) (hpar : n % 2 = 1) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exfalso; exact absurd hpar (by decide)
  · exact case_381
  · exfalso; exact absurd hpar (by decide)
  · exact case_383
  · exfalso; exact absurd hpar (by decide)
  · exact case_385
  · exfalso; exact absurd hpar (by decide)
  · exact case_387
  · exfalso; exact absurd hpar (by decide)
  · exact case_389
  · exfalso; exact absurd hpar (by decide)
  · exact case_391
  · exfalso; exact absurd hpar (by decide)
  · exact case_393
  · exfalso; exact absurd hpar (by decide)
  · exact case_395
  · exfalso; exact absurd hpar (by decide)
  · exact case_397
  · exfalso; exact absurd hpar (by decide)
  · exact case_399
  · exfalso; exact absurd hpar (by decide)
  · exact case_401
  · exfalso; exact absurd hpar (by decide)
  · exact case_403
  · exfalso; exact absurd hpar (by decide)
private theorem block_405_429 (n : ℕ) (hlo : 405 ≤ n) (hhi : n ≤ 429) (hpar : n % 2 = 1) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exact case_405
  · exfalso; exact absurd hpar (by decide)
  · exact case_407
  · exfalso; exact absurd hpar (by decide)
  · exact case_409
  · exfalso; exact absurd hpar (by decide)
  · exact case_411
  · exfalso; exact absurd hpar (by decide)
  · exact case_413
  · exfalso; exact absurd hpar (by decide)
  · exact case_415
  · exfalso; exact absurd hpar (by decide)
  · exact case_417
  · exfalso; exact absurd hpar (by decide)
  · exact case_419
  · exfalso; exact absurd hpar (by decide)
  · exact case_421
  · exfalso; exact absurd hpar (by decide)
  · exact case_423
  · exfalso; exact absurd hpar (by decide)
  · exact case_425
  · exfalso; exact absurd hpar (by decide)
  · exact case_427
  · exfalso; exact absurd hpar (by decide)
  · exact case_429
private theorem block_430_454 (n : ℕ) (hlo : 430 ≤ n) (hhi : n ≤ 454) (hpar : n % 2 = 1) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exfalso; exact absurd hpar (by decide)
  · exact case_431
  · exfalso; exact absurd hpar (by decide)
  · exact case_433
  · exfalso; exact absurd hpar (by decide)
  · exact case_435
  · exfalso; exact absurd hpar (by decide)
  · exact case_437
  · exfalso; exact absurd hpar (by decide)
  · exact case_439
  · exfalso; exact absurd hpar (by decide)
  · exact case_441
  · exfalso; exact absurd hpar (by decide)
  · exact case_443
  · exfalso; exact absurd hpar (by decide)
  · exact case_445
  · exfalso; exact absurd hpar (by decide)
  · exact case_447
  · exfalso; exact absurd hpar (by decide)
  · exact case_449
  · exfalso; exact absurd hpar (by decide)
  · exact case_451
  · exfalso; exact absurd hpar (by decide)
  · exact case_453
  · exfalso; exact absurd hpar (by decide)
private theorem block_455_479 (n : ℕ) (hlo : 455 ≤ n) (hhi : n ≤ 479) (hpar : n % 2 = 1) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exact case_455
  · exfalso; exact absurd hpar (by decide)
  · exact case_457
  · exfalso; exact absurd hpar (by decide)
  · exact case_459
  · exfalso; exact absurd hpar (by decide)
  · exact case_461
  · exfalso; exact absurd hpar (by decide)
  · exact case_463
  · exfalso; exact absurd hpar (by decide)
  · exact case_465
  · exfalso; exact absurd hpar (by decide)
  · exact case_467
  · exfalso; exact absurd hpar (by decide)
  · exact case_469
  · exfalso; exact absurd hpar (by decide)
  · exact case_471
  · exfalso; exact absurd hpar (by decide)
  · exact case_473
  · exfalso; exact absurd hpar (by decide)
  · exact case_475
  · exfalso; exact absurd hpar (by decide)
  · exact case_477
  · exfalso; exact absurd hpar (by decide)
  · exact case_479
private theorem block_480_504 (n : ℕ) (hlo : 480 ≤ n) (hhi : n ≤ 504) (hpar : n % 2 = 1) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exfalso; exact absurd hpar (by decide)
  · exact case_481
  · exfalso; exact absurd hpar (by decide)
  · exact case_483
  · exfalso; exact absurd hpar (by decide)
  · exact case_485
  · exfalso; exact absurd hpar (by decide)
  · exact case_487
  · exfalso; exact absurd hpar (by decide)
  · exact case_489
  · exfalso; exact absurd hpar (by decide)
  · exact case_491
  · exfalso; exact absurd hpar (by decide)
  · exact case_493
  · exfalso; exact absurd hpar (by decide)
  · exact case_495
  · exfalso; exact absurd hpar (by decide)
  · exact case_497
  · exfalso; exact absurd hpar (by decide)
  · exact case_499
  · exfalso; exact absurd hpar (by decide)
  · exact case_501
  · exfalso; exact absurd hpar (by decide)
  · exact case_503
  · exfalso; exact absurd hpar (by decide)
private theorem block_505_529 (n : ℕ) (hlo : 505 ≤ n) (hhi : n ≤ 529) (hpar : n % 2 = 1) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exact case_505
  · exfalso; exact absurd hpar (by decide)
  · exact case_507
  · exfalso; exact absurd hpar (by decide)
  · exact case_509
  · exfalso; exact absurd hpar (by decide)
  · exact case_511
  · exfalso; exact absurd hpar (by decide)
  · exact case_513
  · exfalso; exact absurd hpar (by decide)
  · exact case_515
  · exfalso; exact absurd hpar (by decide)
  · exact case_517
  · exfalso; exact absurd hpar (by decide)
  · exact case_519
  · exfalso; exact absurd hpar (by decide)
  · exact case_521
  · exfalso; exact absurd hpar (by decide)
  · exact case_523
  · exfalso; exact absurd hpar (by decide)
  · exact case_525
  · exfalso; exact absurd hpar (by decide)
  · exact case_527
  · exfalso; exact absurd hpar (by decide)
  · exact case_529
private theorem block_530_554 (n : ℕ) (hlo : 530 ≤ n) (hhi : n ≤ 554) (hpar : n % 2 = 1) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exfalso; exact absurd hpar (by decide)
  · exact case_531
  · exfalso; exact absurd hpar (by decide)
  · exact case_533
  · exfalso; exact absurd hpar (by decide)
  · exact case_535
  · exfalso; exact absurd hpar (by decide)
  · exact case_537
  · exfalso; exact absurd hpar (by decide)
  · exact case_539
  · exfalso; exact absurd hpar (by decide)
  · exact case_541
  · exfalso; exact absurd hpar (by decide)
  · exact case_543
  · exfalso; exact absurd hpar (by decide)
  · exact case_545
  · exfalso; exact absurd hpar (by decide)
  · exact case_547
  · exfalso; exact absurd hpar (by decide)
  · exact case_549
  · exfalso; exact absurd hpar (by decide)
  · exact case_551
  · exfalso; exact absurd hpar (by decide)
  · exact case_553
  · exfalso; exact absurd hpar (by decide)
private theorem block_555_579 (n : ℕ) (hlo : 555 ≤ n) (hhi : n ≤ 579) (hpar : n % 2 = 1) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exact case_555
  · exfalso; exact absurd hpar (by decide)
  · exact case_557
  · exfalso; exact absurd hpar (by decide)
  · exact case_559
  · exfalso; exact absurd hpar (by decide)
  · exact case_561
  · exfalso; exact absurd hpar (by decide)
  · exact case_563
  · exfalso; exact absurd hpar (by decide)
  · exact case_565
  · exfalso; exact absurd hpar (by decide)
  · exact case_567
  · exfalso; exact absurd hpar (by decide)
  · exact case_569
  · exfalso; exact absurd hpar (by decide)
  · exact case_571
  · exfalso; exact absurd hpar (by decide)
  · exact case_573
  · exfalso; exact absurd hpar (by decide)
  · exact case_575
  · exfalso; exact absurd hpar (by decide)
  · exact case_577
  · exfalso; exact absurd hpar (by decide)
  · exact case_579
private theorem block_580_603 (n : ℕ) (hlo : 580 ≤ n) (hhi : n ≤ 603) (hpar : n % 2 = 1) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exfalso; exact absurd hpar (by decide)
  · exact case_581
  · exfalso; exact absurd hpar (by decide)
  · exact case_583
  · exfalso; exact absurd hpar (by decide)
  · exact case_585
  · exfalso; exact absurd hpar (by decide)
  · exact case_587
  · exfalso; exact absurd hpar (by decide)
  · exact case_589
  · exfalso; exact absurd hpar (by decide)
  · exact case_591
  · exfalso; exact absurd hpar (by decide)
  · exact case_593
  · exfalso; exact absurd hpar (by decide)
  · exact case_595
  · exfalso; exact absurd hpar (by decide)
  · exact case_597
  · exfalso; exact absurd hpar (by decide)
  · exact case_599
  · exfalso; exact absurd hpar (by decide)
  · exact case_601
  · exfalso; exact absurd hpar (by decide)
  · exact case_603

def H1 : Prop := ∀ n : ℕ, 303 < n → n ≤ 603 → n % 2 = 1 → ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime

def H2 : Prop := ∀ n : ℕ, 603 < n → n % 2 = 1 → ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi hpar
  have h1 : 305 ≤ n := by omega
  rcases Nat.lt_or_ge n 330 with h330 | h330
  · exact block_305_329 n h1 (Nat.lt_succ_iff.mp h330) hpar
  rcases Nat.lt_or_ge n 355 with h355 | h355
  · exact block_330_354 n h330 (Nat.lt_succ_iff.mp h355) hpar
  rcases Nat.lt_or_ge n 380 with h380 | h380
  · exact block_355_379 n h355 (Nat.lt_succ_iff.mp h380) hpar
  rcases Nat.lt_or_ge n 405 with h405 | h405
  · exact block_380_404 n h380 (Nat.lt_succ_iff.mp h405) hpar
  rcases Nat.lt_or_ge n 430 with h430 | h430
  · exact block_405_429 n h405 (Nat.lt_succ_iff.mp h430) hpar
  rcases Nat.lt_or_ge n 455 with h455 | h455
  · exact block_430_454 n h430 (Nat.lt_succ_iff.mp h455) hpar
  rcases Nat.lt_or_ge n 480 with h480 | h480
  · exact block_455_479 n h455 (Nat.lt_succ_iff.mp h480) hpar
  rcases Nat.lt_or_ge n 505 with h505 | h505
  · exact block_480_504 n h480 (Nat.lt_succ_iff.mp h505) hpar
  rcases Nat.lt_or_ge n 530 with h530 | h530
  · exact block_505_529 n h505 (Nat.lt_succ_iff.mp h530) hpar
  rcases Nat.lt_or_ge n 555 with h555 | h555
  · exact block_530_554 n h530 (Nat.lt_succ_iff.mp h555) hpar
  rcases Nat.lt_or_ge n 580 with h580 | h580
  · exact block_555_579 n h555 (Nat.lt_succ_iff.mp h580) hpar
  exact block_580_603 n h580 hhi hpar

theorem main : H1 → H2 → OMA.R_oeis_a154940_R2_H3_R1.H2 := by
  intro h1 h2 n hlo hpar
  by_cases hle : n ≤ 603
  · exact h1 n hlo hle hpar
  · exact h2 n (by omega) hpar

end OMA.R_oeis_a154940_R2_H3_R1_H2_R1
