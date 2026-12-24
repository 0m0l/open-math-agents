import OMAReductions.R_oeis_a154940_R2_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a154940.R2.H2.R1 at n = 604 (cases in [306, 604]). -/

namespace OMA.R_oeis_a154940_R2_H2_R1_H2_R1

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

private theorem case_306 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (306 - (lucas s + catalan t)).Prime :=
  ⟨1, 5, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_5⟩, by rw [luc_1, cat_5]; norm_num⟩
private theorem case_308 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (308 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_310 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (310 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_312 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (312 - (lucas s + catalan t)).Prime :=
  ⟨1, 5, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_5⟩, by rw [luc_1, cat_5]; norm_num⟩
private theorem case_314 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (314 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_316 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (316 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_318 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (318 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_320 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (320 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_322 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (322 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_324 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (324 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_326 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (326 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_328 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (328 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_330 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (330 - (lucas s + catalan t)).Prime :=
  ⟨1, 6, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_6⟩, by rw [luc_1, cat_6]; norm_num⟩
private theorem case_332 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (332 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_334 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (334 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_336 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (336 - (lucas s + catalan t)).Prime :=
  ⟨1, 5, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_5⟩, by rw [luc_1, cat_5]; norm_num⟩
private theorem case_338 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (338 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_340 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (340 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_342 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (342 - (lucas s + catalan t)).Prime :=
  ⟨2, 2, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_2⟩, by rw [luc_2, cat_2]; norm_num⟩
private theorem case_344 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (344 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_346 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (346 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_348 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (348 - (lucas s + catalan t)).Prime :=
  ⟨2, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_2, cat_4]; norm_num⟩
private theorem case_350 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (350 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_352 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (352 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_354 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (354 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_356 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (356 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_358 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (358 - (lucas s + catalan t)).Prime :=
  ⟨2, 2, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_2⟩, by rw [luc_2, cat_2]; norm_num⟩
private theorem case_360 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (360 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_362 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (362 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_364 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (364 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_366 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (366 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_368 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (368 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_370 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (370 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_372 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (372 - (lucas s + catalan t)).Prime :=
  ⟨1, 6, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_6⟩, by rw [luc_1, cat_6]; norm_num⟩
private theorem case_374 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (374 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_376 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (376 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_378 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (378 - (lucas s + catalan t)).Prime :=
  ⟨2, 2, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_2⟩, by rw [luc_2, cat_2]; norm_num⟩
private theorem case_380 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (380 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_382 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (382 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_384 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (384 - (lucas s + catalan t)).Prime :=
  ⟨1, 6, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_6⟩, by rw [luc_1, cat_6]; norm_num⟩
private theorem case_386 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (386 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_388 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (388 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_390 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (390 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_392 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (392 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_394 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (394 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_396 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (396 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_398 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (398 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_400 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (400 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_402 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (402 - (lucas s + catalan t)).Prime :=
  ⟨1, 5, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_5⟩, by rw [luc_1, cat_5]; norm_num⟩
private theorem case_404 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (404 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_406 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (406 - (lucas s + catalan t)).Prime :=
  ⟨2, 2, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_2⟩, by rw [luc_2, cat_2]; norm_num⟩
private theorem case_408 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (408 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_410 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (410 - (lucas s + catalan t)).Prime :=
  ⟨1, 5, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_5⟩, by rw [luc_1, cat_5]; norm_num⟩
private theorem case_412 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (412 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_414 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (414 - (lucas s + catalan t)).Prime :=
  ⟨1, 6, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_6⟩, by rw [luc_1, cat_6]; norm_num⟩
private theorem case_416 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (416 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_418 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (418 - (lucas s + catalan t)).Prime :=
  ⟨2, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_2, cat_4]; norm_num⟩
private theorem case_420 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (420 - (lucas s + catalan t)).Prime :=
  ⟨4, 6, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_6⟩, by rw [luc_4, cat_6]; norm_num⟩
private theorem case_422 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (422 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_424 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (424 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_426 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (426 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_428 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (428 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_430 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (430 - (lucas s + catalan t)).Prime :=
  ⟨3, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_3, cat_3]; norm_num⟩
private theorem case_432 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (432 - (lucas s + catalan t)).Prime :=
  ⟨1, 5, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_5⟩, by rw [luc_1, cat_5]; norm_num⟩
private theorem case_434 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (434 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_436 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (436 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_438 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (438 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_440 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (440 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_442 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (442 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_444 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (444 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_446 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (446 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_448 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (448 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_450 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (450 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_452 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (452 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_454 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (454 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_456 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (456 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_458 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (458 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_460 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (460 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_462 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (462 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_464 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (464 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_466 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (466 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_468 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (468 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_470 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (470 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_472 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (472 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_474 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (474 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_476 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (476 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_478 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (478 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_480 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (480 - (lucas s + catalan t)).Prime :=
  ⟨1, 6, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_6⟩, by rw [luc_1, cat_6]; norm_num⟩
private theorem case_482 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (482 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_484 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (484 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_486 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (486 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_488 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (488 - (lucas s + catalan t)).Prime :=
  ⟨2, 5, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_5⟩, by rw [luc_2, cat_5]; norm_num⟩
private theorem case_490 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (490 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_492 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (492 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_494 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (494 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_496 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (496 - (lucas s + catalan t)).Prime :=
  ⟨2, 2, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_2⟩, by rw [luc_2, cat_2]; norm_num⟩
private theorem case_498 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (498 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_500 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (500 - (lucas s + catalan t)).Prime :=
  ⟨1, 5, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_5⟩, by rw [luc_1, cat_5]; norm_num⟩
private theorem case_502 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (502 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_504 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (504 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_506 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (506 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_508 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (508 - (lucas s + catalan t)).Prime :=
  ⟨2, 2, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_2⟩, by rw [luc_2, cat_2]; norm_num⟩
private theorem case_510 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (510 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_512 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (512 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_514 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (514 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_516 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (516 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_518 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (518 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_520 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (520 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_522 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (522 - (lucas s + catalan t)).Prime :=
  ⟨1, 5, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_5⟩, by rw [luc_1, cat_5]; norm_num⟩
private theorem case_524 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (524 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_526 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (526 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_528 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (528 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_530 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (530 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_532 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (532 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_534 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (534 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_536 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (536 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_538 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (538 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_540 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (540 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_542 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (542 - (lucas s + catalan t)).Prime :=
  ⟨1, 5, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_5⟩, by rw [luc_1, cat_5]; norm_num⟩
private theorem case_544 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (544 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_546 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (546 - (lucas s + catalan t)).Prime :=
  ⟨1, 5, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_5⟩, by rw [luc_1, cat_5]; norm_num⟩
private theorem case_548 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (548 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_550 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (550 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_552 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (552 - (lucas s + catalan t)).Prime :=
  ⟨1, 5, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_5⟩, by rw [luc_1, cat_5]; norm_num⟩
private theorem case_554 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (554 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_556 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (556 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_558 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (558 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_560 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (560 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_562 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (562 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_564 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (564 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_566 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (566 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_568 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (568 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_570 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (570 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_572 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (572 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_574 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (574 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_576 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (576 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_578 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (578 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_580 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (580 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_582 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (582 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_584 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (584 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_586 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (586 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_588 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (588 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_590 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (590 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_592 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (592 - (lucas s + catalan t)).Prime :=
  ⟨1, 4, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_4⟩, by rw [luc_1, cat_4]; norm_num⟩
private theorem case_594 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (594 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_596 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (596 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_598 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (598 - (lucas s + catalan t)).Prime :=
  ⟨0, 7, ⟨fun _ => pow2_7, fun _ => by norm_num⟩, by rw [luc_0, cat_7]; norm_num⟩
private theorem case_600 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (600 - (lucas s + catalan t)).Prime :=
  ⟨0, 3, ⟨fun _ => pow2_3, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
private theorem case_602 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (602 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
private theorem case_604 : ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (604 - (lucas s + catalan t)).Prime :=
  ⟨0, 0, ⟨fun _ => pow2_0, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩

private theorem block_306_330 (n : ℕ) (hlo : 306 ≤ n) (hhi : n ≤ 330) (hpar : n % 2 = 0) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exact case_306
  · exfalso; exact absurd hpar (by decide)
  · exact case_308
  · exfalso; exact absurd hpar (by decide)
  · exact case_310
  · exfalso; exact absurd hpar (by decide)
  · exact case_312
  · exfalso; exact absurd hpar (by decide)
  · exact case_314
  · exfalso; exact absurd hpar (by decide)
  · exact case_316
  · exfalso; exact absurd hpar (by decide)
  · exact case_318
  · exfalso; exact absurd hpar (by decide)
  · exact case_320
  · exfalso; exact absurd hpar (by decide)
  · exact case_322
  · exfalso; exact absurd hpar (by decide)
  · exact case_324
  · exfalso; exact absurd hpar (by decide)
  · exact case_326
  · exfalso; exact absurd hpar (by decide)
  · exact case_328
  · exfalso; exact absurd hpar (by decide)
  · exact case_330
private theorem block_331_355 (n : ℕ) (hlo : 331 ≤ n) (hhi : n ≤ 355) (hpar : n % 2 = 0) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exfalso; exact absurd hpar (by decide)
  · exact case_332
  · exfalso; exact absurd hpar (by decide)
  · exact case_334
  · exfalso; exact absurd hpar (by decide)
  · exact case_336
  · exfalso; exact absurd hpar (by decide)
  · exact case_338
  · exfalso; exact absurd hpar (by decide)
  · exact case_340
  · exfalso; exact absurd hpar (by decide)
  · exact case_342
  · exfalso; exact absurd hpar (by decide)
  · exact case_344
  · exfalso; exact absurd hpar (by decide)
  · exact case_346
  · exfalso; exact absurd hpar (by decide)
  · exact case_348
  · exfalso; exact absurd hpar (by decide)
  · exact case_350
  · exfalso; exact absurd hpar (by decide)
  · exact case_352
  · exfalso; exact absurd hpar (by decide)
  · exact case_354
  · exfalso; exact absurd hpar (by decide)
private theorem block_356_380 (n : ℕ) (hlo : 356 ≤ n) (hhi : n ≤ 380) (hpar : n % 2 = 0) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exact case_356
  · exfalso; exact absurd hpar (by decide)
  · exact case_358
  · exfalso; exact absurd hpar (by decide)
  · exact case_360
  · exfalso; exact absurd hpar (by decide)
  · exact case_362
  · exfalso; exact absurd hpar (by decide)
  · exact case_364
  · exfalso; exact absurd hpar (by decide)
  · exact case_366
  · exfalso; exact absurd hpar (by decide)
  · exact case_368
  · exfalso; exact absurd hpar (by decide)
  · exact case_370
  · exfalso; exact absurd hpar (by decide)
  · exact case_372
  · exfalso; exact absurd hpar (by decide)
  · exact case_374
  · exfalso; exact absurd hpar (by decide)
  · exact case_376
  · exfalso; exact absurd hpar (by decide)
  · exact case_378
  · exfalso; exact absurd hpar (by decide)
  · exact case_380
private theorem block_381_405 (n : ℕ) (hlo : 381 ≤ n) (hhi : n ≤ 405) (hpar : n % 2 = 0) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exfalso; exact absurd hpar (by decide)
  · exact case_382
  · exfalso; exact absurd hpar (by decide)
  · exact case_384
  · exfalso; exact absurd hpar (by decide)
  · exact case_386
  · exfalso; exact absurd hpar (by decide)
  · exact case_388
  · exfalso; exact absurd hpar (by decide)
  · exact case_390
  · exfalso; exact absurd hpar (by decide)
  · exact case_392
  · exfalso; exact absurd hpar (by decide)
  · exact case_394
  · exfalso; exact absurd hpar (by decide)
  · exact case_396
  · exfalso; exact absurd hpar (by decide)
  · exact case_398
  · exfalso; exact absurd hpar (by decide)
  · exact case_400
  · exfalso; exact absurd hpar (by decide)
  · exact case_402
  · exfalso; exact absurd hpar (by decide)
  · exact case_404
  · exfalso; exact absurd hpar (by decide)
private theorem block_406_430 (n : ℕ) (hlo : 406 ≤ n) (hhi : n ≤ 430) (hpar : n % 2 = 0) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exact case_406
  · exfalso; exact absurd hpar (by decide)
  · exact case_408
  · exfalso; exact absurd hpar (by decide)
  · exact case_410
  · exfalso; exact absurd hpar (by decide)
  · exact case_412
  · exfalso; exact absurd hpar (by decide)
  · exact case_414
  · exfalso; exact absurd hpar (by decide)
  · exact case_416
  · exfalso; exact absurd hpar (by decide)
  · exact case_418
  · exfalso; exact absurd hpar (by decide)
  · exact case_420
  · exfalso; exact absurd hpar (by decide)
  · exact case_422
  · exfalso; exact absurd hpar (by decide)
  · exact case_424
  · exfalso; exact absurd hpar (by decide)
  · exact case_426
  · exfalso; exact absurd hpar (by decide)
  · exact case_428
  · exfalso; exact absurd hpar (by decide)
  · exact case_430
private theorem block_431_455 (n : ℕ) (hlo : 431 ≤ n) (hhi : n ≤ 455) (hpar : n % 2 = 0) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exfalso; exact absurd hpar (by decide)
  · exact case_432
  · exfalso; exact absurd hpar (by decide)
  · exact case_434
  · exfalso; exact absurd hpar (by decide)
  · exact case_436
  · exfalso; exact absurd hpar (by decide)
  · exact case_438
  · exfalso; exact absurd hpar (by decide)
  · exact case_440
  · exfalso; exact absurd hpar (by decide)
  · exact case_442
  · exfalso; exact absurd hpar (by decide)
  · exact case_444
  · exfalso; exact absurd hpar (by decide)
  · exact case_446
  · exfalso; exact absurd hpar (by decide)
  · exact case_448
  · exfalso; exact absurd hpar (by decide)
  · exact case_450
  · exfalso; exact absurd hpar (by decide)
  · exact case_452
  · exfalso; exact absurd hpar (by decide)
  · exact case_454
  · exfalso; exact absurd hpar (by decide)
private theorem block_456_480 (n : ℕ) (hlo : 456 ≤ n) (hhi : n ≤ 480) (hpar : n % 2 = 0) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exact case_456
  · exfalso; exact absurd hpar (by decide)
  · exact case_458
  · exfalso; exact absurd hpar (by decide)
  · exact case_460
  · exfalso; exact absurd hpar (by decide)
  · exact case_462
  · exfalso; exact absurd hpar (by decide)
  · exact case_464
  · exfalso; exact absurd hpar (by decide)
  · exact case_466
  · exfalso; exact absurd hpar (by decide)
  · exact case_468
  · exfalso; exact absurd hpar (by decide)
  · exact case_470
  · exfalso; exact absurd hpar (by decide)
  · exact case_472
  · exfalso; exact absurd hpar (by decide)
  · exact case_474
  · exfalso; exact absurd hpar (by decide)
  · exact case_476
  · exfalso; exact absurd hpar (by decide)
  · exact case_478
  · exfalso; exact absurd hpar (by decide)
  · exact case_480
private theorem block_481_505 (n : ℕ) (hlo : 481 ≤ n) (hhi : n ≤ 505) (hpar : n % 2 = 0) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exfalso; exact absurd hpar (by decide)
  · exact case_482
  · exfalso; exact absurd hpar (by decide)
  · exact case_484
  · exfalso; exact absurd hpar (by decide)
  · exact case_486
  · exfalso; exact absurd hpar (by decide)
  · exact case_488
  · exfalso; exact absurd hpar (by decide)
  · exact case_490
  · exfalso; exact absurd hpar (by decide)
  · exact case_492
  · exfalso; exact absurd hpar (by decide)
  · exact case_494
  · exfalso; exact absurd hpar (by decide)
  · exact case_496
  · exfalso; exact absurd hpar (by decide)
  · exact case_498
  · exfalso; exact absurd hpar (by decide)
  · exact case_500
  · exfalso; exact absurd hpar (by decide)
  · exact case_502
  · exfalso; exact absurd hpar (by decide)
  · exact case_504
  · exfalso; exact absurd hpar (by decide)
private theorem block_506_530 (n : ℕ) (hlo : 506 ≤ n) (hhi : n ≤ 530) (hpar : n % 2 = 0) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exact case_506
  · exfalso; exact absurd hpar (by decide)
  · exact case_508
  · exfalso; exact absurd hpar (by decide)
  · exact case_510
  · exfalso; exact absurd hpar (by decide)
  · exact case_512
  · exfalso; exact absurd hpar (by decide)
  · exact case_514
  · exfalso; exact absurd hpar (by decide)
  · exact case_516
  · exfalso; exact absurd hpar (by decide)
  · exact case_518
  · exfalso; exact absurd hpar (by decide)
  · exact case_520
  · exfalso; exact absurd hpar (by decide)
  · exact case_522
  · exfalso; exact absurd hpar (by decide)
  · exact case_524
  · exfalso; exact absurd hpar (by decide)
  · exact case_526
  · exfalso; exact absurd hpar (by decide)
  · exact case_528
  · exfalso; exact absurd hpar (by decide)
  · exact case_530
private theorem block_531_555 (n : ℕ) (hlo : 531 ≤ n) (hhi : n ≤ 555) (hpar : n % 2 = 0) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exfalso; exact absurd hpar (by decide)
  · exact case_532
  · exfalso; exact absurd hpar (by decide)
  · exact case_534
  · exfalso; exact absurd hpar (by decide)
  · exact case_536
  · exfalso; exact absurd hpar (by decide)
  · exact case_538
  · exfalso; exact absurd hpar (by decide)
  · exact case_540
  · exfalso; exact absurd hpar (by decide)
  · exact case_542
  · exfalso; exact absurd hpar (by decide)
  · exact case_544
  · exfalso; exact absurd hpar (by decide)
  · exact case_546
  · exfalso; exact absurd hpar (by decide)
  · exact case_548
  · exfalso; exact absurd hpar (by decide)
  · exact case_550
  · exfalso; exact absurd hpar (by decide)
  · exact case_552
  · exfalso; exact absurd hpar (by decide)
  · exact case_554
  · exfalso; exact absurd hpar (by decide)
private theorem block_556_580 (n : ℕ) (hlo : 556 ≤ n) (hhi : n ≤ 580) (hpar : n % 2 = 0) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exact case_556
  · exfalso; exact absurd hpar (by decide)
  · exact case_558
  · exfalso; exact absurd hpar (by decide)
  · exact case_560
  · exfalso; exact absurd hpar (by decide)
  · exact case_562
  · exfalso; exact absurd hpar (by decide)
  · exact case_564
  · exfalso; exact absurd hpar (by decide)
  · exact case_566
  · exfalso; exact absurd hpar (by decide)
  · exact case_568
  · exfalso; exact absurd hpar (by decide)
  · exact case_570
  · exfalso; exact absurd hpar (by decide)
  · exact case_572
  · exfalso; exact absurd hpar (by decide)
  · exact case_574
  · exfalso; exact absurd hpar (by decide)
  · exact case_576
  · exfalso; exact absurd hpar (by decide)
  · exact case_578
  · exfalso; exact absurd hpar (by decide)
  · exact case_580
private theorem block_581_604 (n : ℕ) (hlo : 581 ≤ n) (hhi : n ≤ 604) (hpar : n % 2 = 0) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime := by
  interval_cases n
  · exfalso; exact absurd hpar (by decide)
  · exact case_582
  · exfalso; exact absurd hpar (by decide)
  · exact case_584
  · exfalso; exact absurd hpar (by decide)
  · exact case_586
  · exfalso; exact absurd hpar (by decide)
  · exact case_588
  · exfalso; exact absurd hpar (by decide)
  · exact case_590
  · exfalso; exact absurd hpar (by decide)
  · exact case_592
  · exfalso; exact absurd hpar (by decide)
  · exact case_594
  · exfalso; exact absurd hpar (by decide)
  · exact case_596
  · exfalso; exact absurd hpar (by decide)
  · exact case_598
  · exfalso; exact absurd hpar (by decide)
  · exact case_600
  · exfalso; exact absurd hpar (by decide)
  · exact case_602
  · exfalso; exact absurd hpar (by decide)
  · exact case_604

def H1 : Prop := ∀ n : ℕ, 304 < n → n ≤ 604 → n % 2 = 0 → ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime

def H2 : Prop := ∀ n : ℕ, 604 < n → n % 2 = 0 → ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi hpar
  have h1 : 306 ≤ n := by omega
  rcases Nat.lt_or_ge n 331 with h331 | h331
  · exact block_306_330 n h1 (Nat.lt_succ_iff.mp h331) hpar
  rcases Nat.lt_or_ge n 356 with h356 | h356
  · exact block_331_355 n h331 (Nat.lt_succ_iff.mp h356) hpar
  rcases Nat.lt_or_ge n 381 with h381 | h381
  · exact block_356_380 n h356 (Nat.lt_succ_iff.mp h381) hpar
  rcases Nat.lt_or_ge n 406 with h406 | h406
  · exact block_381_405 n h381 (Nat.lt_succ_iff.mp h406) hpar
  rcases Nat.lt_or_ge n 431 with h431 | h431
  · exact block_406_430 n h406 (Nat.lt_succ_iff.mp h431) hpar
  rcases Nat.lt_or_ge n 456 with h456 | h456
  · exact block_431_455 n h431 (Nat.lt_succ_iff.mp h456) hpar
  rcases Nat.lt_or_ge n 481 with h481 | h481
  · exact block_456_480 n h456 (Nat.lt_succ_iff.mp h481) hpar
  rcases Nat.lt_or_ge n 506 with h506 | h506
  · exact block_481_505 n h481 (Nat.lt_succ_iff.mp h506) hpar
  rcases Nat.lt_or_ge n 531 with h531 | h531
  · exact block_506_530 n h506 (Nat.lt_succ_iff.mp h531) hpar
  rcases Nat.lt_or_ge n 556 with h556 | h556
  · exact block_531_555 n h531 (Nat.lt_succ_iff.mp h556) hpar
  rcases Nat.lt_or_ge n 581 with h581 | h581
  · exact block_556_580 n h556 (Nat.lt_succ_iff.mp h581) hpar
  exact block_581_604 n h581 hhi hpar

theorem main : H1 → H2 → OMA.R_oeis_a154940_R2_H2_R1.H2 := by
  intro h1 h2 n hlo hpar
  by_cases hle : n ≤ 604
  · exact h1 n hlo hle hpar
  · exact h2 n (by omega) hpar

end OMA.R_oeis_a154940_R2_H2_R1_H2_R1
