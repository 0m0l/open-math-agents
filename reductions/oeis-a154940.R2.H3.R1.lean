import OMAReductions.R_oeis_a154940_R2
import Mathlib

/-! Threshold split for H3 of oeis-a154940.R2 at n = 303 (150 cases). -/

namespace OMA.R_oeis_a154940_R2_H3_R1

open OMA.S_oeis_a154940

private lemma luc_1 : lucas 1 = 1 := by decide
private lemma luc_2 : lucas 2 = 3 := by decide
private lemma luc_4 : lucas 4 = 7 := by decide
private lemma luc_5 : lucas 5 = 11 := by decide
private lemma luc_7 : lucas 7 = 29 := by decide
private lemma luc_10 : lucas 10 = 123 := by decide
private lemma luc_11 : lucas 11 = 199 := by decide
private lemma cat_0 : catalan 0 = 1 := catalan_zero
private lemma cat_3 : catalan 3 = 5 := by rw [catalan_eq_centralBinom_div]; decide

private theorem block_2_21 (m : ℕ) (hlo : 2 ≤ m) (hhi : m ≤ 21) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (2 * m + 1 - (lucas s + catalan t)).Prime := by
  interval_cases m
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨5, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_5, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨4, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_4, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩

private theorem block_22_41 (m : ℕ) (hlo : 22 ≤ m) (hhi : m ≤ 41) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (2 * m + 1 - (lucas s + catalan t)).Prime := by
  interval_cases m
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨5, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_5, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨5, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_5, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨4, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_4, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨4, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_4, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩

private theorem block_42_61 (m : ℕ) (hlo : 42 ≤ m) (hhi : m ≤ 61) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (2 * m + 1 - (lucas s + catalan t)).Prime := by
  interval_cases m
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨7, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_7, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨5, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_5, cat_0]; norm_num⟩
  · exact ⟨4, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_4, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨5, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_5, cat_0]; norm_num⟩
  · exact ⟨4, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_4, cat_0]; norm_num⟩
  · exact ⟨5, 3, ⟨fun _ => ⟨2, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_5, cat_3]; norm_num⟩

private theorem block_62_81 (m : ℕ) (hlo : 62 ≤ m) (hhi : m ≤ 81) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (2 * m + 1 - (lucas s + catalan t)).Prime := by
  interval_cases m
  · exact ⟨5, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_5, cat_0]; norm_num⟩
  · exact ⟨7, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_7, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨7, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_7, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨4, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_4, cat_0]; norm_num⟩
  · exact ⟨4, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_4, cat_0]; norm_num⟩
  · exact ⟨5, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_5, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨4, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_4, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨5, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_5, cat_0]; norm_num⟩

private theorem block_82_101 (m : ℕ) (hlo : 82 ≤ m) (hhi : m ≤ 101) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (2 * m + 1 - (lucas s + catalan t)).Prime := by
  interval_cases m
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨1, 3, ⟨fun _ => ⟨2, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_3]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨5, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_5, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨4, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_4, cat_0]; norm_num⟩
  · exact ⟨4, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_4, cat_0]; norm_num⟩
  · exact ⟨5, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_5, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩

private theorem block_102_121 (m : ℕ) (hlo : 102 ≤ m) (hhi : m ≤ 121) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (2 * m + 1 - (lucas s + catalan t)).Prime := by
  interval_cases m
  · exact ⟨4, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_4, cat_0]; norm_num⟩
  · exact ⟨4, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_4, cat_0]; norm_num⟩
  · exact ⟨5, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_5, cat_0]; norm_num⟩
  · exact ⟨5, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_5, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨11, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_11, cat_0]; norm_num⟩
  · exact ⟨4, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_4, cat_0]; norm_num⟩
  · exact ⟨7, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_7, cat_0]; norm_num⟩
  · exact ⟨5, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_5, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨5, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_5, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩

private theorem block_122_141 (m : ℕ) (hlo : 122 ≤ m) (hhi : m ≤ 141) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (2 * m + 1 - (lucas s + catalan t)).Prime := by
  interval_cases m
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨4, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_4, cat_0]; norm_num⟩
  · exact ⟨4, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_4, cat_0]; norm_num⟩
  · exact ⟨5, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_5, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨7, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_7, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨5, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_5, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨5, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_5, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨4, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_4, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩

private theorem block_142_151 (m : ℕ) (hlo : 142 ≤ m) (hhi : m ≤ 151) :
    ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (2 * m + 1 - (lucas s + catalan t)).Prime := by
  interval_cases m
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨4, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_4, cat_0]; norm_num⟩
  · exact ⟨4, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_4, cat_0]; norm_num⟩
  · exact ⟨5, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_5, cat_0]; norm_num⟩
  · exact ⟨1, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_1, cat_0]; norm_num⟩
  · exact ⟨2, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_2, cat_0]; norm_num⟩
  · exact ⟨7, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_7, cat_0]; norm_num⟩
  · exact ⟨4, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_4, cat_0]; norm_num⟩
  · exact ⟨10, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_10, cat_0]; norm_num⟩

def H1 : Prop := ∀ n : ℕ, 5 ≤ n → n ≤ 303 → n % 2 = 1 → ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime

def H2 : Prop := ∀ n : ℕ, 303 < n → n % 2 = 1 → ∃ s t : ℕ, ((¬ 3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi hpar
  have hn : n = 2 * (n / 2) + 1 := by omega
  have hm1 : 2 ≤ n / 2 := by omega
  have hm2 : n / 2 ≤ 151 := by omega
  rw [hn]
  set m := n / 2
  rcases Nat.lt_or_ge m 22 with h22 | h22
  · exact block_2_21 m hm1 (Nat.lt_succ_iff.mp h22)
  rcases Nat.lt_or_ge m 42 with h42 | h42
  · exact block_22_41 m h22 (Nat.lt_succ_iff.mp h42)
  rcases Nat.lt_or_ge m 62 with h62 | h62
  · exact block_42_61 m h42 (Nat.lt_succ_iff.mp h62)
  rcases Nat.lt_or_ge m 82 with h82 | h82
  · exact block_62_81 m h62 (Nat.lt_succ_iff.mp h82)
  rcases Nat.lt_or_ge m 102 with h102 | h102
  · exact block_82_101 m h82 (Nat.lt_succ_iff.mp h102)
  rcases Nat.lt_or_ge m 122 with h122 | h122
  · exact block_102_121 m h102 (Nat.lt_succ_iff.mp h122)
  rcases Nat.lt_or_ge m 142 with h142 | h142
  · exact block_122_141 m h122 (Nat.lt_succ_iff.mp h142)
  exact block_142_151 m h142 hm2

theorem main : H1 → H2 → OMA.R_oeis_a154940_R2.H3 := by
  intro h1 h2 n hlo hpar
  rcases Nat.lt_or_ge 303 n with h | h
  · exact h2 n h hpar
  · exact h1 n hlo h hpar

end OMA.R_oeis_a154940_R2_H3_R1
