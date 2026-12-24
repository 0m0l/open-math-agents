import OMAReductions.R_oeis_a154940_R2
import Mathlib

/-! Threshold split for H2 of oeis-a154940.R2 at n = 304 (150 cases). -/

namespace OMA.R_oeis_a154940_R2_H2_R1

open OMA.S_oeis_a154940

private lemma luc_0 : lucas 0 = 2 := by decide
private lemma luc_3 : lucas 3 = 4 := by decide
private lemma luc_5 : lucas 5 = 11 := by decide
private lemma luc_6 : lucas 6 = 18 := by decide
private lemma luc_9 : lucas 9 = 76 := by decide
private lemma cat_0 : catalan 0 = 1 := catalan_zero
private lemma cat_2 : catalan 2 = 2 := by rw [catalan_eq_centralBinom_div]; decide
private lemma cat_3 : catalan 3 = 5 := by rw [catalan_eq_centralBinom_div]; decide
private lemma not_pow2_2 : ¬ ∃ k : ℕ, 2 + 1 = 2 ^ k := by
  rintro ⟨k, hk⟩
  have hlt : k < 4 := by
    by_contra hge
    have : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> norm_num at hk

private theorem block_3_22 (m : ℕ) (hlo : 3 ≤ m) (hhi : m ≤ 22) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (2 * m - (lucas s + catalan t)).Prime := by
  interval_cases m
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨6, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_6, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨6, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_6, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩

private theorem block_23_42 (m : ℕ) (hlo : 23 ≤ m) (hhi : m ≤ 42) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (2 * m - (lucas s + catalan t)).Prime := by
  interval_cases m
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨0, 3, ⟨fun _ => ⟨2, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨6, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_6, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨0, 3, ⟨fun _ => ⟨2, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨6, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_6, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩

private theorem block_43_62 (m : ℕ) (hlo : 43 ≤ m) (hhi : m ≤ 62) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (2 * m - (lucas s + catalan t)).Prime := by
  interval_cases m
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨6, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_6, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨9, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_9, cat_0]; norm_num⟩
  · exact ⟨6, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_6, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨6, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_6, cat_0]; norm_num⟩
  · exact ⟨6, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_6, cat_0]; norm_num⟩
  · exact ⟨9, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_9, cat_0]; norm_num⟩

private theorem block_63_82 (m : ℕ) (hlo : 63 ≤ m) (hhi : m ≤ 82) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (2 * m - (lucas s + catalan t)).Prime := by
  interval_cases m
  · exact ⟨6, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_6, cat_0]; norm_num⟩
  · exact ⟨6, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_6, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨9, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_9, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨6, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_6, cat_0]; norm_num⟩
  · exact ⟨9, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_9, cat_0]; norm_num⟩
  · exact ⟨6, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_6, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨6, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_6, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨0, 3, ⟨fun _ => ⟨2, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩

private theorem block_83_102 (m : ℕ) (hlo : 83 ≤ m) (hhi : m ≤ 102) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (2 * m - (lucas s + catalan t)).Prime := by
  interval_cases m
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨9, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_9, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨9, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_9, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨0, 3, ⟨fun _ => ⟨2, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
  · exact ⟨9, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_9, cat_0]; norm_num⟩
  · exact ⟨6, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_6, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩

private theorem block_103_122 (m : ℕ) (hlo : 103 ≤ m) (hhi : m ≤ 122) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (2 * m - (lucas s + catalan t)).Prime := by
  interval_cases m
  · exact ⟨0, 3, ⟨fun _ => ⟨2, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
  · exact ⟨9, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_9, cat_0]; norm_num⟩
  · exact ⟨6, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_6, cat_0]; norm_num⟩
  · exact ⟨6, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_6, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨6, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_6, cat_0]; norm_num⟩
  · exact ⟨3, 3, ⟨fun _ => ⟨2, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_3]; norm_num⟩
  · exact ⟨6, 3, ⟨fun _ => ⟨2, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_6, cat_3]; norm_num⟩
  · exact ⟨5, 2, ⟨fun h => absurd h (by norm_num), fun h => absurd h not_pow2_2⟩, by rw [luc_5, cat_2]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨9, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_9, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩

private theorem block_123_142 (m : ℕ) (hlo : 123 ≤ m) (hhi : m ≤ 142) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (2 * m - (lucas s + catalan t)).Prime := by
  interval_cases m
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨6, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_6, cat_0]; norm_num⟩
  · exact ⟨9, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_9, cat_0]; norm_num⟩
  · exact ⟨6, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_6, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨6, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_6, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨0, 3, ⟨fun _ => ⟨2, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨6, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_6, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨0, 3, ⟨fun _ => ⟨2, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_3]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩

private theorem block_143_152 (m : ℕ) (hlo : 143 ≤ m) (hhi : m ≤ 152) :
    ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (2 * m - (lucas s + catalan t)).Prime := by
  interval_cases m
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨6, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_6, cat_0]; norm_num⟩
  · exact ⟨3, 3, ⟨fun _ => ⟨2, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_3]; norm_num⟩
  · exact ⟨6, 3, ⟨fun _ => ⟨2, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_6, cat_3]; norm_num⟩
  · exact ⟨0, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_0, cat_0]; norm_num⟩
  · exact ⟨3, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_3, cat_0]; norm_num⟩
  · exact ⟨6, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_6, cat_0]; norm_num⟩
  · exact ⟨6, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_6, cat_0]; norm_num⟩
  · exact ⟨9, 0, ⟨fun _ => ⟨0, by norm_num⟩, fun _ => by norm_num⟩, by rw [luc_9, cat_0]; norm_num⟩

def H1 : Prop := ∀ n : ℕ, 5 ≤ n → n ≤ 304 → n % 2 = 0 → ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime

def H2 : Prop := ∀ n : ℕ, 304 < n → n % 2 = 0 → ∃ s t : ℕ, ((3 ∣ s) ↔ ∃ k : ℕ, t + 1 = 2 ^ k) ∧ (n - (lucas s + catalan t)).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi hpar
  have hn : n = 2 * (n / 2) := by omega
  have hm1 : 3 ≤ n / 2 := by omega
  have hm2 : n / 2 ≤ 152 := by omega
  rw [hn]
  set m := n / 2
  rcases Nat.lt_or_ge m 23 with h23 | h23
  · exact block_3_22 m hm1 (Nat.lt_succ_iff.mp h23)
  rcases Nat.lt_or_ge m 43 with h43 | h43
  · exact block_23_42 m h23 (Nat.lt_succ_iff.mp h43)
  rcases Nat.lt_or_ge m 63 with h63 | h63
  · exact block_43_62 m h43 (Nat.lt_succ_iff.mp h63)
  rcases Nat.lt_or_ge m 83 with h83 | h83
  · exact block_63_82 m h63 (Nat.lt_succ_iff.mp h83)
  rcases Nat.lt_or_ge m 103 with h103 | h103
  · exact block_83_102 m h83 (Nat.lt_succ_iff.mp h103)
  rcases Nat.lt_or_ge m 123 with h123 | h123
  · exact block_103_122 m h103 (Nat.lt_succ_iff.mp h123)
  rcases Nat.lt_or_ge m 143 with h143 | h143
  · exact block_123_142 m h123 (Nat.lt_succ_iff.mp h143)
  exact block_143_152 m h143 hm2

theorem main : H1 → H2 → OMA.R_oeis_a154940_R2.H2 := by
  intro h1 h2 n hlo hpar
  rcases Nat.lt_or_ge 304 n with h | h
  · exact h2 n h hpar
  · exact h1 n hlo h hpar

end OMA.R_oeis_a154940_R2_H2_R1
