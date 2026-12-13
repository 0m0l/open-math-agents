import OMAReductions.R_OeisA2326_conjecture2_R2_H2_R1
-- Step OeisA2326.conjecture2.R2.H2.R1.H1: hypothesis H1 of reduction OeisA2326.conjecture2.R2.H2.R1
-- Credit: @lennyRug

namespace OMA.P_OeisA2326_conjecture2_R2_H2_R1_H1

def test (n : ℕ) : Bool :=
  (2 ^ (n - 1) % (n * n) != 1) || (n == 1093) || (n == 3511)

def chk : ℕ → ℕ → Bool
  | 0, lo => test lo
  | d + 1, lo => chk d lo && chk d (lo + 2 ^ d)

lemma chk_spec : ∀ d lo : ℕ, chk d lo = true → ∀ n : ℕ, lo ≤ n → n < lo + 2 ^ d →
    test n = true := by
  intro d
  induction d with
  | zero =>
    intro lo h n h1 h2
    have : n = lo := by simp at h2; omega
    subst this
    exact h
  | succ d ih =>
    intro lo h n h1 h2
    rw [chk, Bool.and_eq_true] at h
    by_cases hn : n < lo + 2 ^ d
    · exact ih lo h.1 n h1 hn
    · refine ih (lo + 2 ^ d) h.2 n (by omega) ?_
      rw [pow_succ] at h2
      omega

set_option maxHeartbeats 0 in
lemma c0 : chk 16 (1001 + 0 * 65536) = true := by decide +kernel

set_option maxHeartbeats 0 in
lemma c1 : chk 16 (1001 + 1 * 65536) = true := by decide +kernel

set_option maxHeartbeats 0 in
lemma c2 : chk 16 (1001 + 2 * 65536) = true := by decide +kernel

set_option maxHeartbeats 0 in
lemma c3 : chk 16 (1001 + 3 * 65536) = true := by decide +kernel

set_option maxHeartbeats 0 in
lemma c4 : chk 16 (1001 + 4 * 65536) = true := by decide +kernel

set_option maxHeartbeats 0 in
lemma c5 : chk 16 (1001 + 5 * 65536) = true := by decide +kernel

set_option maxHeartbeats 0 in
lemma c6 : chk 16 (1001 + 6 * 65536) = true := by decide +kernel

set_option maxHeartbeats 0 in
lemma c7 : chk 16 (1001 + 7 * 65536) = true := by decide +kernel

set_option maxHeartbeats 0 in
lemma c8 : chk 16 (1001 + 8 * 65536) = true := by decide +kernel

set_option maxHeartbeats 0 in
lemma c9 : chk 16 (1001 + 9 * 65536) = true := by decide +kernel

set_option maxHeartbeats 0 in
lemma c10 : chk 16 (1001 + 10 * 65536) = true := by decide +kernel

set_option maxHeartbeats 0 in
lemma c11 : chk 16 (1001 + 11 * 65536) = true := by decide +kernel

set_option maxHeartbeats 0 in
lemma c12 : chk 16 (1001 + 12 * 65536) = true := by decide +kernel

set_option maxHeartbeats 0 in
lemma c13 : chk 16 (1001 + 13 * 65536) = true := by decide +kernel

set_option maxHeartbeats 0 in
lemma c14 : chk 16 (1001 + 14 * 65536) = true := by decide +kernel

set_option maxHeartbeats 0 in
lemma c15 : chk 16 (1001 + 15 * 65536) = true := by decide +kernel

lemma chunks : ∀ i : ℕ, i < 16 → chk 16 (1001 + i * 65536) = true := by
  intro i hi
  interval_cases i
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15

lemma c1093 : ¬ 1093 ^ 3 ∣ 2 ^ (1093 - 1) - 1 := by decide +kernel

lemma c3511 : ¬ 3511 ^ 3 ∣ 2 ^ (3511 - 1) - 1 := by decide +kernel

end OMA.P_OeisA2326_conjecture2_R2_H2_R1_H1

open OMA.P_OeisA2326_conjecture2_R2_H2_R1_H1 in
theorem OMA.solution : OMA.R_OeisA2326_conjecture2_R2_H2_R1.H1 := by
  intro p hp h1 h2 hd
  have hi : (p - 1001) / 65536 < 16 := by omega
  have ht := chk_spec 16 (1001 + (p - 1001) / 65536 * 65536) (chunks _ hi) p (by omega)
    (by norm_num; omega)
  have hpos : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  have hmod : 2 ^ (p - 1) % (p * p) = 1 := by
    obtain ⟨k, hk⟩ := hd
    have h3 : 2 ^ (p - 1) = 1 + p * p * k := by
      rw [pow_two] at hk
      omega
    rw [h3, Nat.add_mul_mod_self_left]
    apply Nat.mod_eq_of_lt
    nlinarith
  simp only [test, hmod, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at ht
  rcases ht with rfl | rfl
  · exact c1093
  · exact c3511
