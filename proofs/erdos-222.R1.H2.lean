import OMAReductions.R_erdos_222_R1
import Mathlib

namespace E222H2

lemma nat_part (n : ℕ) : ∃ x s : ℕ, n < x ^ 2 + (s + 1) ^ 2 ∧ x ^ 2 + (s + 1) ^ 2 ≤ n + (2 * s + 1) ∧
    s ^ 4 ≤ 4 * n := by
  set x := Nat.sqrt n
  have hx1 : x * x ≤ n := Nat.sqrt_le n
  have hx2 : n < (x + 1) * (x + 1) := Nat.lt_succ_sqrt n
  set r := n - x * x with hr
  set s := Nat.sqrt r
  have hs1 : s * s ≤ r := Nat.sqrt_le r
  have hs2 : r < (s + 1) * (s + 1) := Nat.lt_succ_sqrt r
  have ex : (x + 1) * (x + 1) = x * x + 2 * x + 1 := by ring
  have es : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
  have hr2 : r ≤ 2 * x := by omega
  have hnr : n = x * x + r := by omega
  have ex2 : x ^ 2 = x * x := by ring
  have es2 : (s + 1) ^ 2 = s * s + 2 * s + 1 := by ring
  refine ⟨x, s, ?_, ?_, ?_⟩
  · rw [ex2, es2]; omega
  · rw [ex2, es2]; omega
  · have h1 : s ^ 4 = (s * s) * (s * s) := by ring
    have h2 : (s * s) * (s * s) ≤ r * r := Nat.mul_le_mul hs1 hs1
    have h3 : r * r ≤ (2 * x) * (2 * x) := Nat.mul_le_mul hr2 hr2
    nlinarith

end E222H2

theorem OMA.solution : OMA.R_erdos_222_R1.H2 := by
  unfold OMA.R_erdos_222_R1.H2
  refine ⟨5, fun n hn => ?_⟩
  obtain ⟨x, s, h1, h2, h3⟩ := E222H2.nat_part n
  refine ⟨x, s + 1, h1, ?_⟩
  set q := (n : ℝ) ^ ((1 : ℝ) / 4) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq4 : q ^ 4 = n := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hkey : ((2 * s + 1 : ℕ) : ℝ) ≤ 5 * q := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hs4 : ((s : ℝ)) ^ 4 ≤ 4 * n := by exact_mod_cast h3
    have hb : ((2 * s + 1 : ℕ) : ℝ) ^ 4 ≤ (5 * q) ^ 4 := by
      rw [mul_pow, hq4]
      push_cast
      have hs0 : (0 : ℝ) ≤ s := by positivity
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · subst h0; norm_num; linarith
      · have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast h0
        have : (2 * (s : ℝ) + 1) ^ 4 ≤ (3 * s) ^ 4 := by
          apply pow_le_pow_left₀ (by positivity); linarith
        nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp hb
  have h2' : ((x ^ 2 + (s + 1) ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) + ((2 * s + 1 : ℕ) : ℝ) := by
    exact_mod_cast h2
  linarith
