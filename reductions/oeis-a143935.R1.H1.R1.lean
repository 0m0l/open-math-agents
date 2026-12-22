import OMAReductions.R_oeis_a143935_R1
import Mathlib

namespace OMA.R_oeis_a143935_R1_H1_R1

/-- The lower rational approximation to the logarithmic exponent. -/
def H1 : Prop := (4941 : ℝ) / 2828 ≤ Real.log 127 / Real.log 16

/-- The upper rational approximation to the logarithmic exponent. -/
def H2 : Prop := Real.log 127 / Real.log 16 ≤ (3089 : ℝ) / 1768

/-- A finite certificate using only natural-number arithmetic. -/
def H3 : Prop := ∀ n : ℕ, 0 < n → n ≤ 50000 → n ≠ 15 →
  ∃ p : ℕ, Nat.Prime p ∧ n ^ 3089 ≤ p ^ 1768 ∧ p ^ 2828 ≤ (n + 1) ^ 4941

lemma lower_certificate
    (hK : Real.log 127 / Real.log 16 ≤ (3089 : ℝ) / 1768)
    {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (h : n ^ 3089 ≤ p ^ 1768) :
    (n : ℝ) ^ (Real.log 127 / Real.log 16) ≤ (p : ℝ) := by
  rw [Real.rpow_le_iff_le_log (by exact_mod_cast hn) (by exact_mod_cast hp)]
  have hr : ((n ^ 3089 : ℕ) : ℝ) ≤ ((p ^ 1768 : ℕ) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_pow, Nat.cast_pow] at hr
  have hl := Real.log_le_log (by positivity) hr
  simp only [Real.log_pow, Nat.cast_ofNat] at hl
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := Real.log_nonneg hn1
  have hb := mul_nonneg (sub_nonneg.mpr hK) hlog
  nlinarith

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 1000000 in
lemma upper_certificate
    (hK : (4941 : ℝ) / 2828 ≤ Real.log 127 / Real.log 16)
    {n p : ℕ} (hp : 0 < p) (h : p ^ 2828 ≤ (n + 1) ^ 4941) :
    (p : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (Real.log 127 / Real.log 16) := by
  rw [Nat.cast_add, Nat.cast_one]
  apply Real.le_rpow_of_log_le (by exact_mod_cast Nat.zero_lt_succ n)
  have hr : ((p ^ 2828 : ℕ) : ℝ) ≤ (((n + 1) ^ 4941 : ℕ) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_pow, Nat.cast_pow] at hr
  have hl := Real.log_le_log (by positivity) hr
  simp only [Real.log_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hl
  have hlog : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)
  have hb := mul_nonneg (sub_nonneg.mpr hK) hlog
  clear hr h hp hK
  nlinarith

lemma sixteen_rpow : (16 : ℝ) ^ (Real.log 127 / Real.log 16) = 127 := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  have h : Real.log (16 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [h]
  exact Real.exp_log (by norm_num)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a143935_R1.H1 := by
  intro hlow hhigh hcert n hn hN
  by_cases h15 : n = 15
  · subst n
    refine ⟨127, by norm_num, ?_, ?_⟩
    · have hK0 : 0 ≤ Real.log 127 / Real.log 16 := (by norm_num : (0 : ℝ) ≤ 4941 / 2828).trans hlow
      calc
        (15 : ℝ) ^ (Real.log 127 / Real.log 16) ≤
            (16 : ℝ) ^ (Real.log 127 / Real.log 16) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) hK0
        _ = 127 := sixteen_rpow
    · simpa using sixteen_rpow.ge
  · obtain ⟨p, hp, hl, hu⟩ := hcert n hn hN h15
    exact ⟨p, hp, lower_certificate hhigh hn hp.pos hl, upper_certificate hlow hp.pos hu⟩

end OMA.R_oeis_a143935_R1_H1_R1
