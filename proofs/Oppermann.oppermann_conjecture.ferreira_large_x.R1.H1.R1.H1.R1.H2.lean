import OMAReductions.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1_H1_R1
import Mathlib

-- Step Oppermann.oppermann_conjecture.ferreira_large_x.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction
-- Oppermann.oppermann_conjecture.ferreira_large_x.R1.H1.R1.H1.R1.
-- With a = p r / q, B = 2^a and e = 1/2 - (q - 2p)/(4q) = (q + 2p)/(4q): since 8q <= r and q*a <= p*r,
-- a + 1 <= r e, so 2B = 2^(a+1) <= (2^r)^e <= x^e and 2B <= floor (x^e). Take j = x / B + 1:
-- x < j B and (j + 1) B <= x + 2B, and 2^(r-a) <= j <= 2^(r+1-a) because 2^r <= x < 2^(r+1).

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1_H1_R1.H2 := by
  intro p q r x hp hpq hr hx1 hx2
  set a : ℕ := p * r / q with ha_def
  have hqa : q * a ≤ p * r := Nat.mul_div_le (p * r) q
  have ha_le : a ≤ r := by
    have hmul2 : p * r ≤ q * r := Nat.mul_le_mul_right r (by omega)
    exact Nat.le_of_mul_le_mul_left (hqa.trans hmul2) (by omega)
  set e : ℝ := 1 / (2 : ℝ) - ((q : ℝ) - 2 * (p : ℝ)) / (4 * (q : ℝ)) with he_def
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have he_eq : e = ((q : ℝ) + 2 * (p : ℝ)) / (4 * (q : ℝ)) := by
    have hq4 : (4 : ℝ) * (q : ℝ) ≠ 0 := by positivity
    have hq0' : (q : ℝ) ≠ 0 := ne_of_gt hq0
    first
      | (rw [he_def, sub_eq_iff_eq_add, div_add_div_same, eq_div_iff hq4]; ring)
      | (rw [he_def]; field_simp; ring)
      | (rw [he_def]; field_simp)
  have he0 : 0 ≤ e := by rw [he_eq]; positivity
  have hqa_r : (q : ℝ) * (a : ℝ) ≤ (p : ℝ) * (r : ℝ) := by exact_mod_cast hqa
  have hr_r : 8 * (q : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hpq_r : 2 * (p : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (show 2 * p + 1 ≤ q by omega)
  have hrnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have key : ((a : ℝ) + 1) ≤ (r : ℝ) * e := by
    rw [he_eq, mul_div_assoc', le_div_iff₀ (by positivity)]
    have h1 : 0 ≤ (r : ℝ) * ((q : ℝ) - 2 * (p : ℝ) - 1) := mul_nonneg hrnn (by linarith)
    nlinarith
  have hpowle : (2 : ℝ) ^ (a + 1) ≤ (x : ℝ) ^ e := by
    calc (2 : ℝ) ^ (a + 1) = (2 : ℝ) ^ (((a + 1 : ℕ) : ℝ)) := (Real.rpow_natCast 2 (a + 1)).symm
      _ ≤ (2 : ℝ) ^ ((r : ℝ) * e) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
      _ = ((2 : ℝ) ^ r) ^ e := by rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      _ ≤ (x : ℝ) ^ e := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hx1) he0
  have hW : 2 ^ (a + 1) ≤ ⌊(x : ℝ) ^ e⌋₊ := by
    apply Nat.le_floor
    push_cast
    exact hpowle
  set B : ℕ := 2 ^ a with hB_def
  have hB : 0 < B := by rw [hB_def]; positivity
  have h2B : 2 ^ (a + 1) = B + B := by rw [pow_succ, hB_def]; ring
  set c : ℕ := 2 ^ (r - a) with hc_def
  have hrB : 2 ^ r = c * B := by rw [hc_def, hB_def, ← pow_add, Nat.sub_add_cancel ha_le]
  have hc2 : 2 ^ (r + 1 - a) = 2 * c := by
    rw [show r + 1 - a = r - a + 1 by omega, pow_succ, hc_def]
    ring
  have hk1 : x / B * B ≤ x := Nat.div_mul_le_self x B
  have hk2 : x < x / B * B + B := by
    have h := Nat.div_add_mod x B
    rw [mul_comm] at h
    have := Nat.mod_lt x hB
    omega
  have hlow : c * B < (x / B + 1) * B := by
    have e1 : (x / B + 1) * B = x / B * B + B := by ring
    omega
  have hup : x / B * B < (2 * c) * B := by
    have e1 : 2 ^ (r + 1) = (2 * c) * B := by rw [pow_succ, hrB]; ring
    omega
  have hcj : c < x / B + 1 := by
    first
      | exact Nat.lt_of_mul_lt_mul_right hlow
      | exact lt_of_mul_lt_mul_right hlow (Nat.zero_le _)
  have hjc : x / B < 2 * c := by
    first
      | exact Nat.lt_of_mul_lt_mul_right hup
      | exact lt_of_mul_lt_mul_right hup (Nat.zero_le _)
  refine ⟨x / B + 1, ?_, ?_⟩
  · rw [Finset.mem_Icc, hc2]
    constructor <;> omega
  · intro m hm
    rw [Finset.mem_Ioc] at hm ⊢
    try rw [← he_def]
    have e1 : (x / B + 1) * B = x / B * B + B := by ring
    have e2 : (x / B + 1 + 1) * B = x / B * B + B + B := by ring
    constructor <;> omega
