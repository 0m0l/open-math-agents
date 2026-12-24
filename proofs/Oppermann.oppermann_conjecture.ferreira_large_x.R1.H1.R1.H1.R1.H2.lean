import OMAReductions.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1_H1_R1.H2 := by
  intro p q r x hp hpq hr hx1 hx2
  set a := p * r / q
  have hqa : q * a ≤ p * r := Nat.mul_div_le _ _
  have har : a ≤ r :=
    Nat.le_of_mul_le_mul_left (hqa.trans (Nat.mul_le_mul_right r (by omega))) (by omega)
  set e : ℝ := 1 / (2 : ℝ) - ((q : ℝ) - 2 * (p : ℝ)) / (4 * (q : ℝ)) with he0
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have he : e = (q + 2 * (p : ℝ)) / (4 * q) := by rw [he0]; field_simp; ring
  have hkey : (a : ℝ) + 1 ≤ r * e := by
    rw [he, mul_div_assoc', le_div_iff₀ (by positivity)]
    have : (q : ℝ) * a ≤ p * r := by exact_mod_cast hqa
    have : 8 * (q : ℝ) ≤ r := by exact_mod_cast hr
    have : 2 * (p : ℝ) + 1 ≤ q := by exact_mod_cast (by omega : 2 * p + 1 ≤ q)
    nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hpow : (2 : ℝ) ^ (a + 1) ≤ (x : ℝ) ^ e := by
    calc (2 : ℝ) ^ (a + 1) = (2 : ℝ) ^ (((a + 1 : ℕ) : ℝ)) := (Real.rpow_natCast 2 (a + 1)).symm
      _ ≤ (2 : ℝ) ^ ((r : ℝ) * e) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact hkey)
      _ = ((2 : ℝ) ^ r) ^ e := by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ ≤ (x : ℝ) ^ e :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hx1) (by rw [he]; positivity)
  have hW : 2 ^ (a + 1) ≤ ⌊(x : ℝ) ^ e⌋₊ := Nat.le_floor (by push_cast; exact hpow)
  set B := 2 ^ a
  have hB : 0 < B := by positivity
  have hrB : 2 ^ r = 2 ^ (r - a) * B := by rw [show B = 2 ^ a from rfl, ← pow_add, Nat.sub_add_cancel har]
  have hrB2 : 2 ^ (r + 1) = 2 * 2 ^ (r - a) * B := by rw [pow_succ, hrB]; ring
  have hk1 : x / B * B ≤ x := Nat.div_mul_le_self x B
  have hk2 : x < (x / B + 1) * B := by
    have := Nat.div_add_mod x B; have := Nat.mod_lt x hB; nlinarith
  refine ⟨x / B + 1, Finset.mem_Icc.2 ⟨?_, ?_⟩, fun m hm => Finset.mem_Ioc.2 ?_⟩
  · exact (Nat.lt_of_mul_lt_mul_right (by omega : 2 ^ (r - a) * B < (x / B + 1) * B)).le
  · rw [show r + 1 - a = r - a + 1 by omega, pow_succ]
    have : x / B < 2 * 2 ^ (r - a) :=
      Nat.lt_of_mul_lt_mul_right (by linarith : x / B * B < 2 * 2 ^ (r - a) * B)
    omega
  · rw [Finset.mem_Ioc] at hm
    have h2B : 2 ^ (a + 1) = 2 * B := by rw [pow_succ, show B = 2 ^ a from rfl]; ring
    exact ⟨by omega, by nlinarith⟩
