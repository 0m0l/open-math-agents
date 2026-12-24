import OMAReductions.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Step: hypothesis H2 of the reduction. Put t = r / (8q), a = p r / q, b = (2p + q) r / (4q).
-- From the floor bounds q a <= p r, (2p + q) r < 4q (b + 1), 8q t <= r and q >= 2p + 1 we get
-- b >= a + 2t. For t >= 8q + 5 we have r < 8q (t + 1) <= 8q 2^t and 8q + 6 <= 2^t, hence
-- r + 5 + 2^t <= 2^t 2^t, and the bound follows after multiplying by 2^a.

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1_H1_R1_H1_R1.H2
  intro p q hp hpq
  rw [Filter.eventually_atTop]
  refine ⟨(8 * q + 5) * (8 * q), fun r hr => ?_⟩
  have hq : 0 < 8 * q := by omega
  have hu : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ]; omega
  set t := r / (8 * q) with ht_def
  set a := p * r / q with ha_def
  set b := (2 * p + q) * r / (4 * q) with hb_def
  have ht : 8 * q + 5 ≤ t := (Nat.le_div_iff_mul_le hq).mpr hr
  have htr : t * (8 * q) ≤ r := Nat.div_mul_le_self r (8 * q)
  have hrt : r < 8 * q * (t + 1) := Nat.lt_mul_div_succ r hq
  have ha : a * q ≤ p * r := Nat.div_mul_le_self (p * r) q
  have hb : (2 * p + q) * r < 4 * q * (b + 1) := Nat.lt_mul_div_succ _ (by omega)
  have hab : a + 2 * t ≤ b := by
    by_contra h
    push_neg at h
    have h1 : 4 * q * (b + 1) ≤ 4 * q * (a + 2 * t) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (4 * p + 1) * r ≤ (2 * p + q) * r := Nat.mul_le_mul_right r (by omega)
    nlinarith
  have key : r + 5 + 2 ^ t ≤ 2 ^ t * 2 ^ t := by
    have hU := hu t
    have e1 : 8 * q * (t + 1) ≤ 8 * q * 2 ^ t := Nat.mul_le_mul_left _ hU
    have e2 : (8 * q + 6) * 2 ^ t ≤ 2 ^ t * 2 ^ t := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  calc (r + 5 + 2 ^ t) * 2 ^ a ≤ (2 ^ t * 2 ^ t) * 2 ^ a := Nat.mul_le_mul_right _ key
    _ = 2 ^ (a + 2 * t) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
