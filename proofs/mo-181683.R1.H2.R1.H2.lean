import OMAReductions.R_mo_181683_R1_H2_R1
import Mathlib

/-!
# Cone size window and second norm equation for mo-181683.R1.H2

Proves `OMA.R_mo_181683_R1_H2_R1.H2`: in the cone `2 * d <= u * v` with `d >= 2`, the Pell
equations `d^2 = 2 * a^2 * u * A + 1` and `d^2 + 1 = 2 * b^2 * v * B` yield `9 * d^2 <= a^2 * b^2`,
hence `18 * u * A < b^2` and `18 * v * B <= a^2`. Combining with the cross divisibilities produces
positive `m, n` satisfying `a^2 = u * m + v * B`, `b^2 = v * n + u * A`, the size window, the
second norm equation, and `m * n = u * v + 2 * d + A * B`.
-/

theorem OMA.solution : OMA.R_mo_181683_R1_H2_R1.H2 := by
  intro a b u v A B d hd hd1 hd2 hab hcone hdvd1 hdvd2
  have hd2_ge4 : 4 ≤ d ^ 2 := by nlinarith only [hd]
  have hauA_pos : 0 < a ^ 2 * (u * A) := by
    have hmul : 2 * (a ^ 2 * (u * A)) + 1 = d ^ 2 := by
      linarith only [hd1, show 2 * a ^ 2 * (u * A) = 2 * (a ^ 2 * (u * A)) by ring]
    omega
  have ha_pos : 0 < a := by
    by_contra h
    have ha0 : a = 0 := by omega
    rw [ha0] at hauA_pos
    simp at hauA_pos
  have hu_pos : 0 < u := by
    by_contra h
    have hu0 : u = 0 := by omega
    rw [hu0] at hauA_pos
    simp at hauA_pos
  have hA_pos : 0 < A := by
    by_contra h
    have hA0 : A = 0 := by omega
    rw [hA0] at hauA_pos
    simp at hauA_pos
  have hbvB_pos : 0 < b ^ 2 * (v * B) := by
    have hmul : 2 * (b ^ 2 * (v * B)) = d ^ 2 + 1 := by
      linarith only [hd2, show 2 * b ^ 2 * (v * B) = 2 * (b ^ 2 * (v * B)) by ring]
    omega
  have hb_pos : 0 < b := by
    by_contra h
    have hb0 : b = 0 := by omega
    rw [hb0] at hbvB_pos
    simp at hbvB_pos
  have hv_pos : 0 < v := by
    by_contra h
    have hv0 : v = 0 := by omega
    rw [hv0] at hbvB_pos
    simp at hbvB_pos
  have hB_pos : 0 < B := by
    by_contra h
    have hB0 : B = 0 := by omega
    rw [hB0] at hbvB_pos
    simp at hbvB_pos
  have h3d : 3 * d ≤ a * b := by omega
  have h2ab : 2 * (a * b) ≤ 3 * (u * v) := by omega
  have h9d2 : 9 * d ^ 2 ≤ a ^ 2 * b ^ 2 := by
    have hsq : (3 * d) ^ 2 ≤ (a * b) ^ 2 := Nat.pow_le_pow_left h3d 2
    linarith only [hsq, show (3 * d) ^ 2 = 9 * d ^ 2 by ring,
      show (a * b) ^ 2 = a ^ 2 * b ^ 2 by ring]
  have h18uA : 18 * (u * A) < b ^ 2 := by
    have hmul : a ^ 2 * (18 * (u * A)) < a ^ 2 * b ^ 2 := by
      have h9 : 9 * (2 * a ^ 2 * (u * A) + 1) ≤ a ^ 2 * b ^ 2 := by rw [← hd1]; exact h9d2
      linarith only [h9, show 9 * (2 * a ^ 2 * (u * A) + 1) = a ^ 2 * (18 * (u * A)) + 9 by ring]
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hb_ge5 : 5 ≤ b := by
    have hb2_gt18 : 18 < b ^ 2 := by
      have h1 : 1 ≤ u * A := Nat.mul_pos hu_pos hA_pos
      omega
    by_contra hlt
    have hb4 : b ≤ 4 := by omega
    nlinarith only [hb4, hb2_gt18]
  have h18vB : 18 * (v * B) ≤ a ^ 2 := by
    have hb2_gt9 : 9 < b ^ 2 := by nlinarith only [hb_ge5]
    have hmul : b ^ 2 * (18 * (v * B)) < b ^ 2 * (a ^ 2 + 1) := by
      have h9 : 9 * (2 * b ^ 2 * (v * B)) ≤ a ^ 2 * b ^ 2 + 9 := by
        rw [← hd2]; exact Nat.add_le_add_right h9d2 9
      linarith only [h9, hb2_gt9,
        show 9 * (2 * b ^ 2 * (v * B)) = b ^ 2 * (18 * (v * B)) by ring,
        show b ^ 2 * (a ^ 2 + 1) = a ^ 2 * b ^ 2 + b ^ 2 by ring]
    have hlt := Nat.lt_of_mul_lt_mul_left hmul
    omega
  have h18v : 18 * v ≤ a ^ 2 := by
    have hv_le : v ≤ v * B := Nat.le_mul_of_pos_right v hB_pos
    omega
  have h18u : 18 * u < b ^ 2 := by
    have hu_le : u ≤ u * A := Nat.le_mul_of_pos_right u hA_pos
    omega
  have hw1 : 12 * b ≤ u * a := by
    have hmul : 3 * v * a * (12 * b) ≤ 3 * v * a * (u * a) := by
      have h1 : 18 * v * (2 * (a * b)) ≤ a ^ 2 * (3 * (u * v)) := Nat.mul_le_mul h18v h2ab
      linarith only [h1,
        show 3 * v * a * (12 * b) = 18 * v * (2 * (a * b)) by ring,
        show 3 * v * a * (u * a) = a ^ 2 * (3 * (u * v)) by ring]
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have hw3 : 12 * a < v * b := by
    have hmul : 3 * u * b * (12 * a) < 3 * u * b * (v * b) := by
      have h2ab_pos : 0 < 2 * (a * b) := by positivity
      have h1 : 18 * u * (2 * (a * b)) < b ^ 2 * (2 * (a * b)) :=
        Nat.mul_lt_mul_of_pos_right h18u h2ab_pos
      have h2 : b ^ 2 * (2 * (a * b)) ≤ b ^ 2 * (3 * (u * v)) := Nat.mul_le_mul_left (b ^ 2) h2ab
      have h3 := lt_of_lt_of_le h1 h2
      linarith only [h3,
        show 3 * u * b * (12 * a) = 18 * u * (2 * (a * b)) by ring,
        show 3 * u * b * (v * b) = b ^ 2 * (3 * (u * v)) by ring]
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hvB_lt : v * B < a ^ 2 := by omega
  have huA_lt : u * A < b ^ 2 := by omega
  obtain ⟨mZ, hmZ⟩ := hdvd1
  have hmZ_pos : 0 < mZ := by
    have hltZ : ((v * B : ℕ) : ℤ) < ((a ^ 2 : ℕ) : ℤ) := by exact_mod_cast hvB_lt
    push_cast at hltZ
    have hz : (0 : ℤ) < (a : ℤ) ^ 2 - v * B := by linarith only [hltZ]
    rw [hmZ] at hz
    have huZ : (0 : ℤ) < u := by exact_mod_cast hu_pos
    nlinarith only [hz, huZ]
  set m : ℕ := mZ.toNat
  have hm_cast : (m : ℤ) = mZ := Int.toNat_of_nonneg hmZ_pos.le
  have hm_pos : 0 < m := by omega
  have hm_eq : a ^ 2 = u * m + v * B := by
    have hz : (a : ℤ) ^ 2 = u * m + v * B := by
      rw [hm_cast]
      linarith only [hmZ]
    exact_mod_cast hz
  obtain ⟨nZ, hnZ⟩ := hdvd2
  have hnZ_pos : 0 < nZ := by
    have hltZ : ((u * A : ℕ) : ℤ) < ((b ^ 2 : ℕ) : ℤ) := by exact_mod_cast huA_lt
    push_cast at hltZ
    have hz : (0 : ℤ) < (b : ℤ) ^ 2 - u * A := by linarith only [hltZ]
    rw [hnZ] at hz
    have hvZ : (0 : ℤ) < v := by exact_mod_cast hv_pos
    nlinarith only [hz, hvZ]
  set n : ℕ := nZ.toNat
  have hn_cast : (n : ℤ) = nZ := Int.toNat_of_nonneg hnZ_pos.le
  have hn_pos : 0 < n := by omega
  have hn_eq : b ^ 2 = v * n + u * A := by
    have hz : (b : ℤ) ^ 2 = v * n + u * A := by
      rw [hn_cast]
      linarith only [hnZ]
    exact_mod_cast hz
  have hu_lt_a2 : u < a ^ 2 := by
    have hle : u ≤ u * m := Nat.le_mul_of_pos_right u hm_pos
    have hpos : 0 < v * B := Nat.mul_pos hv_pos hB_pos
    omega
  have hv_lt_b2 : v < b ^ 2 := by
    have hle : v ≤ v * n := Nat.le_mul_of_pos_right v hn_pos
    have hpos : 0 < u * A := Nat.mul_pos hu_pos hA_pos
    omega
  have hw2 : 2 * a < 3 * (u * b) := by
    have hmul : b * (2 * a) < b * (3 * (u * b)) := by
      have h1 : 3 * u * v < 3 * u * b ^ 2 := Nat.mul_lt_mul_of_pos_left hv_lt_b2 (by positivity)
      linarith only [h2ab, h1,
        show b * (2 * a) = 2 * (a * b) by ring,
        show 3 * u * b ^ 2 = b * (3 * (u * b)) by ring,
        show 3 * (u * v) = 3 * u * v by ring]
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hw4 : 2 * b < 3 * (v * a) := by
    have hmul : a * (2 * b) < a * (3 * (v * a)) := by
      have h1 : u * (3 * v) < a ^ 2 * (3 * v) := Nat.mul_lt_mul_of_pos_right hu_lt_a2 (by positivity)
      linarith only [h2ab, h1,
        show a * (2 * b) = 2 * (a * b) by ring,
        show a ^ 2 * (3 * v) = a * (3 * (v * a)) by ring,
        show u * (3 * v) = 3 * (u * v) by ring]
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hnorm2 : v ^ 2 * (n * B) = u ^ 2 * (m * A) + 1 := by
    have hdiff : b ^ 2 * (v * B) = a ^ 2 * (u * A) + 1 := by
      linarith only [hd1, hd2,
        show 2 * b ^ 2 * (v * B) = 2 * (b ^ 2 * (v * B)) by ring,
        show 2 * a ^ 2 * (u * A) = 2 * (a ^ 2 * (u * A)) by ring]
    rw [hm_eq, hn_eq] at hdiff
    linarith only [hdiff,
      show (v * n + u * A) * (v * B) = v ^ 2 * (n * B) + u * v * (A * B) by ring,
      show (u * m + v * B) * (u * A) = u ^ 2 * (m * A) + u * v * (A * B) by ring]
  have hmn : m * n = u * v + 2 * d + A * B := by
    have hm_int : (u : ℤ) * m = (a : ℤ) ^ 2 - v * B := by
      have h' : ((u * m + v * B : ℕ) : ℤ) = ((a ^ 2 : ℕ) : ℤ) := by exact_mod_cast hm_eq.symm
      push_cast at h'
      linarith only [h']
    have hn_int : (v : ℤ) * n = (b : ℤ) ^ 2 - u * A := by
      have h' : ((v * n + u * A : ℕ) : ℤ) = ((b ^ 2 : ℕ) : ℤ) := by exact_mod_cast hn_eq.symm
      push_cast at h'
      linarith only [h']
    have hd1_int : 2 * ((a : ℤ) ^ 2 * (u * A)) = (d : ℤ) ^ 2 - 1 := by
      have h' : ((2 * a ^ 2 * (u * A) + 1 : ℕ) : ℤ) = ((d ^ 2 : ℕ) : ℤ) := by exact_mod_cast hd1.symm
      push_cast at h'
      linarith only [h']
    have hd2_int : 2 * ((b : ℤ) ^ 2 * (v * B)) = (d : ℤ) ^ 2 + 1 := by
      have h' : ((2 * b ^ 2 * (v * B) : ℕ) : ℤ) = ((d ^ 2 + 1 : ℕ) : ℤ) := by exact_mod_cast hd2.symm
      push_cast at h'
      linarith only [h']
    have hab_int : (a : ℤ) * b = u * v + d := by exact_mod_cast hab
    have hsum : (a : ℤ) ^ 2 * (u * A) + (b : ℤ) ^ 2 * (v * B) = (d : ℤ) ^ 2 := by
      linarith only [hd1_int, hd2_int]
    have hmul_int : (u : ℤ) * v * (m * n) = (u : ℤ) * v * (u * v + 2 * d + A * B) := by
      calc
        (u : ℤ) * v * (m * n)
            = ((u : ℤ) * m) * ((v : ℤ) * n) := by ring
        _ = ((a : ℤ) ^ 2 - v * B) * ((b : ℤ) ^ 2 - u * A) := by rw [hm_int, hn_int]
        _ = ((a : ℤ) * b) ^ 2 - ((a : ℤ) ^ 2 * (u * A) + (b : ℤ) ^ 2 * (v * B)) +
              (u : ℤ) * v * (A * B) := by ring
        _ = ((u : ℤ) * v + d) ^ 2 - (d : ℤ) ^ 2 + (u : ℤ) * v * (A * B) := by rw [hab_int, hsum]
        _ = (u : ℤ) * v * (u * v + 2 * d + A * B) := by ring
    have huv_ne : (u : ℤ) * v ≠ 0 := by positivity
    have heq_int : (m : ℤ) * n = u * v + 2 * d + A * B := mul_left_cancel₀ huv_ne hmul_int
    exact_mod_cast heq_int
  exact ⟨⟨hw1, hw2, hw3, hw4⟩, m, n, hm_eq, hn_eq, hnorm2, hmn⟩
