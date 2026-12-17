import OMAReductions.R_mo_181683_R1_H2_R1

/-! Size window and second norm equation for MathOverflow 181683 in the cone 2 d ≤ u v.
From a b ≥ 3 d the two Pell-type equations give 18 u A < b^2 and 18 v B ≤ a^2. The cross
divisibilities are then between positive numbers, so a^2 - v B = u m and b^2 - u A = v n
with m, n ≥ 0, and u < a^2, v < b^2. Each of the four bounds follows from 2 a b ≤ 3 u v
and one of u < a^2, v < b^2, 18 u < b^2, 18 v ≤ a^2. The two identities for m, n are
linear combinations of the hypotheses. -/

lemma window (a b u v A B d : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hd : 2 ≤ d)
    (P1 : d ^ 2 = 2 * a ^ 2 * (u * A) + 1) (P2 : d ^ 2 + 1 = 2 * b ^ 2 * (v * B))
    (E : a * b = u * v + d) (C : 2 * d ≤ u * v)
    (D1 : u ∣ a ^ 2 - v * B) (D2 : v ∣ b ^ 2 - u * A) :
    (12 * b ≤ u * a ∧ 2 * a < 3 * (u * b) ∧ 12 * a < v * b ∧ 2 * b < 3 * (v * a)) ∧
    ∃ m n : ℤ, 0 ≤ m ∧ 0 ≤ n ∧ a ^ 2 = u * m + v * B ∧ b ^ 2 = v * n + u * A ∧
      v ^ 2 * (n * B) = u ^ 2 * (m * A) + 1 ∧ m * n = u * v + 2 * d + A * B := by
  have hd2 : 4 ≤ d ^ 2 := by nlinarith
  have huA : 1 ≤ u * A := by
    by_contra h
    have h0 : u * A ≤ 0 := by omega
    have t := mul_nonneg (sq_nonneg a) (neg_nonneg.mpr h0)
    linarith
  have hvB : 1 ≤ v * B := by
    by_contra h
    have h0 : v * B ≤ 0 := by omega
    have t := mul_nonneg (sq_nonneg b) (neg_nonneg.mpr h0)
    linarith
  have hu1 : 1 ≤ u := by
    by_contra h
    have h0 : u ≤ 0 := by omega
    linarith [mul_nonneg (neg_nonneg.mpr h0) hA]
  have hA1 : 1 ≤ A := by
    by_contra h
    have h0 : A ≤ 0 := by omega
    linarith [mul_nonneg hu (neg_nonneg.mpr h0)]
  have hv1 : 1 ≤ v := by
    by_contra h
    have h0 : v ≤ 0 := by omega
    linarith [mul_nonneg (neg_nonneg.mpr h0) hB]
  have hB1 : 1 ≤ B := by
    by_contra h
    have h0 : B ≤ 0 := by omega
    linarith [mul_nonneg hv (neg_nonneg.mpr h0)]
  have ha1 : 1 ≤ a := by
    by_contra h
    have h0 : a = 0 := by omega
    rw [h0] at P1
    linarith
  have f1 : 3 * d ≤ a * b := by linarith
  have f1sq : 9 * d ^ 2 ≤ a ^ 2 * b ^ 2 := by
    linarith [mul_le_mul f1 f1 (by linarith) (mul_nonneg ha hb)]
  have W1 : 18 * (u * A) + 1 ≤ b ^ 2 := by
    by_contra h
    have h0 : b ^ 2 ≤ 18 * (u * A) := by omega
    have t := mul_le_mul_of_nonneg_left h0 (sq_nonneg a)
    linarith
  have W2 : 18 * (v * B) ≤ a ^ 2 := by
    by_contra h
    have h0 : a ^ 2 + 1 ≤ 18 * (v * B) := by omega
    have t := mul_le_mul_of_nonneg_left h0 (sq_nonneg b)
    linarith
  have hu_le : u ≤ a ^ 2 - v * B := Int.le_of_dvd (by linarith) D1
  have hv_le : v ≤ b ^ 2 - u * A := Int.le_of_dvd (by linarith) D2
  have g : 2 * (a * b) ≤ 3 * (u * v) := by linarith
  have hu18 : 18 * u + 1 ≤ b ^ 2 := by linarith [mul_le_mul_of_nonneg_left hA1 hu]
  have hv18 : 18 * v ≤ a ^ 2 := by linarith [mul_le_mul_of_nonneg_left hB1 hv]
  have hu_lt : u + 1 ≤ a ^ 2 := by linarith
  have hv_lt : v + 1 ≤ b ^ 2 := by linarith
  have Q : b ^ 2 * (v * B) = a ^ 2 * (u * A) + 1 := by linarith
  have E2 : d ^ 2 = a ^ 2 * (u * A) + b ^ 2 * (v * B) := by linarith
  obtain ⟨m, hm⟩ := D1
  obtain ⟨n, hn⟩ := D2
  have hm0 : 0 ≤ m := by
    by_contra h
    have h0 : m ≤ -1 := by omega
    linarith [mul_le_mul_of_nonneg_left h0 hu]
  have hn0 : 0 ≤ n := by
    by_contra h
    have h0 : n ≤ -1 := by omega
    linarith [mul_le_mul_of_nonneg_left h0 hv]
  have huv : 0 < u * v := mul_pos (by linarith) (by linarith)
  have G : (u * v) * (m * n) = (u * v) * (u * v + 2 * d + A * B) := by
    linear_combination (-(v * n)) * hm - (a ^ 2 - v * B) * hn + (a * b + u * v + d) * E + E2
  have hmn : m * n = u * v + 2 * d + A * B := mul_left_cancel₀ (ne_of_gt huv) G
  have hdual : v ^ 2 * (n * B) = u ^ 2 * (m * A) + 1 := by
    linear_combination (-(v * B)) * hn + (u * A) * hm + Q
  refine ⟨⟨?_, ?_, ?_, ?_⟩, m, n, hm0, hn0, by linarith, by linarith, hdual, hmn⟩
  · by_contra h
    have h0 : u * a + 1 ≤ 12 * b := by omega
    have t1 := mul_le_mul_of_nonneg_left h0 ha
    have t2 := mul_le_mul_of_nonneg_left hv18 hu
    linarith
  · by_contra h
    have h0 : 3 * (u * b) ≤ 2 * a := by omega
    have t1 := mul_le_mul_of_nonneg_left h0 hb
    have t2 := mul_le_mul_of_nonneg_left hv_lt hu
    linarith
  · by_contra h
    have h0 : v * b ≤ 12 * a := by omega
    have t1 := mul_le_mul_of_nonneg_left h0 hb
    have t2 := mul_le_mul_of_nonneg_left hu18 hv
    linarith
  · by_contra h
    have h0 : 3 * (v * a) ≤ 2 * b := by omega
    have t1 := mul_le_mul_of_nonneg_left h0 ha
    have t2 := mul_le_mul_of_nonneg_left hu_lt hv
    linarith

theorem OMA.solution : OMA.R_mo_181683_R1_H2_R1.H2 := by
  intro a b u v A B d hd P1 P2 E C D1 D2
  obtain ⟨⟨k1, k2, k3, k4⟩, m, n, hm0, hn0, q1, q2, q3, q4⟩ :=
    window (a : ℤ) b u v A B d (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by exact_mod_cast hd) (by exact_mod_cast P1) (by exact_mod_cast P2)
      (by exact_mod_cast E) (by exact_mod_cast C) D1 D2
  lift m to ℕ using hm0
  lift n to ℕ using hn0
  exact ⟨⟨by exact_mod_cast k1, by exact_mod_cast k2, by exact_mod_cast k3, by exact_mod_cast k4⟩,
    m, n, by exact_mod_cast q1, by exact_mod_cast q2, by exact_mod_cast q3, by exact_mod_cast q4⟩
