import OMAStatements.S_oeis_a124161

namespace OMA.S_oeis_a124161

open PowerSeries

lemma dvd120 (n : ℤ) : (120 : ℤ) ∣ n * (n - 1) * (n ^ 3 + 21 * n ^ 2 - 4 * n + 96) := by
  have h8 : (8 : ℤ) ∣ n * (n - 1) * (n ^ 3 + 21 * n ^ 2 - 4 * n + 96) := by
    have h : ∀ x : ZMod 8, x * (x - 1) * (x ^ 3 + 21 * x ^ 2 - 4 * x + 96) = 0 := by decide
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).1 (by push_cast; exact h _)
  have h3 : (3 : ℤ) ∣ n * (n - 1) * (n ^ 3 + 21 * n ^ 2 - 4 * n + 96) := by
    have h : ∀ x : ZMod 3, x * (x - 1) * (x ^ 3 + 21 * x ^ 2 - 4 * x + 96) = 0 := by decide
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 (by push_cast; exact h _)
  have h5 : (5 : ℤ) ∣ n * (n - 1) * (n ^ 3 + 21 * n ^ 2 - 4 * n + 96) := by
    have h : ∀ x : ZMod 5, x * (x - 1) * (x ^ 3 + 21 * x ^ 2 - 4 * x + 96) = 0 := by decide
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1 (by push_cast; exact h _)
  generalize n * (n - 1) * (n ^ 3 + 21 * n ^ 2 - 4 * n + 96) = t at *
  omega

lemma a_q (k : ℕ) : (a k : ℚ) = (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) ^ 3 + 21 * k ^ 2 - 4 * k + 96) / 120 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [a]
  have h4 : 4 * k ≤ k ^ 3 + 21 * k ^ 2 := by nlinarith
  have hz : ((k * (k - 1) * (k ^ 3 + 21 * k ^ 2 - 4 * k + 96) : ℕ) : ℤ)
      = (k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) ^ 3 + 21 * k ^ 2 - 4 * k + 96) := by
    push_cast [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub h4]; ring
  have hd : 120 ∣ k * (k - 1) * (k ^ 3 + 21 * k ^ 2 - 4 * k + 96) := by
    have := dvd120 (k : ℤ); rw [← hz] at this; exact_mod_cast this
  have hq : ((k * (k - 1) * (k ^ 3 + 21 * k ^ 2 - 4 * k + 96) : ℕ) : ℚ)
      = (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) ^ 3 + 21 * k ^ 2 - 4 * k + 96) := by
    have := congrArg (fun z : ℤ => (z : ℚ)) hz; push_cast at this ⊢; linarith
  unfold a
  rw [Nat.cast_div hd (by norm_num), hq]; norm_num

lemma rec6 (n : ℕ) (hn : 5 < n) :
    (a n : ℚ) = 6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) - 15 * a (n - 4) + 6 * a (n - 5) - a (n - 6) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  simp only [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega,
    show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega, a_q]
  push_cast; ring

theorem main_proof :
    (PowerSeries.mk fun n => (a n : ℚ)) * (1 - X) ^ 6 =
        X ^ 2 * (3 - 3 * X + 3 * X ^ 2 - 2 * X ^ 3) ∧
      ∀ n : ℕ, 5 < n →
        (a n : ℤ) = 6 * a (n - 1) - 15 * a (n - 2) + 20 * a (n - 3) - 15 * a (n - 4) +
          6 * a (n - 5) - a (n - 6) := by
  refine ⟨?_, fun n hn => by have := rec6 n hn; exact_mod_cast this⟩
  have lit : ∀ (c : ℕ) [c.AtLeastTwo], (OfNat.ofNat c : PowerSeries ℚ) = C (OfNat.ofNat c) :=
    fun c _ => (map_ofNat C c).symm
  have e : ((1 - X) ^ 6 : PowerSeries ℚ) = C 1 * X ^ 0 - C 6 * X ^ 1 + C 15 * X ^ 2 - C 20 * X ^ 3 + C 15 * X ^ 4
      - C 6 * X ^ 5 + C 1 * X ^ 6 := by simp only [map_one, one_mul, pow_zero, pow_one, ← lit]; ring
  have e2 : (X ^ 2 * (3 - 3 * X + 3 * X ^ 2 - 2 * X ^ 3) : PowerSeries ℚ)
      = C 3 * X ^ 2 - C 3 * X ^ 3 + C 3 * X ^ 4 - C 2 * X ^ 5 := by simp only [← lit]; ring
  have hk : ∀ (c : ℚ) (k n : ℕ), coeff n ((PowerSeries.mk fun n => (a n : ℚ)) * (C c * X ^ k))
      = c * if k ≤ n then (a (n - k) : ℚ) else 0 := by
    intro c k n
    rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow']; simp [coeff_mk]
  rw [e, e2]
  ext n
  simp only [mul_sub, mul_add, map_sub, map_add, hk, coeff_C_mul_X_pow]
  by_cases hn : 5 < n
  · simp only [if_pos (show (0:ℕ) ≤ n by omega), if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
      if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega), if_pos (show 5 ≤ n by omega),
      if_pos (show 6 ≤ n by omega), if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega),
      if_neg (show n ≠ 4 by omega), if_neg (show n ≠ 5 by omega), Nat.sub_zero, rec6 n hn]
    ring
  · interval_cases n <;> simp [a] <;> norm_num

end OMA.S_oeis_a124161

theorem OMA.solution : type_of% @OMA.S_oeis_a124161.main := OMA.S_oeis_a124161.main_proof
