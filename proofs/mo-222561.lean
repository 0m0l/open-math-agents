import OMAStatements.S_mo_222561
import Mathlib
namespace OMA.P_mo_222561
open OMA.S_mo_222561

lemma exact_of (p : ℕ) (hP : Prime (p : ℤ)) (k : ℕ) (u m : ℤ) (hu : ¬ (p : ℤ) ∣ u)
    (hm : m = (p : ℤ) ^ k * u) : HasExactVal p k m := by
  unfold HasExactVal
  simp only [Int.ofNat_eq_natCast, Nat.cast_pow]
  subst hm
  refine ⟨dvd_mul_right _ _, fun h => hu ?_⟩
  rw [pow_succ] at h
  exact (mul_dvd_mul_iff_left (pow_ne_zero k hP.ne_zero)).mp h

lemma nd23 (p : ℕ) (hP : Prime (p : ℤ)) (h5 : 5 ≤ p) (a b : ℕ) (c : ℤ)
    (hc : c = 2 ^ a * 3 ^ b ∨ c = -(2 ^ a * 3 ^ b)) : ¬ (p : ℤ) ∣ c := by
  intro h
  have h' : (p : ℤ) ∣ 2 ^ a * 3 ^ b := by
    rcases hc with rfl | rfl
    · exact h
    · exact dvd_neg.mp h
  rcases hP.dvd_or_dvd h' with h | h
  · have := Int.le_of_dvd (by norm_num) (hP.dvd_of_dvd_pow h); omega
  · have := Int.le_of_dvd (by norm_num) (hP.dvd_of_dvd_pow h); omega

lemma nd_add (p : ℕ) (c w : ℤ) (hc : ¬ (p : ℤ) ∣ c) : ¬ (p : ℤ) ∣ c + p * w := by
  intro h
  exact hc ((dvd_add_left (dvd_mul_right _ _)).mp h)

end OMA.P_mo_222561

open OMA.S_mo_222561 OMA.P_mo_222561 in
/-- Part 2 is polynomial identities (ring after substituting y² = x³ + ax² + bx); Part 3 factors each
invariant as p^k times an integer ≡ ±2^a3^b mod p, which p ≥ 5 does not divide. -/
theorem OMA.solution : type_of% @OMA.S_mo_222561.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a b x y h
    have hy : y * y = x * x * x + a * x * x + b * x := h
    rw [show (y * (x * x - b)) * (y * (x * x - b)) * (x * x) = (y * y) * (x * x - b) ^ 2 * (x * x) by ring]
    rw [hy]; ring
  · intro a b; simp only [c4E2, c4E1]; ring
  · intro a b; simp only [discE2, discE1]; ring
  · intro a b; simp only [discE2, discE1]; ring
  · intro p hp h5
    have hP : Prime (p : ℤ) := by
      refine ⟨by exact_mod_cast (show p ≠ 0 by omega), ?_, ?_⟩
      · rw [Int.isUnit_iff]; omega
      · intro a b h
        simpa [Int.ofNat_eq_natCast] using hp.2 a b (by simpa [Int.ofNat_eq_natCast] using h)
    have K := fun c a b hc => nd23 p hP h5 a b c hc
    set P : ℤ := (p : ℤ) with hPdef
    refine ⟨fun n hn => ?_, fun n hn => ?_, ?_⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      dsimp only
      simp only [Int.ofNat_eq_natCast, Nat.cast_pow]
      refine ⟨exact_of p hP 0 (16 + P * (-48 * P ^ m)) _
          (nd_add p _ _ (K 16 4 0 (by norm_num))) (by simp only [c4E1]; ring),
        exact_of p hP 0 (16 + P * (192 * P ^ m)) _
          (nd_add p _ _ (K 16 4 0 (by norm_num))) (by simp only [c4E2, c4E1]; ring),
        exact_of p hP (2 * (m + 1)) (16 + P * (-64 * P ^ m)) _
          (nd_add p _ _ (K 16 4 0 (by norm_num))) (by simp only [discE1]; ring),
        exact_of p hP (m + 1) (256 + P * (256 * (-8 * P ^ m + 16 * P ^ (2 * m + 1)))) _
          (nd_add p _ _ (K 256 8 0 (by norm_num))) (by simp only [discE2, discE1]; ring)⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      dsimp only
      simp only [Int.ofNat_eq_natCast, Nat.cast_pow]
      refine ⟨exact_of p hP 2 (16 + P * (-48 * P ^ m)) _
          (nd_add p _ _ (K 16 4 0 (by norm_num))) (by simp only [c4E1]; ring),
        exact_of p hP 2 (16 + P * (192 * P ^ m)) _
          (nd_add p _ _ (K 16 4 0 (by norm_num))) (by simp only [c4E2, c4E1]; ring),
        exact_of p hP (6 + 2 * (m + 1)) (16 + P * (-64 * P ^ m)) _
          (nd_add p _ _ (K 16 4 0 (by norm_num))) (by simp only [discE1]; ring),
        exact_of p hP (6 + (m + 1)) (256 + P * (256 * (-8 * P ^ m + 16 * P ^ (2 * m + 1)))) _
          (nd_add p _ _ (K 256 8 0 (by norm_num))) (by simp only [discE2, discE1]; ring)⟩
    · dsimp only
      simp only [Int.ofNat_eq_natCast, Nat.cast_pow]
      refine ⟨exact_of p hP 2 (-48) _ (K _ 4 1 (by norm_num)) (by simp only [c4E1]; ring),
        exact_of p hP 2 192 _ (K _ 6 1 (by norm_num)) (by simp only [c4E2, c4E1]; ring),
        exact_of p hP 6 (-64) _ (K _ 6 0 (by norm_num)) (by simp only [discE1]; ring),
        exact_of p hP 6 4096 _ (K _ 12 0 (by norm_num)) (by simp only [discE2, discE1]; ring)⟩
