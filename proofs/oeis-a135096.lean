import OMAStatements.S_oeis_a135096
import Mathlib

namespace OMA.OEISA135096

theorem pw (m : ℕ) : ((m : ℝ) ^ ((21 : ℝ) / 16)) ^ 16 = (m : ℝ) ^ 21 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
  have h : ((21 : ℝ) / 16) * ((16 : ℕ) : ℝ) = ((21 : ℕ) : ℝ) := by norm_num
  rw [h, Real.rpow_natCast]

theorem lo (m k : ℕ) (h1 : k ^ 16 ≤ m ^ 21) : (k : ℝ) ≤ (m : ℝ) ^ ((21 : ℝ) / 16) := by
  have hx0 : (0 : ℝ) ≤ (m : ℝ) ^ ((21 : ℝ) / 16) := Real.rpow_nonneg (Nat.cast_nonneg m) _
  by_contra hlt
  push_neg at hlt
  have h3 : ((m : ℝ) ^ ((21 : ℝ) / 16)) ^ 16 < (k : ℝ) ^ 16 :=
    pow_lt_pow_left₀ hlt hx0 (by norm_num)
  rw [pw] at h3
  have h1' : ((k ^ 16 : ℕ) : ℝ) ≤ ((m ^ 21 : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h1'
  linarith

theorem hi (m k : ℕ) (h2 : m ^ 21 < (k + 1) ^ 16) :
    (m : ℝ) ^ ((21 : ℝ) / 16) < (k : ℝ) + 1 := by
  by_contra hge
  push_neg at hge
  have h3 : ((k : ℝ) + 1) ^ 16 ≤ ((m : ℝ) ^ ((21 : ℝ) / 16)) ^ 16 :=
    pow_le_pow_left₀ (by positivity) hge 16
  rw [pw] at h3
  have h2' : ((m ^ 21 : ℕ) : ℝ) < (((k + 1) ^ 16 : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at h2'
  linarith

theorem fl (m k : ℕ) (h1 : k ^ 16 ≤ m ^ 21) (h2 : m ^ 21 < (k + 1) ^ 16) :
    ⌊(m : ℝ) ^ ((21 : ℝ) / 16)⌋₊ = k :=
  (Nat.floor_eq_iff (Real.rpow_nonneg (Nat.cast_nonneg m) _)).mpr ⟨lo m k h1, hi m k h2⟩

theorem big (m : ℕ) (hm : 9 ≤ m) : 17 ≤ ⌊(m : ℝ) ^ ((21 : ℝ) / 16)⌋₊ := by
  apply Nat.le_floor
  have h1 : ((17 : ℕ) : ℝ) ≤ ((9 : ℕ) : ℝ) ^ ((21 : ℝ) / 16) := lo 9 17 (by norm_num)
  have h2 : ((9 : ℕ) : ℝ) ^ ((21 : ℝ) / 16) ≤ (m : ℝ) ^ ((21 : ℝ) / 16) :=
    Real.rpow_le_rpow (Nat.cast_nonneg 9) (by exact_mod_cast hm) (by norm_num)
  exact h1.trans h2

theorem key : ¬ ∃ m p : ℕ, p.Prime ∧ 16 = ⌊(m : ℝ) ^ ((21 : ℝ) / 16)⌋₊ + p := by
  rintro ⟨m, p, hp, h⟩
  by_cases hm : 9 ≤ m
  · have h17 := big m hm
    omega
  · have hcases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [fl 0 0 (by norm_num) (by norm_num)] at h
      have hp' : p = 16 := by omega
      rw [hp'] at hp
      exact absurd hp (by norm_num)
    · rw [fl 1 1 (by norm_num) (by norm_num)] at h
      have hp' : p = 15 := by omega
      rw [hp'] at hp
      exact absurd hp (by norm_num)
    · rw [fl 2 2 (by norm_num) (by norm_num)] at h
      have hp' : p = 14 := by omega
      rw [hp'] at hp
      exact absurd hp (by norm_num)
    · rw [fl 3 4 (by norm_num) (by norm_num)] at h
      have hp' : p = 12 := by omega
      rw [hp'] at hp
      exact absurd hp (by norm_num)
    · rw [fl 4 6 (by norm_num) (by norm_num)] at h
      have hp' : p = 10 := by omega
      rw [hp'] at hp
      exact absurd hp (by norm_num)
    · rw [fl 5 8 (by norm_num) (by norm_num)] at h
      have hp' : p = 8 := by omega
      rw [hp'] at hp
      exact absurd hp (by norm_num)
    · rw [fl 6 10 (by norm_num) (by norm_num)] at h
      have hp' : p = 6 := by omega
      rw [hp'] at hp
      exact absurd hp (by norm_num)
    · rw [fl 7 12 (by norm_num) (by norm_num)] at h
      have hp' : p = 4 := by omega
      rw [hp'] at hp
      exact absurd hp (by norm_num)
    · rw [fl 8 15 (by norm_num) (by norm_num)] at h
      have hp' : p = 1 := by omega
      rw [hp'] at hp
      exact absurd hp (by norm_num)

end OMA.OEISA135096

theorem OMA.solution : type_of% @OMA.S_oeis_a135096.main := by
  intro L U hL hU
  refine ⟨(21 : ℝ) / 16, ⟨by linarith, by linarith⟩, 16, by norm_num, OMA.OEISA135096.key⟩
