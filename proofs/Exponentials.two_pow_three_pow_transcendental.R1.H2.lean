import OMAReductions.R_Exponentials_two_pow_three_pow_transcendental_R1
import Mathlib

namespace OMAFaddatExpR1H2

theorem key (m n : ℕ) (h : (m : ℝ) * Real.log 2 = (n : ℝ) * Real.log 3) : m = 0 ∧ n = 0 := by
  rw [← Real.log_pow, ← Real.log_pow] at h
  have h' : (2 : ℝ) ^ m = 3 ^ n :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) h
  have h'' : (2 : ℕ) ^ m = 3 ^ n := by exact_mod_cast h'
  cases m with
  | zero =>
    refine ⟨rfl, ?_⟩
    rw [pow_zero] at h''
    exact (Nat.pow_eq_one.mp h''.symm).resolve_left (by norm_num)
  | succ m =>
    exfalso
    have hd : 2 ∣ 3 ^ n := by rw [← h'']; exact dvd_pow_self 2 (Nat.succ_ne_zero m)
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hd
    omega

theorem int_key (A B : ℤ) (h : (A : ℝ) * Real.log 2 + (B : ℝ) * Real.log 3 = 0) : A = 0 ∧ B = 0 := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, A = m ∨ A = -m := ⟨A.natAbs, Int.natAbs_eq A⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, B = n ∨ B = -n := ⟨B.natAbs, Int.natAbs_eq B⟩
  rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;> push_cast at h
  · have a0 : (0 : ℝ) ≤ (m : ℝ) * Real.log 2 := by positivity
    have b0 : (0 : ℝ) ≤ (n : ℝ) * Real.log 3 := by positivity
    have e1 : (m : ℝ) * Real.log 2 = 0 := by linarith
    have e2 : (n : ℝ) * Real.log 3 = 0 := by linarith
    have := key m n (by rw [e1, e2])
    omega
  · have := key m n (by linarith)
    omega
  · have := key m n (by linarith)
    omega
  · have a0 : (0 : ℝ) ≤ (m : ℝ) * Real.log 2 := by positivity
    have b0 : (0 : ℝ) ≤ (n : ℝ) * Real.log 3 := by positivity
    have e1 : (m : ℝ) * Real.log 2 = 0 := by linarith
    have e2 : (n : ℝ) * Real.log 3 = 0 := by linarith
    have := key m n (by rw [e1, e2])
    omega

theorem rat_key (s u : ℚ) (h : (s : ℝ) * Real.log 2 + (u : ℝ) * Real.log 3 = 0) : s = 0 ∧ u = 0 := by
  have hs : (s : ℝ) * s.den = s.num := by exact_mod_cast Rat.mul_den_eq_num s
  have hu : (u : ℝ) * u.den = u.num := by exact_mod_cast Rat.mul_den_eq_num u
  have hAB : ((s.num * u.den : ℤ) : ℝ) * Real.log 2 + ((u.num * s.den : ℤ) : ℝ) * Real.log 3 = 0 := by
    push_cast
    linear_combination ((s.den : ℝ) * u.den) * h - ((u.den : ℝ) * Real.log 2) * hs - ((s.den : ℝ) * Real.log 3) * hu
  obtain ⟨h1, h2⟩ := int_key _ _ hAB
  have d1 : (u.den : ℤ) ≠ 0 := by exact_mod_cast u.den_nz
  have d2 : (s.den : ℤ) ≠ 0 := by exact_mod_cast s.den_nz
  have n1 : s.num = 0 := (mul_eq_zero.mp h1).resolve_right d1
  have n2 : u.num = 0 := (mul_eq_zero.mp h2).resolve_right d2
  exact ⟨Rat.num_eq_zero.mp n1, Rat.num_eq_zero.mp n2⟩

end OMAFaddatExpR1H2

open OMAFaddatExpR1H2 in
theorem OMA.solution : OMA.R_Exponentials_two_pow_three_pow_transcendental_R1.H2 := by
  intro t ht
  constructor
  · rw [LinearIndependent.pair_iff]
    intro s u h
    have h' : (s : ℝ) + (u : ℝ) * t = 0 := by
      have := congrArg Complex.re h
      simp only [Rat.smul_def, Complex.add_re, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, mul_zero, sub_zero, mul_one, Complex.zero_re] at this
      exact this
    by_cases hu : u = 0
    · subst hu
      simp only [Rat.cast_zero, zero_mul, add_zero] at h'
      exact ⟨by exact_mod_cast h', rfl⟩
    · exfalso
      have hu' : (u : ℝ) ≠ 0 := by exact_mod_cast hu
      have ht' : t = ((-s / u : ℚ) : ℝ) := by
        push_cast
        field_simp
        linarith
      exact ht ⟨-s / u, ht'.symm⟩
  · rw [LinearIndependent.pair_iff]
    intro s u h
    have h' : (s : ℝ) * Real.log 2 + (u : ℝ) * Real.log 3 = 0 := by
      have := congrArg Complex.re h
      simp only [Rat.smul_def, Complex.add_re, Complex.mul_re, Complex.ratCast_re, Complex.ratCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, mul_zero, sub_zero, mul_one, Complex.zero_re] at this
      exact this
    exact rat_key s u h'
