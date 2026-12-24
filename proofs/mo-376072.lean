import OMAStatements.S_mo_376072
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open OMA.S_mo_376072

theorem OMA.solution : type_of% @OMA.S_mo_376072.main := by
  constructor
  · intro p q hg t u ht ht' hu hu' h
    obtain ⟨⟨m, hm⟩, n, hn⟩ := h
    change t * (p : ℝ) - u * p = (m : ℝ) at hm
    change t * (q : ℝ) - u * q = (n : ℝ) at hn
    have hb := Int.gcd_eq_gcd_ab p q
    rw [hg] at hb
    have hr : (1 : ℝ) = p * (Int.gcdA p q : ℝ) + q * (Int.gcdB p q : ℝ) := by
      exact_mod_cast hb
    let z := m * Int.gcdA p q + n * Int.gcdB p q
    have hz : t - u = (z : ℝ) := by
      unfold z
      push_cast
      linear_combination (t - u) * hr + (Int.gcdA p q : ℝ) * hm + (Int.gcdB p q : ℝ) * hn
    have hl : (-1 : ℤ) < z := by exact_mod_cast (show (-1 : ℝ) < z by linarith)
    have hh : z < 1 := by exact_mod_cast (show (z : ℝ) < 1 by linarith)
    rw [show z = 0 by omega, Int.cast_zero] at hz
    exact sub_eq_zero.mp hz
  · intro a b c ha hd
    have hc : 0 < c := pos_of_mul_pos_right (by nlinarith [sq_nonneg b] : 0 < a * c) ha.le
    obtain ⟨s, hs, hb⟩ : ∃ s : ℤ, (s : ℝ)^2 = 1 ∧ 0 ≤ b * (s : ℝ) := by
      rcases le_total 0 b with h | h
      · exact ⟨1, by simp, by simpa⟩
      · exact ⟨-1, by simp, by simpa⟩
    have he (k : ℕ) : geoLen a b c (s * k) 1 =
        Real.sqrt (a * (k : ℝ)^2 + 2 * (b * s) * k + c) := by
      unfold geoLen
      push_cast
      rw [mul_pow, hs]
      ring_nf
    refine ⟨fun k => (s * k, 1), fun k => by simp, ?_, ?_⟩
    · intro k
      dsimp only
      rw [he]
      positivity
    · intro k
      dsimp only
      rw [he, he, Nat.cast_add, Nat.cast_one]
      apply Real.sqrt_lt_sqrt (by positivity)
      nlinarith [mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) k)]
