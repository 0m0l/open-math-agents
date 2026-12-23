import OMAReductions.R_wp_zauner_s_conjecture_R1_H2_R1
import Mathlib

open Complex OMA.S_wp_zauner_s_conjecture

private lemma norm_sq_half_exp (m : ℕ) :
    ‖exp (2 * Real.pi * I * (m : ℂ) / 3) * (1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by
  have h1 : (2 * Real.pi * I * (m : ℂ) / 3 : ℂ) = (((2 * Real.pi * (m : ℝ) / 3 : ℝ) : ℂ) * I) := by
    push_cast; ring
  rw [norm_mul, h1, Complex.norm_exp_ofReal_mul_I, one_mul]
  norm_num

private lemma exp_two_pi_div_three_add :
    exp (2 * Real.pi * I / 3) + exp (2 * Real.pi * I * 2 / 3) = -1 := by
  have h1 : (2 * Real.pi * I / 3 : ℂ) = (((2 * Real.pi / 3 : ℝ) : ℂ) * I) := by
    push_cast; ring
  have h2 : (2 * Real.pi * I * 2 / 3 : ℂ) = (((4 * Real.pi / 3 : ℝ) : ℂ) * I) := by
    push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_sin]
  have hcos1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hcos2 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    have : 4 * Real.pi / 3 = 2 * Real.pi - 2 * Real.pi / 3 := by ring
    rw [this, Real.cos_two_pi_sub, hcos1]
  have hsin : Real.sin (4 * Real.pi / 3) = -Real.sin (2 * Real.pi / 3) := by
    have : 4 * Real.pi / 3 = 2 * Real.pi - 2 * Real.pi / 3 := by ring
    rw [this, Real.sin_two_pi_sub]
  rw [hcos1, hcos2, hsin]
  push_cast
  ring

private lemma zmod3_sum (f : ZMod 3 → ℂ) : (∑ n : ZMod 3, f n) = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

private lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem OMA.solution : OMA.R_wp_zauner_s_conjecture_R1_H2_R1.H1 := by
  let s : ℝ := 1 / Real.sqrt 2
  let φ : ZMod 3 → ℂ := fun n =>
    if n = 0 then 0 else if n = 1 then (s : ℂ) else -(s : ℂ)
  have hs2 : (s : ℂ) * (s : ℂ) = 1 / 2 := by
    have hsr : s * s = 1 / 2 := by
      simp only [s, one_div]
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    have h := congrArg (fun x : ℝ => (x : ℂ)) hsr
    push_cast at h
    exact h
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  have hsub11 : (1 : ZMod 3) - 1 = 0 := by decide
  have hsub21 : (2 : ZMod 3) - 1 = 1 := by decide
  have hsub12 : (1 : ZMod 3) - 2 = 2 := by decide
  have hsub22 : (2 : ZMod 3) - 2 = 0 := by decide
  have hsub10 : (1 : ZMod 3) - 0 = 1 := by decide
  have hsub20 : (2 : ZMod 3) - 0 = 2 := by decide
  have hmul22 : (2 : ZMod 3) * 2 = 1 := by decide
  have hcast0 : ((0 : ZMod 3).val : ℂ) = 0 := by norm_num
  have hcast1 : ((1 : ZMod 3).val : ℂ) = 1 := by
    have : (1 : ZMod 3).val = 1 := by decide
    simp [this]
  have hcast2 : ((2 : ZMod 3).val : ℂ) = 2 := by
    have : (2 : ZMod 3).val = 2 := by decide
    simp [this]
  refine ⟨φ, ?_, ?_⟩
  · rw [herm, zmod3_sum]
    simp only [φ, ↓reduceIte, h10, h20, h21, map_zero, zero_mul, zero_add, map_neg,
      Complex.conj_ofReal, neg_mul, mul_neg, neg_neg, hs2]
    norm_num
  · rintro ⟨j, k⟩ hc
    have h4 : (1 : ℝ) / ((3 : ℝ) + 1) = 1 / 4 := by norm_num
    rw [h4, herm, zmod3_sum]
    simp only [displace]
    rcases zmod3_cases j with rfl | rfl | rfl <;> rcases zmod3_cases k with rfl | rfl | rfl
    · exact absurd rfl hc
    all_goals
      simp only [φ, hsub11, hsub21, hsub12, hsub22, hsub10, hsub20,
        mul_zero, zero_mul, mul_one, one_mul, hmul22, hcast0, hcast1, hcast2,
        ↓reduceIte, h10, h20, h21, map_zero, zero_add, add_zero,
        map_neg, Complex.conj_ofReal, neg_mul, mul_neg, neg_neg]
    · -- (0, 1)
      rw [norm_neg, mul_left_comm, hs2]; simpa using norm_sq_half_exp 0
    · -- (0, 2)
      rw [norm_neg, mul_left_comm, hs2]; simpa using norm_sq_half_exp 0
    · -- (1, 0)
      rw [mul_left_comm (s : ℂ), hs2, mul_left_comm (s : ℂ), hs2, ← add_mul]
      norm_num [exp_two_pi_div_three_add]
    · -- (1, 1)
      rw [norm_neg, mul_left_comm, hs2]; simpa using norm_sq_half_exp 1
    · -- (1, 2)
      rw [norm_neg, mul_left_comm, hs2]; simpa using norm_sq_half_exp 2
    · -- (2, 0)
      rw [mul_left_comm (s : ℂ), hs2, mul_left_comm (s : ℂ), hs2, ← add_mul, add_comm]
      norm_num [exp_two_pi_div_three_add]
    · -- (2, 1)
      rw [norm_neg, mul_left_comm, hs2]; simpa using norm_sq_half_exp 2
    · -- (2, 2)
      rw [norm_neg, mul_left_comm, hs2]; simpa using norm_sq_half_exp 1
