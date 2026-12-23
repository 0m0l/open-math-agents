import OMAStatements.S_mo_304151
import Mathlib

namespace OMA.P_mo_304151

open OMA.S_mo_304151

lemma choose_two (r : ℝ) : Ring.choose r 2 = r * (r - 1) / 2 := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose r 2
  have h2 : (descPochhammer ℤ 2).smeval r = r * (r - 1) := by
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, descPochhammer_one]
    simp [Polynomial.smeval_sub, Polynomial.smeval_X]
  rw [h2] at h
  simp at h
  linarith

lemma first_one (n : ℕ) : firstSum n 1 = 4 * (n:ℝ) - 1 / 2 := by
  unfold firstSum
  simp [Finset.sum_range_succ]
  ring

lemma first_two (n : ℕ) : firstSum n 2 = 8 * (n:ℝ)^2 - 8 * (n:ℝ) + 7 / 4 := by
  unfold firstSum
  simp [Finset.sum_range_succ, choose_two]
  ring

theorem disproof_aux : ¬ (hasUniformShift firstSum ∧ hasUniformShift secondSum) := by
  rintro ⟨⟨a, ha⟩, -⟩
  obtain ⟨N, hN⟩ := ha (1/20) (by norm_num)
  obtain ⟨m, hn, h2⟩ : ∃ m : ℕ, m ≥ N ∧ 2 ≤ m := ⟨max N 2, le_max_left _ _, le_max_right _ _⟩
  have b1 := hN m hn 1 (by omega)
  have b2 := hN m hn 2 h2
  have hx : (2:ℝ) ≤ (m : ℝ) := by exact_mod_cast h2
  unfold bounds at b1 b2
  rw [first_one] at b1
  rw [first_two] at b2
  simp only [Ring.choose_one_right, choose_two] at b1 b2
  obtain ⟨b1l, b1u⟩ := b1
  obtain ⟨b2l, -⟩ := b2
  push_cast at b1l b1u b2l
  have ha1 : a ≤ 11/20 := by linarith
  have ha2 : 9/20 ≤ a := by linarith
  nlinarith [mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hx), mul_nonneg (sub_nonneg.2 ha2) (sub_nonneg.2 ha1), sq_nonneg (a + 1/20)]

end OMA.P_mo_304151

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304151.main) :=
  OMA.P_mo_304151.disproof_aux
