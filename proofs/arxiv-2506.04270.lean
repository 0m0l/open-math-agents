import OMAStatements.S_arxiv_2506_04270
import Mathlib

open OMA.S_arxiv_2506_04270

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_04270.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro p hp
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have h0 : (p : ℝ) ≠ 0 := by positivity
    have h1 : (p : ℝ) + 1 ≠ 0 := by positivity
    unfold cVir
    rw [show (1 : ℝ) / p - 1 + 2 = (p + 1) / p by field_simp; ring,
      show (1 : ℝ) / p - 1 + 1 = 1 / p by ring]
    field_simp
  · norm_num [cVir]
  · intro k hk
    unfold cVir
    have hneg : k + 2 < 0 := by linarith
    have hsq : 0 < (k + 1) ^ 2 := by
      have : k + 1 ≠ 0 := by intro h; linarith
      positivity
    have : 6 * (k + 1) ^ 2 / (k + 2) < 0 := div_neg_of_pos_of_neg (by linarith) hneg
    linarith
  · intro p hp
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have h0 : (p : ℝ) ≠ 0 := by positivity
    have h1 : (p : ℝ) + 2 ≠ 0 := by positivity
    unfold cN1
    rw [show 2 * ((1 : ℝ) / p - 1) + 3 = (p + 2) / p by field_simp; ring,
      show (1 : ℝ) / p - 1 + 1 = 1 / p by ring]
    field_simp
    ring
  · norm_num [cN1]
  · intro k hk
    unfold cN1
    have hneg : 2 * k + 3 < 0 := by linarith
    have hsq : 0 < (k + 1) ^ 2 := by
      have : k + 1 ≠ 0 := by intro h; linarith
      positivity
    have : 12 * (k + 1) ^ 2 / (2 * k + 3) < 0 := div_neg_of_pos_of_neg (by linarith) hneg
    linarith
  · intro p hp
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have h0 : (p : ℝ) ≠ 0 := by positivity
    unfold cN2
    field_simp
    ring
  · norm_num [cN2]
  · intro k hk
    unfold cN2
    linarith
