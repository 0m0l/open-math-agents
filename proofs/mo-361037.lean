import OMAStatements.S_mo_361037
import Mathlib

open MeasureTheory Set

private lemma norm_eq (u v : ℝ → ℝ) (c : ℝ) (hc : c ≠ 0)
    (h : ∀ x ∈ Ioo (0 : ℝ) 1, v x = u x / c) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    u s / (∫ x in Ioo (0 : ℝ) 1, u x) = v s / (∫ x in Ioo (0 : ℝ) 1, v x) := by
  have he : (∫ x in Ioo (0 : ℝ) 1, v x) = ∫ x in Ioo (0 : ℝ) 1, u x / c := by
    apply integral_congr_ae
    exact (ae_restrict_mem measurableSet_Ioo).mono h
  rw [he, integral_div, h s hs]
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_361037.main := by
  intro f
  constructor
  · intro l k hl hc s hs
    apply norm_eq _ _ _ hc _ s hs
    intro x hx
    grind
  · intro n k hn hk hc s hs
    apply norm_eq _ _ _ hc _ s hs
    intro x hx
    simp only [pow_one] at hc ⊢
    have hy : 1 - x ≠ 0 := ne_of_gt (sub_pos.mpr hx.2)
    have hp : (1 - x) ^ (n - 1) ≠ 0 := pow_ne_zero _ hy
    field_simp [ne_of_gt hx.1, hy, hp]
    <;> ring
