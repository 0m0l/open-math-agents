import OMAStatements.S_arxiv_2604_18074
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_18074.main := by
  intro K _ h2 l₁ l₃ h10 h11 h30 h31 h13 hsq hD hN s t hs ht
  have h1' : l₁ - 1 ≠ 0 := sub_ne_zero.mpr h11
  have h3' : l₃ - 1 ≠ 0 := sub_ne_zero.mpr h31
  have e1 : s - 1 = 2 * (l₁ - l₃) / (l₁ ^ 2 - 2 * l₁ + l₃) := by
    rw [hs, eq_div_iff hD]; simp only [sub_mul, add_mul, one_mul, div_mul_cancel₀ _ hD]; ring
  have e2 : s + 1 = 2 * l₁ * (l₁ - 1) / (l₁ ^ 2 - 2 * l₁ + l₃) := by
    rw [hs, eq_div_iff hD]; simp only [sub_mul, add_mul, one_mul, div_mul_cancel₀ _ hD]; ring
  have e3 : t - 1 = -(2 * (l₁ - 1) * (l₁ - l₃)) / (l₁ ^ 2 - 2 * l₁ + l₃) := by
    rw [ht, eq_div_iff hD]; simp only [sub_mul, add_mul, one_mul, div_mul_cancel₀ _ hD]; ring
  have e4 : t + 1 = 2 * l₁ * (l₃ - 1) / (l₁ ^ 2 - 2 * l₁ + l₃) := by
    rw [ht, eq_div_iff hD]; simp only [sub_mul, add_mul, one_mul, div_mul_cancel₀ _ hD]; ring
  have e5 : s - t = 2 * l₁ * (l₁ - l₃) / (l₁ ^ 2 - 2 * l₁ + l₃) := by
    rw [hs, ht, eq_div_iff hD]; simp only [sub_mul, add_mul, one_mul, div_mul_cancel₀ _ hD]; ring
  have e6 : s + t = 2 * l₃ * (l₁ - 1) / (l₁ ^ 2 - 2 * l₁ + l₃) := by
    rw [hs, ht, eq_div_iff hD]; simp only [sub_mul, add_mul, one_mul, div_mul_cancel₀ _ hD]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs]; exact div_ne_zero hsq hD
  · exact sub_ne_zero.mp (by rw [e1]; exact div_ne_zero (mul_ne_zero h2 h13) hD)
  · intro h
    have : s + 1 = 0 := by rw [h]; ring
    rw [e2] at this
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h2 h10) h1') hD this
  · rw [ht]; exact div_ne_zero hN hD
  · exact sub_ne_zero.mp (by
      rw [e3]; exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h2 h1') h13)) hD)
  · intro h
    have : t + 1 = 0 := by rw [h]; ring
    rw [e4] at this
    exact div_ne_zero (mul_ne_zero (mul_ne_zero h2 h10) h3') hD this
  · intro h
    have : (s - t) * (s + t) = 0 := by linear_combination h
    rw [e5, e6] at this
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero h2 h10) h13) hD)
      (div_ne_zero (mul_ne_zero (mul_ne_zero h2 h30) h1') hD) this
