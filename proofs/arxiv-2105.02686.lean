import OMAStatements.S_arxiv_2105_02686
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_02686.main := by
  intro f x₀ ν hx h n hn hfn hfn1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  have e1 := h (m + 1)
  have e2 := h m
  push_cast at e1 e2 ⊢
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = (((m : ℝ) + 1 + 1) * f (m + 1 + 1) * f m
      - ((m : ℝ) + 1) * f (m + 1) ^ 2) := ⟨_, rfl⟩
  rw [← hDdef]
  have hD : x₀ * D = f (m + 1) * f m := by
    rw [hDdef]
    linear_combination f m * e1 - f (m + 1) * e2
  have hD0 : D ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hD
    exact mul_ne_zero hfn hfn1 hD.symm
  constructor
  · rw [eq_div_iff hD0]
    exact hD
  · rw [eq_div_iff hD0]
    rw [hDdef]
    linear_combination ((m : ℝ) + 1 + 1) * f (m + 1 + 1) * e2 - ((m : ℝ) + 1) * f (m + 1) * e1
