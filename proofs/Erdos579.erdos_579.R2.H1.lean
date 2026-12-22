import OMAReductions.R_Erdos579_erdos_579_R2
import Mathlib

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos579_erdos_579_R2.H1 := by
  intro h δ hδ
  have hm : 0 < ⌈1 / δ⌉₊ := Nat.ceil_pos.2 (by positivity)
  obtain ⟨k, hk, hev⟩ := h _ hm
  refine ⟨1 / (k : ℝ), by positivity, ?_⟩
  filter_upwards [hev] with n hn G hG hE
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : 1 / δ ≤ (⌈1 / δ⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (n : ℝ) ^ 2 ≤ (⌈1 / δ⌉₊ : ℝ) * G.edgeFinset.card := by
    have : (1:ℝ) ≤ (⌈1 / δ⌉₊ : ℝ) * δ := by
      calc (1:ℝ) = (1 / δ) * δ := by field_simp
        _ ≤ _ := by gcongr
    calc (n : ℝ) ^ 2 = 1 * (n:ℝ)^2 := by ring
      _ ≤ ((⌈1 / δ⌉₊ : ℝ) * δ) * (n:ℝ)^2 := by gcongr
      _ = (⌈1 / δ⌉₊ : ℝ) * (δ * (n:ℝ)^2) := by ring
      _ ≤ _ := by gcongr
  have h3 : n ^ 2 ≤ ⌈1 / δ⌉₊ * G.edgeFinset.card := by exact_mod_cast h2
  have h4 := hn G hG h3
  have h5 : (n : ℝ) ≤ k * G.indepNum := by exact_mod_cast h4
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hkR]
  linarith
