import OMAReductions.R_Erdos98_erdos_98_R1
import Mathlib

-- Step Erdos98.erdos_98.R1.H1: integer bounds K * n ≤ h(n) for every K give h(n) / n → ∞.

open Filter

theorem OMA.solution : OMA.R_Erdos98_erdos_98_R1.H1 := by
  intro hK
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨N, hN⟩ := hK ⌈b⌉₊
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have h1 : ⌈b⌉₊ * n ≤ Erdos98.h n := hN n (le_of_max_le_left hn)
  have hpos : (0 : ℝ) < n := by
    have : 1 ≤ n := le_of_max_le_right hn
    exact_mod_cast this
  have h2 : ((⌈b⌉₊ : ℕ) : ℝ) * n ≤ (Erdos98.h n : ℝ) := by exact_mod_cast h1
  rw [le_div_iff₀ hpos]
  calc b * n ≤ ((⌈b⌉₊ : ℕ) : ℝ) * n :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil b) hpos.le
    _ ≤ _ := h2
