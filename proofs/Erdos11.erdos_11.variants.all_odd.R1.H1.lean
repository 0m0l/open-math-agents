import OMAReductions.R_Erdos11_erdos_11_variants_all_odd_R1
import Mathlib

/-! Step Erdos11.erdos_11.variants.all_odd.R1.H1: hypothesis H1 of reduction
Erdos11.erdos_11.variants.all_odd.R1
Credit: @nunukim
Take `k = n - 1` and `l = 0`: `n = (n - 1) + 2 ^ 0`. -/

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_all_odd_R1.H1 := by
  intro n _ hn hsq
  exact ⟨n - 1, 0, hsq, by rw [pow_zero]; omega⟩
