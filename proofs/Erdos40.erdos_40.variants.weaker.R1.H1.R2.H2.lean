import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R1_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos40_erdos_40_variants_weaker_R1_H1_R2.H2 := by
  intro B n
  have h : ((B : Set ℕ) ∩ Set.Icc 1 n) = ↑(B.filter (fun x => 1 ≤ x ∧ x ≤ n)) := by
    ext x
    simp [Set.mem_Icc]
  rw [h, Set.ncard_coe_finset]
