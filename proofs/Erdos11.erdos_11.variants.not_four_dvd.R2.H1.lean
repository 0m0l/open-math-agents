import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R2
import Mathlib.Data.Nat.Squarefree

/-! The finite case of the Erdős 11 reduction. -/

-- Credit: @bigdegenenergy

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem finite_check :
    ∀ n : Fin 1000, 1 < (n : ℕ) → ¬ 4 ∣ (n : ℕ) →
      ∃ l : Fin 6, 2 ^ (l : ℕ) < (n : ℕ) ∧ Squarefree ((n : ℕ) - 2 ^ (l : ℕ)) := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R2.H1 := by
  intro n hn hn1000 h4
  exact finite_check ⟨n, hn1000⟩ hn h4
