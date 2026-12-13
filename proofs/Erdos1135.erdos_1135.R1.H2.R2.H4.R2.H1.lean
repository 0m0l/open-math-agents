import OMAReductions.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R2
import Mathlib

/-! A finite check: every `n < 1000` in the listed classes drops below itself within fewer than
`140` steps of `collatzStep` (the largest stopping time needed is `63`), which the kernel
verifies directly. -/

namespace OMA.P_Erdos1135_erdos_1135_R1_H2_R2_H4_R2_H1

open CollatzConjecture

theorem fin_part : ∀ n < 1000, 1 < n → n % 9 = 5 →
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239,
      251, 255] : List ℕ) →
    ∃ k < 140, collatzStep^[k] n < n := by
  decide +kernel

end OMA.P_Erdos1135_erdos_1135_R1_H2_R2_H4_R2_H1

open CollatzConjecture OMA.P_Erdos1135_erdos_1135_R1_H2_R2_H4_R2_H1 in
theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R2.H1 := by
  intro n h1 h2 h3 h4
  obtain ⟨k, -, hk⟩ := fin_part n h2 h1 h3 h4
  exact ⟨k, hk⟩
