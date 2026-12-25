import OMAReductions.R_oeis_a089305_R1_H1_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a089305_R1_H1_R1_H1_R1.H1 := by
  intro n q _ hn3 hq hq5 _ ⟨c, hc⟩
  have hq2 : 2 ≤ q := hq.two_le
  interval_cases q
  · rcases (⟨n / 2, by omega⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1) with ⟨k, rfl | rfl⟩
    · have hpar : 2 * k * (2 * k + 1) * (2 * k + 2) + 1 =
          2 * (k * (2 * k + 1) * (2 * k + 2)) + 1 := by ring
      rw [hpar] at hc
      omega
    · have hpar : (2 * k + 1) * (2 * k + 2) * (2 * k + 3) + 1 =
          2 * ((2 * k + 1) * (k + 1) * (2 * k + 3)) + 1 := by ring
      rw [hpar] at hc
      omega
  · set k := n / 3
    have hk : n = 3 * k + 1 := by omega
    have hmod3 : (3 * k + 1) * (3 * k + 2) * (3 * k + 3) + 1 =
        3 * ((3 * k + 1) * (3 * k + 2) * (k + 1)) + 1 := by ring
    rw [hk, hmod3] at hc
    omega
  · norm_num at hq
