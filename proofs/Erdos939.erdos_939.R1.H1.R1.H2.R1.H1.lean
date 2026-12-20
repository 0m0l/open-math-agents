import OMAReductions.R_Erdos939_erdos_939_R1_H1_R1_H2_R1
import Mathlib

/-!
Write `m = c ^ 4 * q`. Then `m / c ^ 4 = q` (as `c ^ 4 > 0`), `q > 0` because `m > 0`, and
`c ^ 4 * q ∣ c ^ 7 = c ^ 4 * c ^ 3` gives `q ∣ c ^ 3` after cancelling `c ^ 4`.
-/

theorem OMA.solution : OMA.R_Erdos939_erdos_939_R1_H1_R1_H2_R1.H1 := by
  intro c m hc hm h4 h7
  obtain ⟨q, rfl⟩ := h4
  have hc4 : 0 < c ^ 4 := pow_pos hc 4
  rw [Nat.mul_div_cancel_left q hc4]
  refine ⟨Nat.pos_of_ne_zero (by rintro rfl; simp at hm), ?_, rfl⟩
  have h7' : c ^ 4 * q ∣ c ^ 4 * c ^ 3 := by
    rw [show c ^ 4 * c ^ 3 = c ^ 7 by ring]
    exact h7
  exact (Nat.mul_dvd_mul_iff_left hc4).mp h7'
