import OMAReductions.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-!
The last two denominators give a divisor pair of the same integer.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H2

private theorem offset {a g p q : ℕ} (ha : 1 < a) (hp : 1 < p) (hq : 0 < q)
    (h : p * q * g + 1 = a * (p + q)) :
    ∃ d : ℕ, 0 < d ∧ p * g = a + d ∧ q * d + 1 = a * p := by
  have hap : 1 < a * p := by
    have hm := Nat.mul_le_mul (show 2 ≤ a by omega) (show 2 ≤ p by omega)
    omega
  have hmul : q * (p * g) + 1 = a * p + q * a := by
    calc
      _ = p * q * g + 1 := by ring
      _ = _ := h.trans (by ring)
  have hle : q * a ≤ q * (p * g) := by omega
  have hle' := Nat.le_of_mul_le_mul_left hle hq
  let d := p * g - a
  have hd : p * g = a + d := by dsimp [d]; omega
  rw [hd, mul_add] at hmul
  have hd' : 0 < d := by
    by_contra! hz
    have he : d = 0 := by omega
    rw [he, mul_zero] at hmul
    omega
  exact ⟨d, hd', hd, by omega⟩

theorem factor_pair : OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro a g p q ha hp hpq heq
  have hq : 1 < q := hp.trans_le hpq
  obtain ⟨d, hd, hpd, hqd⟩ := offset ha hp (by omega : 0 < q) heq
  have heq' : q * p * g + 1 = a * (q + p) := by simpa only [mul_comm q p, add_comm q p] using heq
  obtain ⟨e, _, hqe, hpe⟩ := offset ha hq (by omega : 0 < p) heq'
  have hg : 0 < g := by
    by_contra! hz
    have hh : g = 0 := by omega
    rw [hh, mul_zero] at hpd
    omega
  have hprod : (a + d) * (a + e) + g = a * ((a + d) + (a + e)) := by
    rw [← hpd, ← hqe]
    calc
      _ = (p * q * g + 1) * g := by ring
      _ = _ := by rw [heq]; ring
  have hde : d * e + g = a * a := by nlinarith only [hprod]
  have hdLt : d < a := by
    have hdLe : d ≤ e := by have := Nat.mul_le_mul_right g hpq; omega
    by_contra! had
    have := Nat.mul_le_mul had (had.trans hdLe)
    omega
  exact ⟨d, e, hg, hd, hdLt, by omega, hpd, hqe, hqd, hpe⟩

end OMA.P_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1.H2 :=
  OMA.P_mse_2615963_R3_H2_R3_H1_R1_H1_R1_H2_R1_H2_R1_H2.factor_pair
