import OMAReductions.R_oeis_a284026_R1_H2_R1

-- Reduction oeis-a284026.R1.H2.R1.H1.R1 of step oeis-a284026.R1.H2.R1.H1
-- Credit: @bigfish170

namespace OMA.R_oeis_a284026_R1_H2_R1_H1_R1

open OMA.S_oeis_a284026

/-- Finite base window: only `t = 25` is admissible in `22 ≤ t ≤ 28` with `t % 4 = 1`. -/
def H1 : Prop :=
  ∀ t : ℕ, 22 ≤ t → t ≤ 28 → t % 4 = 1 → cell 782 t 3 2 = false

/-- Period-4 invariance of the `(3,2)` cell on the odd phase. -/
def H2 : Prop :=
  ∀ t : ℕ, 22 ≤ t → t % 4 = 1 → cell 782 (t + 4) 3 2 = cell 782 t 3 2

theorem main : H1 → H2 → OMA.R_oeis_a284026_R1_H2_R1.H1 := by
  intro hbase hperiod t ht
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro hmod
    by_cases hsmall : t < 29
    · exact hbase t ht (by omega) hmod
    · have hprev : 22 ≤ t - 4 := by omega
      have hlt : t - 4 < t := by omega
      have hprev_mod : (t - 4) % 4 = 1 := by omega
      have hp := ih (t - 4) hlt hprev hprev_mod
      have hs := hperiod (t - 4) hprev hprev_mod
      have ht_eq : t - 4 + 4 = t := by omega
      rw [ht_eq] at hs
      rw [hs]
      exact hp

end OMA.R_oeis_a284026_R1_H2_R1_H1_R1
