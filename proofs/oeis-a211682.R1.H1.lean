import OMAReductions.R_oeis_a211682_R1

-- Credit: @mikkolaaks0
-- Project to the last digit for 2 and 5, and use the period from the reduction otherwise.
open OMA.R_oeis_a211682_R1

theorem OMA.solution : OMA.R_oeis_a211682_R1.H1 := by
  intro k p hk hp cases h
  have special (d : p ∣ 100) : False := by
    have e : p ∣ 37 := Nat.modEq_zero_iff_dvd.mp
      ((h.of_dvd (dvd_mul_left p 99)).symm.trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_pow d hk.ne') 235)))
    have := (Nat.dvd_prime (by decide : Nat.Prime 37)).mp e
    rcases this with h1 | rfl
    · exact hp.ne_one h1
    · exact (by decide : ¬37 ∣ 100) d
  by_cases a : p = 2
  · exact special (by rw [a]; decide)
  by_cases b : p = 5
  · exact special (by rw [b]; decide)
  have f := (fold_exp hp a b k).trans h
  rw [Nat.mod_eq_zero_of_dvd ((cases.resolve_left a).resolve_left b), pow_zero, mul_one] at f
  have d := (Nat.modEq_iff_dvd' (by decide : 37 ≤ 235)).mp f.symm
  have := Nat.le_of_dvd (by decide : 0 < 235 - 37) d
  have := hp.two_le
  omega
