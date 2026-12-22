import OMAReductions.R_oeis_a127441_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Prime.Factorial

-- Credit: @MMexicann
-- One prime just beyond each block of ten works throughout that block.
-- The largest distance is 43. The factorial tests every possible small divisor.
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_oeis_a127441_R1_H2_R1_H2_R1.H3 := by
  intro n hn hb
  have check : ∀ i < 300, ∃ d < 34,
      Nat.Coprime (6000+10*(i+1)+d+1) (Nat.factorial 100) := by
    decide +kernel
  let i := (n-(6000+1))/10
  obtain ⟨d,hd,h⟩ := check i (by unfold i; omega)
  let p := 6000+10*(i+1)+d+1
  have a : n < p := by unfold p i; omega
  have b : p-n ≤ 43 := by unfold p i; omega
  refine ⟨p,?_,a,(Nat.pow_le_pow_left b 2).trans (by omega)⟩
  have t := (Nat.coprime_factorial_iff (show p ≠ 1 by omega)).mp h
  by_contra x
  have c : 101^2 ≤ p := (Nat.pow_le_pow_left t 2).trans (Nat.minFac_sq_le_self (show 0 < p by omega) x)
  omega
