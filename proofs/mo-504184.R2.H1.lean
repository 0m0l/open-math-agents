import OMAReductions.R_mo_504184_R2
import Mathlib

-- Credit: @bigdegenenergy for the prime-power reduction.
theorem OMA.solution : OMA.R_mo_504184_R2.H1 := by
  intro x q k hx hq hval p hp hdiv hbad
  have hd : p ∣ 2 * q ^ k := by
    rw [hval] at hdiv
    exact_mod_cast hdiv
  have hpq : p = q := by
    rcases hp.dvd_mul.mp hd with h | h
    · rcases (Nat.dvd_prime Nat.prime_two).mp h with h1 | h2
      · exact (hp.ne_one h1).elim
      · subst p
        norm_num at hbad
    · exact Nat.prime_eq_prime_of_dvd_pow hp hq h
  subst p
  have hx0 : (x : ZMod 3) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).2 hx
  have hq1 : (q : ZMod 3) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff' q 1 3).2 hbad
  have hmod := congrArg (fun z : ℤ => (z : ZMod 3)) hval
  push_cast at hmod
  have h12 : (1 : ZMod 3) = 2 := by
    simpa [hx0, hq1] using hmod
  exact (by decide : (1 : ZMod 3) ≠ 2) h12
