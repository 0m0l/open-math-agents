import OMAReductions.R_Fermat_infinite_fermat_primes_R1

-- Step Fermat.infinite_fermat_primes.R1.H1
-- Credit: @AlAntonov
-- uses note #2323432
-- The Lucas argument is adapted from Mathlib's Nat.pepin_primality.

open Nat ZMod

theorem OMA.solution : OMA.R_Fermat_infinite_fermat_primes_R1.H1 := by
  rintro n ⟨a, ha⟩
  have hn := Nat.two_lt_fermatNumber n
  letI : Fact (2 < n.fermatNumber) := ⟨hn⟩
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).mpr ha
  have hOne : 1 ≤ n.fermatNumber := by omega
  rw [Nat.cast_pow, Nat.cast_sub hOne, ZMod.natCast_self, Nat.cast_one, zero_sub] at hcast
  have hfull : n.fermatNumber - 1 = 2 ^ (2 ^ n) := by
    simp [Nat.fermatNumber]
  have hdouble : n.fermatNumber - 1 = 2 ^ (2 ^ n - 1) * 2 := by
    rw [hfull, ← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
  apply lucas_primality (a := (a : ZMod n.fermatNumber))
  · rw [hdouble, pow_mul, hcast, neg_one_sq]
  · intro p hp hdiv
    rw [hfull] at hdiv
    have hpTwo : p = 2 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdiv)
    subst p
    rw [hdouble, Nat.mul_div_cancel _ Nat.two_pos, hcast]
    exact neg_one_ne_one
