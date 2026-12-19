import OMAReductions.R_PierpontPrime_infinitely_many_pierpont_primes_R1
import Mathlib

/-!
# PierpontPrime.infinitely_many_pierpont_primes.R1.H2

The reduction file itself proves this hypothesis as `transfer_is_proved`.
-/

theorem OMA.solution : OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R1.H2 :=
  OMA.R_PierpontPrime_infinitely_many_pierpont_primes_R1.transfer_is_proved
