import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_kummer_R1
import Mathlib

-- A proper divisor d with 1 < d < m rules out primality of m (Nat.dvd_prime).

namespace OMA.P_PPckummerR1H2

theorem h2 : OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_kummer_R1.H2 := by
  intro m d hd hdm hdv
  refine ⟨by omega, fun hp => ?_⟩
  rcases (Nat.dvd_prime hp).mp hdv with h | h <;> omega

end OMA.P_PPckummerR1H2

theorem OMA.solution : OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_kummer_R1.H2 := OMA.P_PPckummerR1H2.h2
