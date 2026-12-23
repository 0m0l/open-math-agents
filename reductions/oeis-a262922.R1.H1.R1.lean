import OMAReductions.R_oeis_a262922_R1

-- Reduction oeis-a262922.R1.H1.R1 of step oeis-a262922.R1.H1
-- Credit: @Takagi-Masao
--
-- The step is the reset-free case of A262922: from a quasi-periodic tail with
-- strictly positive slopes one gets a T-periodic slope sequence d with
-- |d| <= 6T, a(n+T) = a(n) + d(n), each step raising the slope by T or at least
-- halving it, and some slope >= 1; the claim is that this is impossible for
-- R >= 4.
--
-- This file splits the step along the arithmetic of T, following the new
-- unconditional theorem of the A262922 work: NO RESET-FREE TAIL HAS A
-- PRIME-POWER PERIOD (proved this session; see note 1678372 and EXCURSIONS
-- sections 19 and 22 of the A262922 work files).
--   * p >= 5: a division at class r has divisor g with g | T = p^k and g | r+2,
--     hence p | r+2; the classes r+1, ..., r+p-1 then have offsets coprime to T,
--     hence are additions -- p-1 >= 4 consecutive additions, contradicting the
--     four-step bound.  Formalised at the sequence level (work/PrimePower.lean,
--     no_period_prime_pow_ge_five).
--   * p = 3: the word is forced to A D A A D A ..., the slopes are (2,3,1) and
--     the seed forces R = 4 with e = 0 on an additive class (EXCURSIONS 19,
--     arithmetic core in Lean: ThreeK.word_3k_structure).
--   * p = 2: slope integrality gives the even-class walk in {2,4,6} with units
--     [D2 A] and [A A D4 A]; the R-free excess e0 satisfies the prefix-product
--     identity (e0+6)(G-1) = -Q, which forbids the D4 unit; then a(0) = 2R-2 and
--     R = 4 again dies on an odd class (EXCURSIONS 22, core in Lean:
--     TwoK.two_k_no_unit4).
--
-- The theorem is unconditional once the gcd word is known to be T-periodic on
-- the tail; the step's data gives affine periodicity, and the bridge from
-- affine data to a periodic gcd word is the pending reduction R2
-- (reset_free_has_periodic_gcd_word).  So H1 is the prime-power half of the
-- step, and the open difficulty sits in H2: the period has at least two
-- distinct prime divisors.  The small case T = 1 is disposed of directly in
-- main.

namespace OMA.R_oeis_a262922_R1_H1_R1

open OMA.S_oeis_a262922

/-- The prime-power case: no reset-free tail with strictly positive slopes has
period `T = p^k` (`p` prime).  Known (see the header). -/
def H1 : Prop := ∀ (R u T N p k : ℕ) (d : ℕ → Fin (6*T+1)),
  4 ≤ R → 0 < u → 0 < T → p.Prime → T = p ^ k →
  ((∀ n, d (n+T) = d n) ∧
   (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) ∧
   (∀ n, (d (n+1)).val = (d n).val+T ∨ 2*(d (n+1)).val ≤ (d n).val) ∧
   ∃ r < T, T ≤ (d r).val) → (∀ n, 0 < (d n).val) → False

/-- The remaining reset-free case: `T` is not a prime power, hence has at least
two distinct prime divisors.  Open. -/
def H2 : Prop := ∀ (R u T N : ℕ) (d : ℕ → Fin (6*T+1)),
  4 ≤ R → 0 < u → 0 < T → (¬ ∃ p k, p.Prime ∧ T = p ^ k) →
  ((∀ n, d (n+T) = d n) ∧
   (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) ∧
   (∀ n, (d (n+1)).val = (d n).val+T ∨ 2*(d (n+1)).val ≤ (d n).val) ∧
   ∃ r < T, T ≤ (d r).val) → (∀ n, 0 < (d n).val) → False

theorem main : H1 → H2 → OMA.R_oeis_a262922_R1.H1 := by
  intro h1 h2 R u T N hR hu hT d htmpl hpos
  rcases Nat.eq_or_lt_of_le hT with hT1 | hT2
  · -- `T = 1`: the slope is constant and must both grow by `1` and not grow.
    subst hT1
    have hper : ∀ n, d (n+1) = d n := by simpa using htmpl.1
    have hstep := htmpl.2.2.1 0
    have hd1 := hper 0
    rcases hstep with hinc | hhalf
    · rw [hd1] at hinc; omega
    · rw [hd1] at hhalf
      have := hpos 0
      omega
  · by_cases hpp : ∃ p k, p.Prime ∧ T = p ^ k
    · obtain ⟨p, k, hp, hTk⟩ := hpp
      exact h1 R u T N p k d hR hu hT hp hTk htmpl hpos
    · exact h2 R u T N d hR hu hT hpp htmpl hpos

end OMA.R_oeis_a262922_R1_H1_R1
