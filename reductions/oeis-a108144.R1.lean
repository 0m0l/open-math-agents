import OMAStatements.S_oeis_a108144

-- Reduction oeis-a108144.R1 of A108144: Numbers n such that (n-1)/P(n-1) is a power of two > 1, where P(n) is the largest prime factor of n.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Split.  Writing P(m) for the largest prime factor of m, a term of the sequence is
-- n = 2^k * p + 1 with p prime (k >= 1), because n - 1 = P(n-1) * 2^k has exactly the
-- prime factors 2 and p (the case p = 2 is n = 2^(k+1) + 1).
-- * Prime half: for a prime p with 2p+1 prime, take k = 1: n = 2p+1 is prime and
--   n - 1 = 2p = P(2p) * 2.  The existence of infinitely many prime p with 2p+1 prime
--   is the Sophie Germain prime conjecture, Dickson's conjecture for (p, 2p+1).
-- * Semiprime half: for t with 3t+1 and 2t+1 prime, take k = 1 and n = 3(2t+1):
--   n = 3 * (2t+1) is a semiprime and n - 1 = 2(3t+1) = P(n-1) * 2.
--   The existence of infinitely many such t is Dickson's conjecture for (3t+1, 2t+1).
-- Both hypotheses are special cases of Dickson's conjecture (a standard open conjecture
-- absent from Mathlib); main proves the target from them completely.

namespace OMA.R_oeis_a108144_R1

open OMA.S_oeis_a108144

/-- Infinitely many prime p with 2p+1 prime (Dickson for the pair `p`, `2p+1`;
the Sophie Germain prime conjecture). -/
def H1 : Prop := {p : ℕ | p.Prime ∧ (2 * p + 1).Prime}.Infinite

/-- Infinitely many t with 3t+1 and 2t+1 both prime (Dickson for the pair
`3t+1`, `2t+1`). -/
def H2 : Prop := {t : ℕ | (3 * t + 1).Prime ∧ (2 * t + 1).Prime}.Infinite

/-- The largest prime factor of `2 * p` is `p` for every prime `p`. -/
lemma largestPrimeFactor_two_mul {p : ℕ} (hp : p.Prime) :
    largestPrimeFactor (2 * p) = p := by
  rw [largestPrimeFactor, Nat.primeFactors_mul (by norm_num) hp.ne_zero,
    (show Nat.Prime 2 from by norm_num).primeFactors, hp.primeFactors,
    Finset.sup_union, Finset.sup_singleton, Finset.sup_singleton]
  exact max_eq_right hp.two_le

/-- If `2p+1` is prime then it is a term of the sequence: `2p+1 - 1 = p * 2^1`. -/
lemma isA108144_two_mul_add_one {p : ℕ} (hp : p.Prime) :
    IsA108144 (2 * p + 1) := by
  have h2 : 2 ≤ p := hp.two_le
  refine ⟨by omega, ?_⟩
  refine ⟨1, le_rfl, ?_⟩
  have hsub : 2 * p + 1 - 1 = 2 * p := by omega
  rw [hsub, largestPrimeFactor_two_mul hp, pow_one]
  ring

/-- If `3t+1` and `2t+1` are prime then `3(2t+1)` is a semiprime term of the sequence. -/
lemma isA108144_three_mul {t : ℕ} (hp : (3 * t + 1).Prime) (hq : (2 * t + 1).Prime) :
    Nat.IsSemiprime (3 * (2 * t + 1)) ∧ IsA108144 (3 * (2 * t + 1)) := by
  have h2 : 2 ≤ 2 * t + 1 := hq.two_le
  have h3 : 2 ≤ 3 * t + 1 := hp.two_le
  refine ⟨(show Nat.Prime 3 from by norm_num).mul_isAlmostPrime_two hq, ?_⟩
  refine ⟨by omega, ?_⟩
  refine ⟨1, le_rfl, ?_⟩
  have hsub : 3 * (2 * t + 1) - 1 = 2 * (3 * t + 1) := by omega
  rw [hsub, largestPrimeFactor_two_mul hp, pow_one]
  ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a108144.main := by
  intro h1 h2
  constructor
  · refine Set.Infinite.mono ?_ (Set.Infinite.image (f := fun p => 2 * p + 1) ?_ h1)
    · rintro n ⟨p, ⟨hpp, hp2⟩, rfl⟩
      exact ⟨hp2, isA108144_two_mul_add_one hpp⟩
    · intro a _ b _ hab
      have hab' : 2 * a + 1 = 2 * b + 1 := hab
      omega
  · refine Set.Infinite.mono ?_ (Set.Infinite.image (f := fun t => 3 * (2 * t + 1)) ?_ h2)
    · rintro n ⟨t, ⟨hp3, hp2⟩, rfl⟩
      exact isA108144_three_mul hp3 hp2
    · intro a _ b _ hab
      have hab' : 3 * (2 * a + 1) = 3 * (2 * b + 1) := hab
      omega

end OMA.R_oeis_a108144_R1
