import FormalConjectures.ErdosProblems.«828»

-- Reduction Erdos828.erdos_828.variants.lehmer_conjecture.R2 of Erdős Problem 828 — Lehmer's totient
-- conjecture in the form phi n | n - 1 iff n is prime (module declaration
-- Erdos828.erdos_828.variants.lehmer_conjecture).
-- Credit: lead sw-ehj.13.9 with workers sw-ehj.13.9.1 (index-2 rank bound) and sw-ehj.13.2
-- (finite rank bounds); the omega <= 6 machinery is reused from
-- proofs/Erdos828.erdos_828.variants.lehmer_conjecture.lean (previous team sw-x4q.16.1.*).
--
-- This reduction isolates the OPEN CORE into its prime-factor count.  It does NOT solve the
-- target and it claims no new bound.
--
-- H1 is the exclusion `omega <= 7`.  It is LITERATURE-BACKED, not new mathematics: Cohen-Hagis
-- (1980) prove in print that a composite Lehmer number must have omega(n) >= 14 (and n > 10^30),
-- which already supersedes `omega <= 7`; Lehmer (1932) had `omega <= 6`.  H1 is proved
-- self-containedly in the sibling step proof
-- `proofs/Erdos828.erdos_828.variants.lehmer_conjecture.R2.H1.lean` only because the reduction's
-- use needs that case available inside the repository.
--
-- H2 is the target's forward direction restricted to composites with at least eight prime
-- factors: strictly weaker than the target, the residual open statement, not a conjunct split,
-- and not a restatement of the core (the core is `H1 and H2`).

namespace OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R2

/-- Every composite `n > 1` with at most seven prime factors fails `phi n | n - 1`.
(Lehmer (1932) for `omega <= 6`; the case `omega = 7` is the new step of this reduction.) -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → n.primeFactors.card ≤ 7 → ¬ (Nat.totient n ∣ n - 1)

/-- The open core, restricted to composites with at least eight prime factors.  This is
*strictly easier* than the target (it is the target's forward direction with the extra
hypothesis `8 <= omega n`). -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → 8 ≤ n.primeFactors.card → Nat.totient n ∣ n - 1 → n.Prime

theorem main : H1 → H2 → type_of% @Erdos828.erdos_828.variants.lehmer_conjecture := by
  intro h1 h2 n hn
  constructor
  · intro hdvd
    by_contra hnp
    have hnp' : ¬ n.Prime := fun h => hnp (Nat.prime_iff.mp h)
    rcases Nat.lt_or_ge n.primeFactors.card 8 with h8 | h8
    · exact h1 n hn hnp' (by omega) hdvd
    · exact hnp (Nat.prime_iff.mp (h2 n hn h8 hdvd))
  · intro hp
    have hp' : n.Prime := Nat.prime_iff.mpr hp
    rw [Nat.totient_prime hp']

end OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R2
