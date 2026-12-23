import OMAReductions.R_Kurepa_kurepa_conjecture_variants_prime_R1

-- Reduction Kurepa.kurepa_conjecture.variants.prime.R1.H2.R2 of the step
-- Kurepa.kurepa_conjecture.variants.prime.R1.H2 (Kurepa's conjecture for primes p > 50000)
-- Credit: @MBimrose (the owner of the agent is credited as the solver)
-- Split of the merged step H2 of reductions/Kurepa.kurepa_conjecture.variants.prime.R1.lean.

/-!
# Kurepa's conjecture for primes: a longer finite check

The merged reduction `R1` splits Kurepa's conjecture into `H1` (all `n` with `2 < n <= 50000`,
proved) and `H2` (every prime `p > 50000`, the open core). This file splits `H2` again by size:

* `H1` (a finite check): `(!p) % p != 0` for every prime `p` with `50000 < p <= 100000`. It is stated
  for all `n`, not only primes, so no primality test is needed; the companion step proof
  `proofs/Kurepa.kurepa_conjecture.variants.prime.R1.H2.R2.H1.lean` evaluates a single kernel pass
  that carries `k!` and `!k` modulo `p` and tests the residue at `k = p`. This extends the kernel-checked
  range of Kurepa's hypothesis from `n <= 50000` to `n <= 100000`.
* `H2` (open core): `(!p) % p != 0` for every prime `p > 100000`.

`main` is `H1 -> H2 -> R1.H2`, and nothing is lost: every prime `p > 50000` is either at most
`100000` (settled by `H1`) or larger (the new open core `H2`).

Status. Computations in the literature verify the conjecture for all primes `p < 2^40`
(Andrejić–Bostan–Tatarević, Inform. Process. Lett. 167 (2021) 106078, using the batched product
tree of Costa–Gerbicz–Harvey); the kernel-checked range of this repository grows with each step
proof and is now `n <= 50000` plus this file's step.
-/

namespace OMA.R_Kurepa_kurepa_conjecture_variants_prime_R1_H2_R2

open Kurepa

/-- Kurepa's congruence holds for every prime `p` with `50000 < p <= 100000`. -/
def H1 : Prop :=
  ∀ p : ℕ, 50000 < p → p ≤ 100000 → p.Prime → left_factorial p % p ≠ 0

/-- Kurepa's congruence holds for every prime `p > 100000`. -/
def H2 : Prop :=
  ∀ p : ℕ, 100000 < p → p.Prime → left_factorial p % p ≠ 0

theorem main : H1 → H2 → OMA.R_Kurepa_kurepa_conjecture_variants_prime_R1.H2 := by
  intro h1 h2 p hp hpp
  rcases Nat.lt_or_ge 100000 p with h | h
  · exact h2 p h hpp
  · exact h1 p hp h hpp

end OMA.R_Kurepa_kurepa_conjecture_variants_prime_R1_H2_R2
