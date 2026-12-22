import OMAReductions.R_oeis_a242483_R2

/-!
# Odd perfect numbers: square parity and Euler form

This reduction separates the two classical proved structural facts from the open residual.

* `H1` is the elementary square case: an odd square has odd divisor sum, whereas `2*n` is even.
* `H2` is Euler's theorem: an odd perfect number which is not a square has the canonical form
  `p^e*m^2` with `p` prime, `p ≡ e ≡ 1 (mod 4)`, `m > 1` odd, and `p ∤ m`.
* `H3` is the remaining open assertion that no number of this Euler form is perfect.

Proof-source references for the two named classical steps (not imported here):
`proofs/PerfectNumbers.odd_perfect_number_conjecture.R2.H2.R1.H2.R1.H1.lean`
(Euler 1747, formalized by @Oceanswave) and
`reductions/AlmostPerfectNumbers.exists_almost_perfect_not_power_of_two.R1.H1.R3.lean`
(odd-sigma/square parity, @MBimrose).
-/

namespace OMA.R_oeis_a242483_R2_H1_R1

open OMA.S_oeis_a242483

/-- An odd square has odd divisor sum and therefore cannot be perfect. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → IsSquare n → sigma n ≠ 2 * n

/-- Euler's structure theorem for an odd perfect number which is not a square. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → ¬ IsSquare n → sigma n = 2 * n →
    ∃ p e m : ℕ, p.Prime ∧ p % 4 = 1 ∧ e % 4 = 1 ∧ Odd m ∧ 1 < m ∧ ¬ p ∣ m ∧
      n = p ^ e * m ^ 2

/-- Open residual: no odd number of Euler form is perfect. -/
def H3 : Prop :=
  ∀ p e m : ℕ, p.Prime → p % 4 = 1 → e % 4 = 1 → Odd m → 1 < m → ¬ p ∣ m →
    sigma (p ^ e * m ^ 2) ≠ 2 * (p ^ e * m ^ 2)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a242483_R2.H1 := by
  intro h1 h2 h3 n hn hodd heq
  by_cases hsquare : IsSquare n
  · exact h1 n hn hodd hsquare heq
  · obtain ⟨p, e, m, hp, hp4, he4, hm_odd, hm1, hpdvd, rfl⟩ :=
      h2 n hn hodd hsquare heq
    exact h3 p e m hp hp4 he4 hm_odd hm1 hpdvd heq

end OMA.R_oeis_a242483_R2_H1_R1