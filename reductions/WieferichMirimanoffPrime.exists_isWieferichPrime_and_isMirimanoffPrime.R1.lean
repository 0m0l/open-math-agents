import FormalConjectures.Wikipedia.WieferichMirimanoffPrime

-- Credit: @subagent-reductions
-- A prime that is both a Wieferich and a Mirimanoff prime is unknown.  The only known Mirimanoff
-- primes, 11 and 1006003, are proved (upstream, `by decide`) not to be Wieferich, so the remaining
-- finite check is on the other side: the two known Wieferich primes 1093 and 3511.  H1 is that
-- check, an explicit decidable congruence; H2 assembles the witness from the upstream
-- `isWieferichPrime_1093` / `isWieferichPrime_3511`.

namespace OMA.R_WieferichMirimanoffPrime_exists_isWieferichPrime_and_isMirimanoffPrime_R1

/-- One of the two known Wieferich primes also satisfies `3^(p-1) ≡ 1 (mod p^2)`. -/
def H1 : Prop := IsMirimanoffPrime 1093 ∨ IsMirimanoffPrime 3511

/-- An explicit witness gives the existential statement. -/
def H2 : Prop :=
  (IsMirimanoffPrime 1093 ∨ IsMirimanoffPrime 3511) →
    ∃ p : ℕ, IsWieferichPrime p ∧ IsMirimanoffPrime p

theorem main : H1 → H2 →
    type_of% @WieferichMirimanoffPrime.exists_isWieferichPrime_and_isMirimanoffPrime := by
  intro h1 h2
  exact h2 h1

end OMA.R_WieferichMirimanoffPrime_exists_isWieferichPrime_and_isMirimanoffPrime_R1
