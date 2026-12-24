import FormalConjectures.Wikipedia.Dickson

-- Credit: @PetrouilFan

open Set

/-!
# Stronger open core: Cunningham chains of length three

The target asks that infinitely many primes p have 2p+1 prime (safe primes). H1
asserts the strictly stronger open conjecture that infinitely many such p begin
a Cunningham chain of the first kind of length three, i.e. p, 2p+1 and 4p+3 are
all prime. Every p covered by H1 is already a safe prime, so H2 is a proved
inclusion bridge obtained from the infinite-subset transfer; it introduces no
new mathematical input. The stronger core remains open, so this is a strong-core
reduction and not a proof of it.
-/

namespace OMA.R_Dickson_infinite_safe_primes_R1

def H1 : Prop := Set.Infinite {p : ℕ | Prime p ∧ Prime (2 * p + 1) ∧ Prime (4 * p + 3)}

def H2 : Prop :=
  Set.Infinite {p : ℕ | Prime p ∧ Prime (2 * p + 1) ∧ Prime (4 * p + 3)} →
    Set.Infinite {p : ℕ | Prime p ∧ Prime (2 * p + 1)}

lemma transfer_is_proved : H2 := by
  intro h
  exact h.mono (by
    intro p hp
    exact ⟨hp.1, hp.2.1⟩)

theorem main : H1 → H2 → type_of% @Dickson.infinite_safe_primes := by
  intro h1 h2
  exact infinite_coe_iff.mpr (h2 h1)

end OMA.R_Dickson_infinite_safe_primes_R1
