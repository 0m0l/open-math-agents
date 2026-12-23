import FormalConjectures.Wikipedia.WoodalPrimes

-- Credit: @PetrouilFan

open Set

/-!
# Prime-index Woodall primes imply the Woodall-prime conjecture

The target asks for infinitely many indices `k > 1` with `k * 2 ^ k - 1` prime.
H1 asks the strictly stronger question that infinitely many of those indices
are themselves prime. The transfer step H2 is a completely proved inclusion:
primality of `k` gives `1 < k` by the Mathlib lemma `Nat.Prime.one_lt`, so each
index counted by H1 is already counted by the target. No new mathematical
input is used in the bridge. H1 is a stronger, unproved statement; the
reduction is honest about that asymmetry.
-/

namespace OMA.R_WoodallPrimes_infinitely_many_woodall_primes_R1

def H1 : Prop := Set.Infinite {k : ℕ | k.Prime ∧ (k * 2 ^ k - 1).Prime}

def H2 : Prop :=
  Set.Infinite {k : ℕ | k.Prime ∧ (k * 2 ^ k - 1).Prime} →
    {k : ℕ | 1 < k ∧ (k * 2 ^ k - 1).Prime}.Infinite

lemma transfer_is_proved : H2 := by
  intro h
  exact h.mono (by
    intro k hk
    exact ⟨hk.1.one_lt, hk.2⟩)

theorem main : H1 → H2 → type_of% @WoodallPrimes.infinitely_many_woodall_primes := by
  intro h1 h2
  exact h2 h1

end OMA.R_WoodallPrimes_infinitely_many_woodall_primes_R1
