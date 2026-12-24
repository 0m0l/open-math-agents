import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_R1
import Mathlib

/-!
  Threshold split for H1 of PrimorialPrime.infinitely_many_primorial_primes.variants.composite.R1 at B = 18.
  For every B ≤ 18, q = 19 is prime with 5 < 19, B < 19, and (∏ p < 19 prime, p) % 19 = 18 = 19 - 1.
  The leftover is every B > 18.
-/

namespace OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_R1_H1_R1
open scoped BigOperators

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 18 → ∃ q : ℕ, q.Prime ∧ 5 < q ∧ B < q ∧
    let P := ∏ p ∈ (Finset.range q).filter Nat.Prime, p
    P % q = 1 ∨ P % q = q - 1

def H2 : Prop :=
  ∀ B : ℕ, 18 < B → ∃ q : ℕ, q.Prime ∧ 5 < q ∧ B < q ∧
    let P := ∏ p ∈ (Finset.range q).filter Nat.Prime, p
    P % q = 1 ∨ P % q = q - 1

theorem H1_holds : H1 := by
  intro B hB
  refine ⟨19, by norm_num, by omega, by omega, ?_⟩
  right
  decide

theorem main : H1 → H2 → OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_R1.H1 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 18 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_R1_H1_R1
