import OMAReductions.R_oeis_a400171_R2_H2_R1
import Mathlib

/-!
The earlier desk analysis #1611176 handled exactly four prime factors.
Here the cases of exactly five or six factors are separated instead:
a primorial cutoff and finite check rule out divisibility in both cases.
-/
namespace OMA.R_oeis_a400171_R2_H2_R1_H2_R2

open OMA.S_oeis_a400171

def H1 : Prop :=
  ∀ k : ℕ, 1 < k → Squarefree k →
    (k.primeFactors.card = 5 ∨ k.primeFactors.card = 6) →
    ¬ primorialLog k ∣ arithmeticDerivative k

def H2 : Prop :=
  ∀ k : ℕ, 1 < k → (∀ p : ℕ, p.Prime → ¬ p ^ p ∣ k) →
    Squarefree k → (k.primeFactors.card = 4 ∨ 7 ≤ k.primeFactors.card) →
    primorialLog k ∣ arithmeticDerivative k →
    arithmeticDerivative k / primorialLog k = 1

theorem main : H1 → H2 → OMA.R_oeis_a400171_R2_H2_R1.H2 := by
  intro finite remaining k hk hp hdiv hsq hcard
  refine ⟨fun _ => hsq, fun _ => ?_⟩
  by_cases h : k.primeFactors.card = 5 ∨ k.primeFactors.card = 6
  · exact (finite k hk hsq h hdiv).elim
  · exact remaining k hk hp hsq (by omega) hdiv

end OMA.R_oeis_a400171_R2_H2_R1_H2_R2
