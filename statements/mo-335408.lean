import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Measuring rational function complexity by recurrence length

Source: https://mathoverflow.net/questions/335408 (P. Grabowski)
Credit: @samuelkahessay

The question asks for a way to measure complexity, motivated by the local
series counting solutions modulo powers of a prime. We use the least
denominator degree, allowing arbitrary polynomial parts. The first assertion
characterizes this measure directly in terms of the coefficients, over any
field. The second calibrates it on the singularities x^d = 0: the complexity
recovers their multiplicity at every prime.

For each n we use 1 through p^n as a complete residue system, including
the initial count modulo 1.
-/

namespace OMA.S_mo_335408

open Finset

def DenominatorBound {K : Type*} [Field K] (a : ℕ → K) (k : ℕ) : Prop :=
  ∃ P Q : Polynomial K, Q.coeff 0 = 1 ∧ Q.natDegree ≤ k ∧
    (Q : PowerSeries K) * PowerSeries.mk a = (P : PowerSeries K)

def RecurrenceBound {K : Type*} [Field K] (a : ℕ → K) (k : ℕ) : Prop :=
  ∃ c : ℕ → K, c 0 = 1 ∧ ∃ N : ℕ, ∀ n ≥ N,
    ∑ i ∈ range (k + 1), c i * a (n - i) = 0

def counts (p d n : ℕ) : ℚ :=
  ((range (p ^ n)).filter (fun x => p ^ n ∣ (x + 1) ^ d)).card

theorem main :
    (∀ (K : Type*) [Field K] (a : ℕ → K) (k : ℕ),
      DenominatorBound a k ↔ RecurrenceBound a k) ∧
    (∀ p d : ℕ, Nat.Prime p → 0 < d →
      ∀ k : ℕ, DenominatorBound (counts p d) k ↔ d ≤ k) := by
  sorry

end OMA.S_mo_335408
