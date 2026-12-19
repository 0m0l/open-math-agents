import OMAStatements.S_oeis_a188145
import Mathlib

/-!
Disproof of the A188145 characterization.

Counterexample: n = 4748929206 = 2 * 3 * 7 * 37 * 1669 * 1831 (squarefree).
* n'  = 4769647901 = 347 * 709 * 19387 (composite),
* n'' = 20718695, and n'' + n = n'.
So n solves the equation, but its arithmetic derivative is not prime, so the right-hand side
of the stated equivalence fails.
-/

open OMA.S_oeis_a188145

namespace OMA.A188145Aux

/-- In a product of distinct primes every prime of the set has exponent one. -/
lemma fact_one (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (p : ℕ) (hp : p ∈ s) :
    (∏ q ∈ s, q).factorization p = 1 := by
  rw [Nat.factorization_prod (fun q hq => (hs q hq).ne_zero), Finsupp.finsetSum_apply,
    Finset.sum_eq_single_of_mem p hp]
  · rw [(hs p hp).factorization]; simp
  · intro q hq hqp
    rw [(hs q hq).factorization]; simp [hqp]

/-- The arithmetic derivative of a product of distinct primes. -/
lemma arithDeriv_prod (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    arithDeriv (∏ p ∈ s, p) = ∑ p ∈ s, (∏ q ∈ s, q) / p := by
  unfold arithDeriv
  rw [Nat.primeFactors_prod hs]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [fact_one s hs p hp, one_mul]

lemma deriv_one : arithDeriv 4748929206 = 4769647901 := by
  have hs : ∀ p ∈ ({2, 3, 7, 37, 1669, 1831} : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have e : (∏ p ∈ ({2, 3, 7, 37, 1669, 1831} : Finset ℕ), p) = 4748929206 := by decide
  have h := arithDeriv_prod _ hs
  rw [e] at h
  rw [h]
  decide

lemma deriv_two : arithDeriv 4769647901 = 20718695 := by
  have hs : ∀ p ∈ ({347, 709, 19387} : Finset ℕ), p.Prime := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  have e : (∏ p ∈ ({347, 709, 19387} : Finset ℕ), p) = 4769647901 := by decide
  have h := arithDeriv_prod _ hs
  rw [e] at h
  rw [h]
  decide

end OMA.A188145Aux

open OMA.A188145Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a188145.main) := by
  intro h
  have key := (h 4748929206 (by norm_num)).mp (by norm_num [deriv_one, deriv_two])
  have hp := key.2
  rw [deriv_one] at hp
  exact absurd hp (by norm_num)
