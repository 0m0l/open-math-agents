import FormalConjectures.OEIS.«108569»

open OeisA108569

-- Credit: @saientropy for the original disproof, @c10-glitch for the prior shortening.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/383b53aa66943d03f268b96450923e3e4f43fa3e/proofs/OeisA108569.conjecture.lean
-- Evaluate all occurrences of the totient via Euler's product formula in one certificate.
theorem OMA.disproof : ¬ (type_of% @OeisA108569.conjecture) := by
  intro h
  have ha : A 5095354107 := by
    refine ⟨by decide, ?_⟩
    simp only [Nat.totient_eq_div_primeFactors_mul]
    decide +kernel
  have hp : 0 < Nat.count A 5095354107 :=
    Nat.pos_of_ne_zero (Nat.count_ne_iff_exists.2 ⟨1, by decide, by decide⟩)
  exact (by decide : ¬ Even (5095354107 : ℕ)) (by
    simpa only [a, Nat.nth_count ha] using h _ hp)
