import Mathlib

/-!
# Distribution of slopes of prime values of irreducible binary forms

Ivan Horozov, Nickola Horozov, and Zouberou Sayibou, *Distribution of primes
represented by polynomials and Multiple Dedekind zeta functions*,
Conjecture 4.1 and its slope density in Lemma 4.2.
https://arxiv.org/abs/2207.14053

A homogeneous integer form of degree n is specified by its dehomogenization
p(Y) = f(1,Y). If its degree is below n, the form has X as a factor, so the
only extra irreducible forms are X and -X. Relative counts in nested slope
intervals express the distribution independently of the normalization
constant. The continuous zeta integral only uses slopes with f(1,t) positive,
as required by its radial domain f(x,y) ≥ 1.
-/

namespace OMA.S_arxiv_2207_14053

open Filter MeasureTheory Polynomial Set
open scoped Topology Interval

def binaryValue (n : ℕ) (p : ℤ[X]) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), p.coeff i * a ^ (n - i) * b ^ i

noncomputable def primeCount (n : ℕ) (p : ℤ[X]) (M : ℕ) (T : ℝ) : ℕ :=
  {x : ℕ × ℕ | 0 < x.1 ∧ 0 < x.2 ∧
    (binaryValue n p x.1 x.2).toNat.Prime ∧
    (binaryValue n p x.1 x.2).toNat < M ∧ (x.2 : ℝ) / x.1 < T}.ncard

noncomputable def slopeWeight (n : ℕ) (p : ℤ[X]) (t : ℝ) : ℝ :=
  if 0 < p.eval₂ (Int.castRingHom ℝ) t then
    p.eval₂ (Int.castRingHom ℝ) t ^ (-(2 : ℝ) / n)
  else 0

noncomputable def slopeMass (n : ℕ) (p : ℤ[X]) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, slopeWeight n p t

theorem main : ∀ (n : ℕ) (p : ℤ[X]), 0 < n →
    ((Irreducible p ∧ p.natDegree = n) ∨ (n = 1 ∧ IsUnit p)) →
    ∀ T T₀ : ℝ, 0 < T → T < T₀ → 0 < slopeMass n p T₀ →
    Tendsto (fun M : ℕ ↦ (primeCount n p M T : ℝ) / primeCount n p M T₀)
      atTop (𝓝 (slopeMass n p T / slopeMass n p T₀)) := by
  sorry

end OMA.S_arxiv_2207_14053
