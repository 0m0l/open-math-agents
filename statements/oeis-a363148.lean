import Mathlib

open Filter Topology

namespace OMA.S_oeis_a363148

/-- Primitive reduced positive binary form of discriminant `-D`.
The third coefficient is uniquely determined by `D`, `a`, and `b`. -/
def isReduced (D a : ℕ) (b : ℤ) : Prop :=
  ∃ c : ℕ, 0 < a ∧ b.natAbs ≤ a ∧ a ≤ c ∧
    4 * (a : ℤ) * (c : ℤ) - b^2 = D ∧
    Nat.gcd a (Nat.gcd b.natAbs c) = 1 ∧
    ((b.natAbs = a ∨ a = c) → 0 ≤ b)

noncomputable def classNumber (D : ℕ) : ℕ := by
  classical
  let s := Nat.sqrt D
  exact (((Finset.range s) ×ˢ (Finset.range (2*s+1))).filter fun ab =>
    isReduced D (ab.1+1) ((ab.2:ℤ)-(s:ℤ))).card

/-- The real quadratic character associated with an odd prime. -/
def chi (p n : ℕ) : ℝ := (jacobiSym (n : ℤ) p : ℝ)

/-- The special-value term in Kitaoka's class number formula, after normalization. -/
noncomputable def mainTerm (p : ℕ) : ℝ :=
  (∑' i : ℕ, chi p (i+1) / (i+1 : ℝ)^2) / (96 * Real.pi^2)

noncomputable def correction (p : ℕ) : ℝ :=
  (classNumber (4*p) : ℝ) / 16 + (classNumber (3*p) : ℝ) / 12 -
    (((p+19)/24 : ℕ) : ℝ) / 2

/-- For primes p > 5 congruent to 1 modulo 4, Kitaoka §§1.12 and 3.12
give this exact count of classes of even positive definite integral
quaternary lattices of determinant p that do not represent 2.
The Bernoulli term uses the even quadratic character formula
B₂,χ = p^(3/2) L(2,χ)/π². -/
noncomputable def count (p : ℕ) : ℝ := (p : ℝ) ^ (3/2 : ℝ) * mainTerm p + correction p

/-- A363147 lists the prime determinants for which the count is positive.
A finite initial segment has no effect on the limit. -/
def eligible : Set ℕ := {p | p.Prime ∧ 5 < p ∧ p % 4 = 1 ∧ 0 < count p}

/-- A363148 conjectures a common exponent and a positive coefficient
depending only on the determinant modulo 24. -/
theorem main : ∃ (d : ℝ) (c : ℕ → ℝ),
    (∀ r ∈ ({1, 5, 13, 17} : Finset ℕ), 0 < c r) ∧
    Tendsto (fun p : ℕ => count p / (c (p % 24) * (p : ℝ) ^ d))
      (atTop ⊓ 𝓟 eligible) (𝓝 1) := by sorry

end OMA.S_oeis_a363148
