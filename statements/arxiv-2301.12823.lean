import Mathlib

namespace OMA.S_arxiv_2301_12823

open Filter
open scoped BigOperators Topology

/-- Discriminant of the short Weierstrass equation y² = x³ + Ax + B. -/
def discriminant (A B : ℤ) : ℤ :=
  -16 * (4 * A ^ 3 + 27 * B ^ 2)

def jInvariant (A B : ℤ) : ℚ :=
  1728 * (4 * (A : ℚ) ^ 3) / (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2)

/-- The rational singular moduli, listed in Table 1 of Bilu, Luca and
Masser, *Collinear CM-points* (https://doi.org/10.2140/ant.2017.11.1047).
These are exactly the j-invariants of CM elliptic curves over ℚ. -/
def cmJInvariants : Finset ℚ :=
  {0, 1728, -3375, 8000, -32768, 54000, 287496, -12288000, 16581375,
    -884736, -884736000, -147197952000, -262537412640768000}

/-- The point at infinity contributes one to the projective point count. -/
noncomputable def frobeniusTrace (A B : ℤ) (p : ℕ) : ℤ :=
  (p : ℤ) - (Nat.card {xy : ZMod p × ZMod p //
    xy.2 ^ 2 = xy.1 ^ 3 + (A : ZMod p) * xy.1 + (B : ZMod p)} : ℤ)

/-- The normalized angle at the k-th prime, indexed from zero. At primes
of singular reduction for this integral equation the value is one half.
The equation can exclude finitely many additional primes beyond those of
bad reduction of the curve. Such a change affects at most finitely many
blocks of each fixed length, so it preserves the limit in Conjecture 1.1. -/
noncomputable def angle (A B : ℤ) (k : ℕ) : ℝ :=
  let p := Nat.nth Nat.Prime k
  if (p : ℤ) ∣ discriminant A B then 1 / 2
  else Real.arccos ((frobeniusTrace A B p : ℝ) / (2 * Real.sqrt p)) / Real.pi

/-- An antiderivative of the density 2 sin²(πx), normalized at zero. -/
noncomputable def satoTateCDF (x : ℝ) : ℝ :=
  x - Real.sin (2 * Real.pi * x) / (2 * Real.pi)

noncomputable def boxFrequency (x : ℕ → ℝ) {s : ℕ}
    (lo hi : Fin s → ℝ) (K : ℕ) : ℝ := by
  classical
  exact (((Finset.range K).filter fun k =>
    ∀ i : Fin s, x (k + i.val) ∈ Set.Icc (lo i) (hi i)).card : ℝ) / K

/-- Conjecture 1.1 of Mok and Zheng,
*Pseudorandomness of Sato-Tate Distributions for Elliptic Curves*
(https://arxiv.org/abs/2301.12823v2).

The joint empirical law of successive angles converges to the product
Sato–Tate law. Its marginals have continuous densities, so testing all
closed boxes in the cube is equivalent to weak convergence. Every elliptic
curve over ℚ admits a short Weierstrass equation with integral coefficients. -/
theorem main :
    ∀ A B : ℤ, discriminant A B ≠ 0 → jInvariant A B ∉ cmJInvariants →
      ∀ s : ℕ, 0 < s → ∀ lo hi : Fin s → ℝ,
        (∀ i, 0 ≤ lo i ∧ lo i ≤ hi i ∧ hi i ≤ 1) →
          Tendsto (boxFrequency (angle A B) lo hi) atTop
            (𝓝 (∏ i : Fin s, (satoTateCDF (hi i) - satoTateCDF (lo i)))) := by
  sorry

end OMA.S_arxiv_2301_12823
