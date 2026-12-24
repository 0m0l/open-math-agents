import Mathlib

/-!
# Reducing mod p complex representations of finite reductive groups

Source: https://arxiv.org/abs/1810.10492 (G. Lusztig), Sections 1.3, 2.1, 2.2 and 2.4, type G_2
Credit: @pankajarm

What is stated: the explicit dimension computations of the paper for type G_2, for every prime
p at least 5 (the paper takes p large).
(1) Section 2.1: with dim V(n1 w1 + n2 w2) given by the Weyl dimension formula of 1.3,
  ab(a+b)(a+2b)(a+3b)(2a+3b)/120 with a = n1+1, b = n2+1, the dimensions d(w) of the
  modules M_1 = V_{p-1,0}, M_2 = V_{0,p-1}, M_121 = V_{p-4,1}, M_212 = V_{1,p-2},
  M_12121 = V_{p-4,0}, M_21212 = V_{0,p-2}, M_121212 = V_{p-1,p-1} are the seven polynomials
  listed in 2.1.
(2) Section 2.2 on the level of dimensions: the dimensions of the unipotent representations
  r, r', e_1, e_2, e', f, g = h, S listed in 1.3 equal the sums of the d(w) of the M_w in
  their decompositions in 2.2 (e.g. d(r') = d(1) + d(121) + d(2) + d(212)).
(3) Section 2.4 / Conjecture 2.3(ii) for G_2: with pi_w(t) the polynomial giving d(w)
  (here nu = 6), t^6 pi_w(1/t) = pi_w~(t) for the involution
  1 <-> 2, 121 <-> 212, 12121 <-> 21212, empty <-> 121212 (all signs turn out to be +).
Reading choices: dimensions are taken in the rationals; the polynomials pi_w(t) are written
via the same Weyl dimension expressions with p replaced by a nonzero rational t. The empty
word has pi(t) = 1 (M_empty = V_{0,0}).
Asks left out: the module-level statements (Brauer reduction itself, proved by Jantzen and
Mertens, cited by the paper) and the other types A_1, A_2, B_2, A_3; only the dimension
identities of type G_2 are formalized.
How it is settled: proved by polynomial identities in the proof file.
-/

namespace OMA.S_arxiv_1810_10492

/-- Weyl dimension formula for G_2 (Section 1.3), with a = n1 + 1 and b = n2 + 1. -/
def dimG2 (a b : ℚ) : ℚ := a * b * (a + b) * (a + 2 * b) * (a + 3 * b) * (2 * a + 3 * b) / 120

/-- dim V_{n1,n2}. -/
def V (n₁ n₂ : ℚ) : ℚ := dimG2 (n₁ + 1) (n₂ + 1)

theorem main : ∀ p : ℕ, p.Prime → 5 ≤ p →
    -- Section 2.1
    (V ((p : ℚ) - 1) 0 = (p : ℚ) * (p + 1) * (p + 2) * (p + 3) * (2 * p + 3) / 120 ∧
     V 0 ((p : ℚ) - 1) = (p : ℚ) * (p + 1) * (2 * p + 1) * (3 * p + 1) * (3 * p + 2) / 120 ∧
     V ((p : ℚ) - 4) 1 = (p : ℚ) * (p - 1) * (p + 1) * (p - 3) * (p + 3) / 30 ∧
     V 1 ((p : ℚ) - 2) = (p : ℚ) * (p - 1) * (p + 1) * (3 * p - 1) * (3 * p + 1) / 30 ∧
     V ((p : ℚ) - 4) 0 = (p : ℚ) * (p - 1) * (p - 2) * (p - 3) * (2 * p - 3) / 120 ∧
     V 0 ((p : ℚ) - 2) = (p : ℚ) * (p - 1) * (2 * p - 1) * (3 * p - 1) * (3 * p - 2) / 120 ∧
     V ((p : ℚ) - 1) ((p : ℚ) - 1) = (p : ℚ) ^ 6) ∧
    -- Section 2.2, dimensions: d(r), d(r'), d(e_1), d(e_2), d(e'), d(f), d(g) = d(h), d(S)
    ((p : ℚ) * (p + 1) ^ 2 * (p ^ 2 + p + 1) / 6 = V ((p : ℚ) - 1) 0 + V 0 ((p : ℚ) - 1) ∧
     (p : ℚ) * (p + 1) ^ 2 * (p ^ 2 - p + 1) / 2 =
       V ((p : ℚ) - 1) 0 + V ((p : ℚ) - 4) 1 + V 0 ((p : ℚ) - 1) + V 1 ((p : ℚ) - 2) ∧
     (p : ℚ) * (p ^ 4 + p ^ 2 + 1) / 3 =
       V ((p : ℚ) - 1) 0 + V ((p : ℚ) - 4) 0 + V 1 ((p : ℚ) - 2) ∧
     (p : ℚ) * (p ^ 4 + p ^ 2 + 1) / 3 =
       V ((p : ℚ) - 4) 1 + V 0 ((p : ℚ) - 1) + V 0 ((p : ℚ) - 2) ∧
     (p : ℚ) * (p - 1) ^ 2 * (p ^ 2 - p + 1) / 6 = V ((p : ℚ) - 4) 0 + V 0 ((p : ℚ) - 2) ∧
     (p : ℚ) * (p - 1) ^ 2 * (p ^ 2 + p + 1) / 2 =
       V ((p : ℚ) - 4) 1 + V ((p : ℚ) - 4) 0 + V 1 ((p : ℚ) - 2) + V 0 ((p : ℚ) - 2) ∧
     (p : ℚ) * (p ^ 2 - 1) ^ 2 / 3 = V ((p : ℚ) - 4) 1 + V 1 ((p : ℚ) - 2) ∧
     (p : ℚ) ^ 6 = V ((p : ℚ) - 1) ((p : ℚ) - 1)) ∧
    -- Section 2.4: t^6 pi_w(1/t) = pi_w~(t)
    (∀ t : ℚ, t ≠ 0 →
      t ^ 6 * V 0 0 = V (t - 1) (t - 1) ∧
      t ^ 6 * V (1 / t - 1) 0 = V 0 (t - 1) ∧
      t ^ 6 * V 0 (1 / t - 1) = V (t - 1) 0 ∧
      t ^ 6 * V (1 / t - 4) 1 = V 1 (t - 2) ∧
      t ^ 6 * V 1 (1 / t - 2) = V (t - 4) 1 ∧
      t ^ 6 * V (1 / t - 4) 0 = V 0 (t - 2) ∧
      t ^ 6 * V 0 (1 / t - 2) = V (t - 4) 0) := by sorry

end OMA.S_arxiv_1810_10492
