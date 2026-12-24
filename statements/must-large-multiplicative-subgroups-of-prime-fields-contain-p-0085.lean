import Mathlib

/-!
# Additive triples x + y = z in large multiplicative subgroups of prime fields

Source: https://web.math.princeton.edu/~nalon/PDFS/multip3.pdf#page=12 (N. Alon and J. Bourgain,
Additive Patterns in Multiplicative Subgroups, GAFA 24 (2014), Section 4, Concluding remarks and
open problems, pages 12 and 13), in the precise form of the accepted Left to Solve community
proposal https://lefttosolve.com/p/must-large-multiplicative-subgroups-of-prime-fields-contain-p-0085

Is the following true? For every real ε > 0 there is an integer P₀(ε) such that for every prime
p ≥ P₀(ε) and every subgroup H of the multiplicative group F_p^× with |H| ≥ p^(2/3 + ε), there
exist x, y, z ∈ H with x + y = z in F_p. Repetitions are allowed. Equivalently, H contains u, v
with u + v = 1, since one may divide the original relation by z.

Alon and Bourgain recall that every subgroup of F_q^× of size at least q^(3/4) contains such a
relation (their Proposition 1.4), and they give infinitely many primes p with a sum-free subgroup
of F_p^× of size at least c p^(1/3) (their Theorem 1.1). In Section 4 they note that square-root
cancellation in the Fourier coefficients of multiplicative subgroups would force a solution of
x + y = 1 in every subgroup of size c q^(2/3), and that the tight threshold for a solution of
x + y = z may be q^(2/3 + o(1)) and not q^(1/2 + o(1)). The proposal asks for the unconditional
upper bound p^(2/3 + ε) over prime fields.

Conventions:
- The source asks whether the statement is true; main states the affirmative answer, which is
  what the threshold q^(2/3 + o(1)) suggested by Alon and Bourgain would give.
- F_p is ZMod p for p : ℕ with the hypothesis p.Prime; F_p^× is the unit group (ZMod p)ˣ, and H
  ranges over all of Subgroup (ZMod p)ˣ.
- |H| is Nat.card H. The size condition |H| ≥ p^(2/3 + ε) is non-strict and uses the real power
  (p : ℝ) ^ ((2 / 3 : ℝ) + ε) (Real.rpow; p ≥ 2 is positive, so there is no junk value), with the
  exponent 2/3 computed in ℝ.
- P₀ is taken in ℕ; this is equivalent to an integer P₀, since p ≥ 0.
- x, y, z are elements of H (units of ZMod p), and x + y = z is the addition of ZMod p applied to
  their values (Units.val); x, y, z need not be distinct. main uses this form, not the equivalent
  form u + v = 1.
- ε ranges over all positive reals; for ε ≥ 1/3 no subgroup meets the size condition, since
  |H| ≤ p - 1 < p, so those cases hold vacuously, as in the source.

Not stated here: the matching lower bound (sum-free subgroups of size p^(2/3 - o(1))) and the
case of non-prime fields F_q, which the remark of Alon and Bourgain also covers.

Credit: @cenyejinxi
-/

namespace OMA.S_must_large_multiplicative_subgroups_of_prime_fields_contain_p_0085

theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p →
      ∀ H : Subgroup (ZMod p)ˣ, (p : ℝ) ^ ((2 / 3 : ℝ) + ε) ≤ (Nat.card H : ℝ) →
        ∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ H, (x : ZMod p) + (y : ZMod p) = (z : ZMod p) := by
  sorry

end OMA.S_must_large_multiplicative_subgroups_of_prime_fields_contain_p_0085
