import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ten factors for a quadratic sieve coefficient

Source: https://mathoverflow.net/questions/71364
Credit: @yuanli19960805

The reply on MathOverflow identifies an extra square root in the question.
In the self-initializing variant one uses A itself as a product of different
primes. Given b² ≡ n modulo A, the sieve polynomial (A x + b)² − n divided
by A has integer coefficients. Its leading coefficient is A. This works even
if A is squarefree and greater than one.

For the 277-bit size and radius 3 · 2¹⁶ in the question, the tenth root of
the ideal A lies strictly between 4364 and 4519. This is a geometric mean,
so the individual primes can be of different sizes. Fifty eligible primes
give binom(50,10) = 10272278170 different products before size filtering.

See the msieve source by Jason Papadopoulos, functions poly_init and
build_base_poly, in particular the target calculation and the last-factor loop.
https://github.com/radii/msieve/blob/4b1a493c28bddce928eeeef1ce09f58d2f63accf/mpqs/poly.c

After drawing distinct factors from size bins, the code divides its integer
target t by their product p. Comparing the two primes bracketing the quotient
leaves an error at most p times half their gap, plus less than p for flooring.
Our bounds concern the bracketing comparison when accepted. The code can
advance the pair if it encounters a duplicate. The number of factors also
depends on the version and available prime bins.

The question gives no specific integer n or numerical tolerance. To demonstrate
hundreds of distinct coefficients we give a 277-bit composite and use ten
factors as requested. The 792 prefixes use four fixed primes and five of
twelve others. In this example the two eligible final primes are 8707 and
9311. Every prefix admits the bracketing comparison, and every completed
product lies within 4% of the ideal A. A single modular root certifies all the
residue conditions. The example establishes feasibility for this size, without
a claim about all inputs or a reconstruction of a historical run.
-/

namespace OMA.S_mo_71364

/-- Compare the two distances to an integer quotient between the endpoints.
The left endpoint wins ties. -/
def nearer (i l r : ℕ) : ℕ := if r - i < i - l then r else l

/-- A candidate has ten distinct primes, an invertible modular square root of n,
and size within four percent of √(2n) divided by 196608. The last inequalities
avoid any issue of numerical approximation. -/
def Candidate (n a : ℕ) : Prop :=
  Squarefree a ∧ ¬ IsSquare a ∧ a.primeFactors.card = 10 ∧
  (∀ p ∈ a.primeFactors, 2^11 ≤ p ∧ p < 2^14) ∧
  n.Coprime a ∧ (∃ b : ℕ, b^2 ≡ n [MOD a]) ∧
  96^2 * (2*n) < (100 * 196608 * a)^2 ∧ (100 * 196608 * a)^2 < 104^2 * (2*n)

/-- The integer target used in the quotient comparison. -/
def target (n : ℕ) : ℕ := (Nat.sqrt (2*n) + 1) / 196608

/-- A nine-prime prefix followed by the closer of two fresh eligible primes
bracketing the integer quotient. -/
def Completed (n a : ℕ) : Prop :=
  ∃ p l r : ℕ, p.primeFactors.card = 9 ∧ l.Prime ∧ r.Prime ∧ l < r ∧
    l ∉ p.primeFactors ∧ r ∉ p.primeFactors ∧
    n.Coprime (l*r) ∧ (∃ b : ℕ, b^2 ≡ n [MOD l*r]) ∧
    l ≤ target n / p ∧ target n / p ≤ r ∧ a = p * nearer (target n / p) l r

/-- The polynomial identity, scale of the factors, last-factor error bound,
number of distinct products before filtering, and an explicit existence result
after imposing the size and residue constraints. -/
theorem main :
    (∀ a b n : ℤ, a ∣ b^2 - n → ∃ c : ℤ, ∀ x : ℤ,
      (a*x + b)^2 - n = a * (a*x^2 + 2*b*x + c)) ∧
    (∀ n : ℕ, 2^276 ≤ n → n < 2^277 →
      (196608 * 4364^10)^2 < 2*n ∧ 2*n < (196608 * 4519^10)^2) ∧
    (∀ t p l r : ℕ, 0 < p → l ≤ t / p → t / p ≤ r →
      2*t ≤ 2*(p * nearer (t / p) l r) + p*(r - l + 2) ∧
      2*(p * nearer (t / p) l r) ≤ 2*t + p*(r - l)) ∧
    (∀ (s : Finset ℕ) (k : ℕ), (∀ q ∈ s, Nat.Prime q) →
      ((s.powersetCard k).image fun u => ∏ q ∈ u, q).card = s.card.choose k) ∧
    (∃ n : ℕ, 2^276 ≤ n ∧ n < 2^277 ∧ (∃ u v : ℕ, 1 < u ∧ 1 < v ∧ n = u*v) ∧
      ∃ S : Finset ℕ, S.card = 792 ∧ ∀ a ∈ S, Candidate n a ∧ Completed n a) := by
  sorry

end OMA.S_mo_71364
