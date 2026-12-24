import OMAReductions.R_mo_501888_R1
import Mathlib

/-!
# Overlap of local periods and sums of short cycles

The first-quarter orbit condition follows the approach of desk note
1035106 and related reductions in PRs 262699 and 273365.
The additional restrictions concern complementary divisors U and V.
If their local periods are incomparable with gcd g, Bezout gives
positive multiples a and b of those periods with a+b congruent to g
modulo the full period. H2 then forces 5^g ≥ 1+U+V, and even gives
a representation with positive coefficients. H3 precludes vanishing
two- and three-term sums modulo the square and rigidifies five-term sums.
H4, an orbit escape assertion subject to these restrictions, is open.
-/

namespace OMA.R_mo_501888_R1_H2_R3

open Finset

/-- All residues of powers of five are in the first quarter. -/
def H1 : Prop :=
  ∀ (N n : ℕ) (a : ℕ → ℕ), 0 < N → 1000 < n →
    (∀ i ∈ Icc 1 N, a i = 0 ∨ a i = 4) →
    5^N - 1 = n^2 * ∑ i ∈ Icc 1 N, a i * 5^(N-i) →
    ∀ j : ℕ, 5^j % (4*n^2) < n^2

/-- The residue at a joint phase is in a translated positive semigroup. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n →
    (∀ j : ℕ, 5^j % (4*n^2) < n^2) →
    let D := 4*n^2
    ∀ U V a b : ℕ, U ∣ D → V ∣ D → D ∣ U*V →
      5^a ≡ 1 [MOD U] → 5^b ≡ 1 [MOD V] →
      5^a % D ≠ 1 → 5^b % D ≠ 1 →
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 5^(a+b) % D = 1 + U*x + V*y

/-- Sums of two, three or five residues divisible by the square. -/
def H3 : Prop :=
  ∀ n : ℕ, 1000 < n →
    (∀ j : ℕ, 5^j % (4*n^2) < n^2) →
    ∀ (q : ℕ) (e : ℕ → ℕ), q = 2 ∨ q = 3 ∨ q = 5 →
      n^2 ∣ ∑ i ∈ range q, 5^(e i) →
      q = 5 ∧ n % 2 = 1 ∧ (∑ i ∈ range q, 5^(e i) % (4*n^2)) = n^2

/-- Escape from the first quarter for the remaining bases. -/
def H4 : Prop :=
  ∀ n : ℕ, 1000 < n →
    let D := 4*n^2
    (∀ U V a b : ℕ, U ∣ D → V ∣ D → D ∣ U*V →
      5^a ≡ 1 [MOD U] → 5^b ≡ 1 [MOD V] →
      5^a % D ≠ 1 → 5^b % D ≠ 1 →
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 5^(a+b) % D = 1 + U*x + V*y) →
    (∀ (q : ℕ) (e : ℕ → ℕ), q = 2 ∨ q = 3 ∨ q = 5 →
      n^2 ∣ ∑ i ∈ range q, 5^(e i) →
      q = 5 ∧ n % 2 = 1 ∧ (∑ i ∈ range q, 5^(e i) % D) = n^2) →
    ∃ j : ℕ, n^2 ≤ 5^j % D

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_501888_R1.H2 := by
  intro small overlap short escape N n a hN hn ha eq
  have orbit := small N n a hN hn ha eq
  obtain ⟨j,hj⟩ := escape n hn (overlap n hn orbit) (short n hn orbit)
  exact (not_le_of_gt (orbit j)) hj

end OMA.R_mo_501888_R1_H2_R3
