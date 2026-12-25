/-
Relative Gromov-Witten moduli Mbar_{0,(d_1,...,d_k;d)}(P^1, 0 union infty)_~

Source: https://mathoverflow.net/questions/423321
In Graber-Vakil (arXiv:math/0309227), for k, d >= 2 and a partition
d = d_1 + ... + d_k into positive integers, the relative moduli space
Mbar_{0,(d_1,...,d_k;d)}(P^1, 0 union infty)_~ parametrizes genus-0 degree-d
covers of P^1 with ramification profile (d_1,...,d_k) over 0 and (d) over infty
modulo the C^* target action. It is a smooth orbifold of dimension k - 2, with
generic member given by the polynomial prod_{i=1}^k (z - z_i)^{d_i}.

We formalize the exact Riemann-Hurwitz ramification count, moduli dimension,
and generic polynomial cover properties:
1. Riemann-Hurwitz ramification formula for profile (d_1, ..., d_k; d):
   Given k >= 1, positive multiplicities d_i >= 1 summing to d = sum_i d_i:
   - Total ramification over 0 is sum_i (d_i - 1) = d - k;
   - Together with total ramification d - 1 over infty and r simple branch points,
     the Riemann-Hurwitz Euler formula gives
       -2 * d + (d - k) + (d - 1) + r = r - k - 1,
     so genus g = 0 (i.e. 2g - 2 = -2) holds IFF r = k - 1!
2. Moduli dimension after quotienting by the target C^* action:
   With k >= 2, subtracting 1 (the C^* target scaling) from the r = k - 1
   simple branch points (or subtracting 2 for affine maps z |-> a z + b from k
   marked roots z_1, ..., z_k) yields exact complex dimension
     dim = r - 1 = k - 2!
   (In particular dim = 0 for k = 2, dim = 1 for k = 3.)
3. Generic relative cover polynomial f(X) = prod_{i=1}^k (X - C z_i)^{d_i}:
   Over ANY field K, for any k : N, pairwise distinct roots z : Fin k -> K, and
   ramification orders mult : Fin k -> N:
   - f is monic;
   - f.natDegree = sum_i mult i = d (exact degree d!);
   - for every i : Fin k, f.rootMultiplicity (z i) = mult i (exact ramification
     order mult i over 0 at each marked point z i!).

Not formalized: intersection numbers of psi-classes on the Artin stack T_~ of
expanded degenerations of P^1 (Graber-Vakil).

Conventions: fields live in Type; cover polynomials live in Polynomial K.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_423321

/-- Generic genus-0 polynomial cover prod_{i=1}^k (X - C z_i)^{mult i} over K. -/
noncomputable def coverPoly {K : Type} [Field K] (k : ℕ) (z : Fin k → K) (mult : Fin k → ℕ) :
    Polynomial K :=
  ∏ i : Fin k, (Polynomial.X - Polynomial.C (z i)) ^ mult i

theorem main : (∀ (k : ℕ) (mult : Fin k → ℕ), (∀ i : Fin k, 1 ≤ mult i) → let d : ℕ := ∑ i : Fin k, mult i; (∑ i : Fin k, ((mult i : ℤ) - 1)) = (d : ℤ) - (k : ℤ) ∧ (∀ r : ℤ, -2 * (d : ℤ) + ((d : ℤ) - (k : ℤ)) + ((d : ℤ) - 1) + r = r - (k : ℤ) - 1) ∧ (∀ r : ℤ, -2 * (d : ℤ) + ((d : ℤ) - (k : ℤ)) + ((d : ℤ) - 1) + r = -2 ↔ r = (k : ℤ) - 1)) ∧ (∀ k : ℕ, 2 ≤ k → ((k : ℤ) - 1) - 1 = (k : ℤ) - 2 ∧ (k : ℤ) - 2 ≥ 0) ∧ (∀ (K : Type) [Field K] (k : ℕ) (z : Fin k → K) (mult : Fin k → ℕ), Function.Injective z → (coverPoly k z mult).Monic ∧ (coverPoly k z mult).natDegree = ∑ i : Fin k, mult i ∧ ∀ i : Fin k, (coverPoly k z mult).rootMultiplicity (z i) = mult i) := by sorry

end OMA.S_mo_423321
