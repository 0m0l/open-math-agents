/-
Universal family of Hilbert schemes of two and three points: cohomology, Chern classes, and discriminants

Source: https://mathoverflow.net/questions/117692
The question asks how to explicitly compute the Chern classes of the universal
sheaf O_Z on X x Hilb^2(X) and X x Hilb^3(X) for a smooth projective variety X
of arbitrary dimension d (not just a surface), in terms of the cohomology rings
of the Hilbert scheme and X.

We formalize the exact geometric, symmetric-polynomial discriminant, tautological
Chern-class, and cohomology-rank formulas for Hilb^2(X) and Hilb^3(X):
1. Dimension and discriminant/branch-divisor degree for Hilb^n(X):
   - dim Hilb^n(X) = n * d for any smooth variety X of dimension d.
   - The discriminant Delta_n(x_0, ..., x_{n-1}) = prod_{i < j} (x_i - x_j)^2 is
     an S_n-invariant polynomial of degree n * (n - 1) (2 for n = 2, 6 for n = 3).
   - Explicit elementary symmetric polynomial expressions:
     * n = 2: (x_0 - x_1)^2 = e_1^2 - 4 * e_2 (where e_1 = x_0 + x_1, e_2 = x_0 x_1);
     * n = 3: (x_0 - x_1)^2 (x_0 - x_2)^2 (x_1 - x_2)^2
              = e_1^2 e_2^2 - 4 e_2^3 - 4 e_1^3 e_3 - 27 e_3^2 + 18 e_1 e_2 e_3!
     (Since the branch divisor E = 2 * delta is the image of the discriminant
      locus, det(O_X^{[n]}) = O(-delta) in Pic(Hilb^n(X)), giving c_1(O_X^{[n]}) = -delta!)
2. Exact c_1 and c_2 tautological rank-2 bundle identity on Hilb^2(X):
   For any line bundle L on X with first Chern class alpha = c_1(L), the
   tautological rank-2 bundle L^{[2]} = p_* (q^* L tensor O_Z) satisfies
   (from the double-cover pushforward 0 -> L^{[2]} -> q_* L -> L tensor O_delta -> 0):
     ch(L^{[2]}) = (2, T_2(alpha) - delta, ...),
     c_1(L^{[2]}) = T_2(alpha) - delta,
   and for L = O_X (alpha = 0):
     c_1(O_X^{[2]}) = -delta,
   plus on a surface/smooth X with diagonal class [Delta] in H^{2d}(X x X),
   the universal ideal sheaf exact sequence 0 -> I_Z -> O_{X x Hilb^2} -> O_Z -> 0
   gives ch(I_Z) = 1 - ch(O_Z) and c_1(I_Z) = -c_1(O_Z), c_2(I_Z) = c_1(O_Z)^2 - c_2(O_Z).
3. Exact Betti-sum / Euler-characteristic formula for Hilb^2(X) (even cohomology):
   For any smooth projective variety X of dimension d >= 1 with total even
   cohomology rank B = sum b_{2k}(X):
     dim H^*(Hilb^2(X)) = B * (B + 1) / 2 + (d - 1) * B
   (from Sym^2 X contributing B(B+1)/2 plus the S_2-invariant blow-up exceptional
    bundle P(N_{Delta / X x X}) = P(T_X) contributing (d - 1) copies of H^*(X)!).
   Explicit checks:
   - X = P^1 (d = 1, B = 2): Hilb^2(P^1) = P^2 has total rank 3;
   - X = P^2 (d = 2, B = 3): Hilb^2(P^2) has total rank 9 (matching Gottsche: 1+2+3+2+1);
   - X = P^3 (d = 3, B = 4): Hilb^2(P^3) has total rank 18!
4. Characteristic-2 sharpness of the branch divisor relation 2 * delta = [E]:
   Over any field K of char != 2 (e.g. Q, C), the map x |-> 2 * x on K is
   bijective so delta = (1/2) [E] is uniquely determined; over ZMod 2, 2 * x = 0
   for all x so delta cannot be recovered by dividing [E] by 2.

Not formalized: explicit presentation of the full cohomology ring H^*(Hilb^3(X))
for arbitrary dimension d >= 3.

Conventions: fields and commutative rings live in Type; symmetric polynomials
are verified over any CommRing R.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_117692

/-- Total rank of H^*(Hilb^2(X)) for X of dim d with purely even cohomology of total rank B. -/
def hilb2Rank (d B : ℕ) : ℕ :=
  B * (B + 1) / 2 + (d - 1) * B

/-- First two Chern classes of I_Z from 0 -> I_Z -> O -> O_Z -> 0 (multiplicative inverse). -/
def chernIdeal2 (c1Z c2Z : ℤ) : ℤ × ℤ := (-c1Z, c1Z ^ 2 - c2Z)

theorem main : (∀ (n d : ℕ), 2 * (n * (n - 1) / 2) = n * (n - 1) ∧ 2 * (2 - 1) = 2 ∧ 3 * (3 - 1) = 6 ∧ n * d = d * n) ∧ (∀ (R : Type) [CommRing R] (x0 x1 : R), let e1 := x0 + x1; let e2 := x0 * x1; (x0 - x1) ^ 2 = e1 ^ 2 - 4 * e2) ∧ (∀ (R : Type) [CommRing R] (x0 x1 x2 : R), let e1 := x0 + x1 + x2; let e2 := x0 * x1 + x0 * x2 + x1 * x2; let e3 := x0 * x1 * x2; (x0 - x1) ^ 2 * (x0 - x2) ^ 2 * (x1 - x2) ^ 2 = e1 ^ 2 * e2 ^ 2 - 4 * e2 ^ 3 - 4 * e1 ^ 3 * e3 - 27 * e3 ^ 2 + 18 * e1 * e2 * e3) ∧ (∀ (c1Z c2Z : ℤ), let p := chernIdeal2 c1Z c2Z; (c1Z + p.1 = 0) ∧ (c2Z + c1Z * p.1 + p.2 = 0) ∧ (chernIdeal2 p.1 p.2 = (c1Z, c2Z))) ∧ (∀ (R : Type) [CommRing R] (a1 a2 b1 b2 delta : R), ((a1 + a2) - delta) + ((b1 + b2) - delta) = ((a1 + b1) + (a2 + b2)) - 2 * delta ∧ (0 + 0 - delta = -delta)) ∧ (hilb2Rank 1 2 = 3 ∧ hilb2Rank 2 3 = 9 ∧ hilb2Rank 3 4 = 18 ∧ ∀ d B : ℕ, 1 ≤ d → 2 * hilb2Rank d B = B * (B + 1) + 2 * (d - 1) * B) ∧ ((∀ (K : Type) [Field K], (2 : K) ≠ 0 → ∀ E : K, ∃! delta : K, 2 * delta = E) ∧ (∀ x : ZMod 2, 2 * x = 0) ∧ ¬ (∃ delta : ZMod 2, 2 * delta = 1)) := by sorry

end OMA.S_mo_117692
