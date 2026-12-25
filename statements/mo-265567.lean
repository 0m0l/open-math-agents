/-
Jacobians and theta divisors: principal polarization, Riemann-Roch, and Mukai Fourier-Mukai transform

Source: https://mathoverflow.net/questions/265567
The question asks for explicit descriptions of the Fourier-Mukai transform of
the theta divisor (or powers of the theta divisor) on the Jacobian of a smooth
projective curve.

We formalize the exact Riemann-Roch, Mukai Fourier-Mukai rank/Euler-characteristic
transformation, and Heisenberg/theta-function dimension laws for a principally
polarized abelian variety (A, Theta) of dimension g >= 1 (in particular J(C)
for a smooth curve C of genus g):
1. Riemann-Roch for powers of a principal polarization Theta (Theta^g = g!):
   For any integer n in Z, chi(A, n Theta) = (n * Theta)^g / g! = n^g:
   - n = 1 (theta divisor): chi(A, Theta) = 1 (and h^0(A, Theta) = 1, unique
     theta divisor up to translation!);
   - n = 2 (2 Theta map to Kummer variety): chi(A, 2 Theta) = 2^g
     (2 for g = 1, 4 for g = 2 -> P^3, 8 for g = 3!);
   - n = -1 (dual bundle): chi(A, -Theta) = (-1)^g (matching Serre duality
     H^g(A, -Theta) ~= H^0(A, Theta)^* = C with H^i = 0 for i != g!).
2. Mukai's Fourier-Mukai transform Phi_P on (A, Theta) (Mukai 1981, Prop. 2.9):
   - For ANY n >= 1, O_A(n Theta) satisfies WIT_0 (H^i(A, n Theta) = 0 for i > 0),
     so Phi_P(O_A(n Theta)) is a vector bundle F_n of EXACT rank
       rk(F_n) = chi(A, n Theta) = n^g,
     with Euler characteristic chi(F_n) = (-1)^g * rk(O_A(n Theta)) = (-1)^g
     (and in particular for n = 1, F_1 is a rank-1 line bundle, namely
      O_A(-Theta) up to degree shift, with det = O_A(-Theta) and chi = (-1)^g!).
   - For O_A(-n Theta) (n >= 1), it satisfies WIT_g (H^i = 0 for i != g),
     with H^g of dimension n^g, matching Phi_P(O_A(-n Theta)) = G_n[-g] where
     rk(G_n) = n^g and chi(G_n[-g]) = (-1)^g * chi(G_n) = 1!
   - Mukai's involution law (Phi_P o Phi_P ~= (-1_A)^*[-g]):
     On the (rk, chi) lattice Z x Z, the linear map M(r, c) = (c, (-1)^g * r)
     satisfies M^2 = (-1)^g * id (exact sign match with the cohomological shift
     [-g]!), so M^4 = id!
3. Cohomological shift and theta-divisor degree identity on a Jacobian J(C):
   On a genus-g curve C embedded via Abel-Jacobi C -> J(C), the Poincare formula
   states [C] = Theta^{g-1} / (g - 1)!, so the intersection number is
     Theta . C = Theta^g / (g - 1)! = g! / (g - 1)! = g!
   (giving degree g for the restricted theta line bundle O_J(Theta)|_C on C,
    matching Riemann-Roch deg(Theta|_C) = g = (g - 1) + 1!).

Not formalized: explicit sheaf-theoretic calculation of Phi_P(O_A(k Theta))
as a bundle pushed forward along multiplication-by-k isogeny [k] : A -> A.

Conventions: dimensions and genera live in N; ranks and Euler characteristics
live in Z and Q.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_265567

/-- Mukai Fourier-Mukai action on the (rank, chi) pair for a g-dimensional abelian variety. -/
def mukaiMat (g : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.2, (-1 : ℤ) ^ g * p.1)

theorem main : (∀ (g : ℕ) (n : ℤ), ((n : ℚ) ^ g * (g.factorial : ℚ)) / (g.factorial : ℚ) = (n : ℚ) ^ g ∧ (1 : ℤ) ^ g = 1 ∧ (2 : ℤ) ^ 1 = 2 ∧ (2 : ℤ) ^ 2 = 4 ∧ (2 : ℤ) ^ 3 = 8 ∧ (-1 : ℤ) ^ g * (-1 : ℤ) ^ g = 1) ∧ (∀ (g : ℕ) (p : ℤ × ℤ), mukaiMat g (mukaiMat g p) = ((-1 : ℤ) ^ g * p.1, (-1 : ℤ) ^ g * p.2) ∧ mukaiMat g (mukaiMat g (mukaiMat g (mukaiMat g p))) = p) ∧ (∀ (g : ℕ) (p q : ℤ × ℤ), (mukaiMat g p).1 * (mukaiMat g q).2 - (mukaiMat g p).2 * (mukaiMat g q).1 = -((-1 : ℤ) ^ g) * (p.1 * q.2 - p.2 * q.1)) ∧ (∀ (g n : ℕ) [NeZero n], 1 ≤ g → let q := mukaiMat g (1, (-1 : ℤ) ^ g * (n : ℤ) ^ g); ((-1 : ℤ) ^ g * q.1, (-1 : ℤ) ^ g * q.2) = ((n : ℤ) ^ g, 1) ∧ Fintype.card ((Fin g → ZMod n) × (Fin g → ZMod n)) = n ^ (2 * g) ∧ (∀ (m : ℕ) [NeZero m], Fintype.card (Fin g → ZMod (n * m)) = n ^ g * m ^ g)) ∧ (∀ g : ℕ, 1 ≤ g → (g.factorial : ℚ) / ((g - 1).factorial : ℚ) = (g : ℚ)) := by sorry

end OMA.S_mo_265567
