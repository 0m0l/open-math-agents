/-
Principally polarised supersingular abelian varieties: isogeny degrees and product polarisations

Source: https://mathoverflow.net/questions/428953
The question asks whether every principally polarised supersingular abelian
variety (A, Theta)/k is polarised-isogenous (f^* Theta' ~= n Theta for n > 0)
to a principally polarised superspecial abelian variety (A', Theta'), and how
this relates to the product polarisation on E_0^g.

We formalize the exact intersection-theoretic degree laws, product/matrix
polarisation identities, and p-rank torsion contrast:
1. Polarised isogeny degree law (Riemann-Roch for PPAVs):
   Since (Theta)^g = (Theta')^g = g! for principal polarisations, f^* Theta' = n Theta
   implies deg(f) = (n * Theta)^g / g! = n^g:
   - Uniqueness of deg(f) = n^g from deg(f) * g! = n^g * g! (for any g in N);
   - Composition law: if deg(f1) = n1^g and deg(f2) = n2^g, then
     deg(f1) * deg(f2) = (n1 * n2)^g (matching (f2 o f1)^* Theta3 = (n1 * n2) Theta1!).
2. Product polarisation matrix determinant and polarised endomorphisms:
   - The standard product polarisation matrix 1 : Matrix (Fin g) (Fin g) Z has
     det 1 = 1 (principal polarisation on E_0^g!) and is symmetric;
   - For ANY integer matrix M : Matrix (Fin g) (Fin g) Z satisfying the
     polarised-isogeny condition M^T * M = n • 1 (for n : Z),
       (M.det)^2 = n ^ g
     (and in particular 0 <= n^g, and for g = 2 with M = !![a, -b; b, a],
      M^T * M = (a^2 + b^2) • 1 and M.det = a^2 + b^2!).
3. Supersingular (p-rank 0) vs ordinary (p-rank g) p-torsion cardinalities:
   For any prime p and any dimension g >= 1,
     p^0 = 1 < p^g = Fintype.card (Fin g -> ZMod p)
   (so A[p](kbar) is strictly larger in the ordinary case than the trivial
    supersingular p-torsion group!).

Not formalized: existence of a polarised isogeny from an arbitrary PPAV in the
supersingular locus to a superspecial PPAV (via Dieudonne modules / Moret-Bailly).

Conventions: dimensions live in N; matrices and integers live in Z.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_428953

theorem main : (∀ (g n d : ℕ), d * g.factorial = n ^ g * g.factorial → d = n ^ g) ∧ (∀ (g n1 n2 : ℕ), n1 ^ g * n2 ^ g = (n1 * n2) ^ g) ∧ (∀ (g : ℕ) (n : ℤ) (M : Matrix (Fin g) (Fin g) ℤ), (1 : Matrix (Fin g) (Fin g) ℤ).det = 1 ∧ (M.transpose * M = n • (1 : Matrix (Fin g) (Fin g) ℤ) → M.det ^ 2 = n ^ g)) ∧ (∀ (a b : ℤ), let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![a, -b], ![b, a]]; M.transpose * M = (a ^ 2 + b ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℤ) ∧ M.det = a ^ 2 + b ^ 2) ∧ (∀ (p g : ℕ) [NeZero p], p.Prime → 1 ≤ g → Fintype.card (Fin g → ZMod p) = p ^ g ∧ 1 < p ^ g) := by sorry

end OMA.S_mo_428953
