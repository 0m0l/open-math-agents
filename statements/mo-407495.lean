/-
Crepant resolution of X/G vs (T_p X)/G_p: Gorenstein SL_n criterion, Reid age, and isolated fixed point

Source: https://mathoverflow.net/questions/407495
For a smooth proper complex variety X with an action of a finite abelian group G
having a unique point p with nontrivial stabilizer G_p = G and Gorenstein CY
quotient X/G, the question asks whether a crepant resolution of (T_p X)/G_p
implies one of X/G (a comment notes existence as an algebraic space, not
necessarily as a scheme).

We formalize the exact group-theoretic, determinant/Gorenstein, and Reid-age
arithmetic underlying quotient singularities C^n / G and isolated fixed points:
1. Gorenstein SL_n condition and conjugation invariance:
   - SL_n(C) = {M : Matrix (Fin n) (Fin n) C | M.det = 1} is closed under
     multiplication, identity, and conjugation by any invertible matrix P
     (showing the trivial-canonical-bundle condition is coordinate-independent!).
2. Reid age integrality criterion for diagonal cyclic actions of order r >= 1:
   If zeta in C is a primitive r-th root of unity and a : Fin n -> N satisfies
   diag(zeta^{a_j}) in SL_n(C) (i.e. prod_j zeta^{a_j} = 1), then r divides
   sum_j a_j (so Reid's age = (sum_j a_j) / r is a natural number!).
3. A_{r-1} junior elements in SL_2(C) and non-Gorenstein sharpness:
   - For every r >= 2 and k with 1 <= k < r, the diagonal matrix
     diag(zeta^k, zeta^{r-k}) has determinant 1 and age (k + (r - k)) / r = 1
     (giving exact count r - 1 of junior elements matching the r - 1 exceptional
      curves in the minimal crepant resolution of C^2 / Z_r!);
   - Non-Gorenstein sharpness: diag(I, I) has determinant -1 != 1 (so C^2 / <(1/4)(1,1)>
     is NOT in SL_2(C) and has non-integer age 1/2!).
4. Isolated fixed-point stabilizer / free-locus orbit cardinality:
   If a finite group G acts on a type X with a point p such that G fixes p and
   every x != p has trivial stabilizer (g • x = x -> g = 1), then:
   - stabilizer of p is ⊤ (all of G);
   - for every x != p, stabilizer of x is ⊥ and |orbit(x)| = |G| (exact free locus!).

Not formalized: existence of a crepant resolution of X/G in the category of
algebraic spaces (via gluing the local crepant resolution of (T_p X)/G).

Conventions: groups and spaces live in Type; matrices act on C.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_407495

theorem main : (∀ (n : ℕ) (M N : Matrix (Fin n) (Fin n) ℂ) (P : (Matrix (Fin n) (Fin n) ℂ)ˣ), (1 : Matrix (Fin n) (Fin n) ℂ).det = 1 ∧ (M.det = 1 → N.det = 1 → (M * N).det = 1) ∧ (M.det = 1 → (P.1 * M * (P⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ).1).det = 1)) ∧ (∀ (n r : ℕ) (ζ : ℂ) (a : Fin n → ℕ), IsPrimitiveRoot ζ r → (Matrix.diagonal (fun j : Fin n => ζ ^ a j)).det = 1 → r ∣ ∑ j : Fin n, a j) ∧ (∀ (r k : ℕ) (ζ : ℂ), 2 ≤ r → 1 ≤ k → k < r → IsPrimitiveRoot ζ r → (Matrix.diagonal ![ζ ^ k, ζ ^ (r - k)]).det = 1 ∧ (k + (r - k)) / r = 1) ∧ ((Matrix.diagonal ![Complex.I, Complex.I]).det ≠ 1) ∧ (∀ (G X : Type) [Group G] [Fintype G] [MulAction G X] (p : X), (∀ g : G, g • p = p) → (∀ x : X, x ≠ p → ∀ g : G, g • x = x → g = 1) → MulAction.stabilizer G p = ⊤ ∧ (∀ x : X, x ≠ p → MulAction.stabilizer G x = ⊥ ∧ Nat.card (MulAction.orbit G x) = Fintype.card G)) := by sorry

end OMA.S_mo_407495
