/-
Exact sequence of fundamental groups for a general fiber (SGA I, Exp. X)

Source: https://mathoverflow.net/questions/161925
Let f : X -> Y be a morphism of complex algebraic varieties with general
fiber F = f^{-1}(y). The question asks when the sequence
  pi_1(F) -> pi_1(X) -> pi_1(Y)
is exact at pi_1(X) for normal varieties X and Y, especially when f is a
good quotient by a reductive algebraic group. The comment (score 0) points
to SGA I, Expose X (for proper separable morphisms, where no smoothness
hypothesis is required).

We formalize the exact group-theoretic, Galois/Stein, and quotient-example core:
1. Group-theoretic exactness & First Isomorphism Theorem:
   For any group homomorphisms i : G_F ->* G_X and p : G_X ->* G_Y:
   - Exactness at G_X (i.range = p.ker) implies p.comp i = 1 and makes
     i.range a normal subgroup of G_X.
   - If moreover p is surjective (connected geometric fibers, SGA I Exp X),
     then G_X / i.range ~=* G_Y (and G_X / p.ker ~=* G_Y).
2. Connected-fibers criterion for surjectivity of p (finite étale factorization):
   If a finite étale cover Y' -> Y of degree d >= 1 pulls back to a connected
   cover of X via f and every geometric fiber of f is connected, the degree
   d satisfies d = 1 (represented as any subgroup H <= G_Y with p.range <= H
   and [G_Y : H] = 1 forces H = top).
3. Failure of exactness for multiple fibers (why reduced/separable fibers matter):
   For every m >= 2, the multiplication-by-m map Z ->+ Z (modeling
   pi_1(F_red) -> ker(pi_1(X) -> pi_1(Y)) around a multiplicity-m fiber) has
   image strictly contained in Z, with nontrivial quotient Z / m Z ~=+ ZMod m!
4. Good-quotient and finite-quotient examples:
   - G_m acting on C^2 \ {0} -> P^1 (general fiber C^*, pi_1(C^*) = Z,
     pi_1(C^2 \ {0}) = 1, pi_1(P^1) = 1): Z -> 1 -> 1 is exact at 1 and surjective.
   - Z/2 acting on S^1 by z |-> -z (disconnected fiber of size 2, pi_1(F) = 1):
     1 -> Z ->[x2] Z is exact at the middle Z ONLY for ker, NOT surjective
     onto pi_1(S^1/(Z/2)) = Z (cokernel Z/2 != 1).
   - Finite-quotient singularity A^2 -> A^2/(Z/2) on the punctured locus
     (pi_1(A^2 \ {0}) = 1 -> pi_1((A^2\{0})/(Z/2)) = Z/2): NOT surjective,
     whereas on the full contractible quotient A^2/(Z/2) (pi_1 = 1) the
     sequence 1 -> 1 -> 1 IS exact!
5. Lens-space / Hopf bundle exactness:
   For every m >= 1, the sequence Z ->[x m] Z -> ZMod m -> 0 is exact at both
   Z and ZMod m, with Z / (m Z) ~=+ ZMod m.

Not formalized: scheme-theoretic definition of the étale fundamental group
pi_1^{et} or SGA I Expose X specialization theorem.

Conventions: groups live in Type; additive cyclic quotients use ZMod m.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_161925

/-- Multiplication-by-m additive homomorphism Z ->+ Z. -/
def mulBy (m : ℕ) : ℤ →+ ℤ where
  toFun n := (m : ℤ) * n
  map_zero' := by ring
  map_add' a b := by ring

theorem main : (∀ (GF GX GY : Type) [Group GF] [Group GX] [Group GY] (i : GF →* GX) (p : GX →* GY), i.range = p.ker → (∀ g : GF, p (i g) = 1) ∧ i.range.Normal ∧ (Function.Surjective p → Nonempty (GX ⧸ p.ker ≃* GY))) ∧ (∀ (GX GY : Type) [Group GX] [Group GY] (p : GX →* GY) (H : Subgroup GY), p.range ≤ H → H.index = 1 → H = ⊤) ∧ (∀ m : ℕ, 2 ≤ m → (mulBy m).range ≠ ⊤ ∧ Nonempty ((ℤ ⧸ (mulBy m).range) ≃+ ZMod m) ∧ ¬ Function.Surjective (mulBy m) ∧ ¬ Subsingleton (ZMod m)) ∧ (∀ (m : ℕ), 1 ≤ m → (mulBy m).range = (Int.castAddHom (ZMod m)).ker ∧ Function.Surjective (Int.castAddHom (ZMod m)) ∧ Nonempty ((ℤ ⧸ (mulBy m).range) ≃+ ZMod m)) ∧ (∀ (i : ℤ →+ Unit) (p : Unit →+ Unit), i.range = p.ker ∧ Function.Surjective p) ∧ (∀ (i : Unit →+ ℤ) (p : ℤ →+ ℤ), p = mulBy 2 → i.range ≠ p.ker ∨ ¬ Function.Surjective p) ∧ (∀ (p : Unit →+ ZMod 2), ¬ Function.Surjective p) := by sorry

end OMA.S_mo_161925
