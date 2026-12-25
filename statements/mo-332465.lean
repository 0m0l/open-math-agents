import Mathlib

/-!
# Finite Field Square Roots in `F_{p^2}` and Frobenius Conjugacy of Quadratic Roots

Source: https://mathoverflow.net/questions/332465 (question body and comments
noting that supersingular `j`-invariants lie in `F_{p^2}`, giving quadratic
factors over `F_p`, and that square roots of elements of `F_p` may lie in `F_p`
or strictly in `F_{p^2}`).

This statement formalizes three exact finite-field theorems:
1. For every prime `p`, `Nat.card (GaloisField p 2) = p ^ 2`, every element
   `j : GaloisField p 2` satisfies `j ^ (p ^ 2) = j`, and the Frobenius map
   `j ↦ j ^ p` is an involution (`(j ^ p) ^ p = j`) fixing the prime subfield `ZMod p`.
2. For every prime `p` and every element `a : ZMod p`, `a` has a square root in
   `GaloisField p 2` (`∃ r : GaloisField p 2, r ^ 2 = (a : GaloisField p 2)`).
3. If `j : GaloisField p 2` is a root of a quadratic polynomial `X^2 + b*X + c`
   with coefficients `b, c : ZMod p`, then its Frobenius conjugate `j ^ p` is
   also a root of the same quadratic polynomial, and if `j ^ p ≠ j` then
   `j + j ^ p = -(b : GaloisField p 2)` and `j * j ^ p = (c : GaloisField p 2)`.

What is not formalized: Deuring's theorem that supersingular `j`-invariants lie
in `F_{p^2}` or reduction of CM elliptic curves.

Credit: @yhay81
-/

namespace OMA.S_mo_332465

theorem main : (∀ (p : ℕ) [Fact p.Prime], Nat.card (GaloisField p 2) = p ^ 2 ∧ (∀ j : GaloisField p 2, j ^ (p ^ 2) = j ∧ (j ^ p) ^ p = j) ∧ (∀ a : ZMod p, (algebraMap (ZMod p) (GaloisField p 2) a) ^ p = algebraMap (ZMod p) (GaloisField p 2) a)) ∧ (∀ (p : ℕ) [Fact p.Prime] (a : ZMod p), ∃ r : GaloisField p 2, r ^ 2 = algebraMap (ZMod p) (GaloisField p 2) a) ∧ (∀ (p : ℕ) [Fact p.Prime] (b c : ZMod p) (j : GaloisField p 2), j ^ 2 + algebraMap (ZMod p) (GaloisField p 2) b * j + algebraMap (ZMod p) (GaloisField p 2) c = 0 → (j ^ p) ^ 2 + algebraMap (ZMod p) (GaloisField p 2) b * (j ^ p) + algebraMap (ZMod p) (GaloisField p 2) c = 0 ∧ (j ^ p ≠ j → j + j ^ p = -algebraMap (ZMod p) (GaloisField p 2) b ∧ j * j ^ p = algebraMap (ZMod p) (GaloisField p 2) c)) := by sorry

end OMA.S_mo_332465
