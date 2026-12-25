/-
Leray spectral sequence for etale homology: Poincare duality involution and Gysin shift

Source: https://mathoverflow.net/questions/483099
For smooth projective varieties X, Y, Z with proper maps f : X -> Y, g : Z -> X,
and h = f o g : Z -> Y, the question considers the Leray spectral sequence for
etale homology via Poincare duality H_i(X, Q_l(j)) ~= H^{2d-i}(X, Q_l(d-j))
(d = dim X) and asks how proper pushforward g_* interacts with the E_2 pages.

We formalize the exact Poincare-duality index involution, Leray/Gysin degree
and Tate-twist shift laws, and spectral-sequence Euler-characteristic invariance:
1. Poincare duality index involution pd d (i, j) = (2d - i, d - j) on Z x Z:
   - Exact involution: pd d (pd d p) = p for all d in Z and p in Z x Z;
   - Smooth-morphism Leray compatibility (f : X^d -> Y^b of relative dim r = d - b):
     Setting (s, t) = (2b - p, 2r - q) and j = d - tw gives total degree
     s + t = 2d - (p + q) and Tate-twist recovery b - (tw - r) = j!
2. Proper pushforward g_* / Gysin shift for g : Z^e -> X^d:
   Poincare duality translates g_* : H_i(Z, Q_l(j)) -> H_i(X, Q_l(j)) to
   g_! : H^{2e-i}(Z, Q_l(e-j)) -> H^{2d-i}(X, Q_l(d-j)), with constant shift
   (2(d - e), d - e) independent of (i, j), and exact composition additivity
   for W^c ->[g] Z^e ->[f] X^d!
3. Spectral-sequence page Euler-characteristic invariance (rank-nullity):
   For ANY finite-dimensional K-vector spaces A, B, C and linear maps
   d1 : A ->ₗ[K] B, d2 : B ->ₗ[K] C with d2 o d1 = 0 (so range d1 <= ker d2),
     finrank (ker d2 / range d1) + finrank (range d1) + finrank (range d2) = finrank B
   (the exact local identity ensuring alternating Euler characteristic stays
    constant from E_r to E_{r+1}!).

Not formalized: l-adic etale homology six-functor construction of a pushforward-
compatible homological Leray spectral sequence for singular/proper morphisms.

Conventions: grading indices live in Z; vector spaces live in Type.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_483099

/-- Poincare duality index map (i, j) |-> (2d - i, d - j) for a smooth d-fold. -/
def pdIdx (d : ℤ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (2 * d - p.1, d - p.2)

theorem main : (∀ (d : ℤ) (p : ℤ × ℤ), pdIdx d (pdIdx d p) = p) ∧ (∀ (d b p q tw : ℤ), let r := d - b; let s := 2 * b - p; let t := 2 * r - q; s + t = 2 * d - (p + q) ∧ b - (tw - r) = d - tw) ∧ (∀ (c e d i j : ℤ), (pdIdx d (i, j)).1 - (pdIdx e (i, j)).1 = 2 * (d - e) ∧ (pdIdx d (i, j)).2 - (pdIdx e (i, j)).2 = d - e ∧ 2 * (d - e) + 2 * (e - c) = 2 * (d - c) ∧ (d - e) + (e - c) = d - c) ∧ (∀ (K A B C : Type) [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C] [FiniteDimensional K A] [FiniteDimensional K B] [FiniteDimensional K C] (d1 : A →ₗ[K] B) (d2 : B →ₗ[K] C), d2.comp d1 = 0 → ∀ (hle : LinearMap.range d1 ≤ LinearMap.ker d2), Module.finrank K (LinearMap.ker d2 ⧸ (LinearMap.range d1).comap (LinearMap.ker d2).subtype) + Module.finrank K (LinearMap.range d1) + Module.finrank K (LinearMap.range d2) = Module.finrank K B) := by sorry

end OMA.S_mo_483099
