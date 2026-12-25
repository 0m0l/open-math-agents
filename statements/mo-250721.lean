/-
Chern class inequalities for minimal 3-folds of general type (Miyaoka vs a c_1^2 - c_2)

Source: https://mathoverflow.net/questions/250721
Let X be a minimal 3-fold of general type. By Miyaoka's theorem, the 1-cycle
class 3 c_2(X) - c_1(X)^2 is pseudo-effective. The question asks whether
35 c_1(X)^2 - c_2(X) (or more generally a c_1(X)^2 - c_2(X) for some fixed a)
is pseudo-effective.

We formalize the exact Hirzebruch-Riemann-Roch, Miyaoka, Bogomolov-Miyaoka-Yau,
and minimal-product (S x C) Chern-class identities:
1. Hirzebruch-Riemann-Roch and Miyaoka pairing on a minimal 3-fold X:
   Since c_1(X) = -K_X and c_1(X) c_2(X) = 24 chi(O_X), we have
   K_X c_2(X) = -24 chi(O_X). Pairing the pseudo-effective class 3 c_2 - c_1^2
   with nef K_X yields K_X^3 <= 3 K_X c_2 = -72 chi(O_X), so whenever
   K_X^3 > 0 (X of general type!), we get K_X c_2 > 0 and chi(O_X) < 0!
2. Necessary numerical condition for a c_1(X)^2 - c_2(X) to be pseudo-effective:
   Pairing a c_1(X)^2 - c_2(X) with nef K_X yields K_X c_2 <= a K_X^3.
   Combined with Miyaoka's bound K_X^3 <= 3 K_X c_2, any valid constant a
   must satisfy a >= 1/3 (indeed, K_X^3 <= 3 K_X c_2 <= 3 a K_X^3 forces 1 <= 3 a!).
3. Exact product 3-fold test X = S x C (S minimal surface of general type,
   C smooth curve of genus g >= 2, K_C = 2g - 2 > 0):
   From c(S x C) = (1 - K_S + c_2(S))(1 - K_C) and K_X = K_S + K_C (with K_C^2 = 0):
   - K_X^3 = 3 * (2g - 2) * K_S^2;
   - K_X . c_2(X) = (2g - 2) * (c_2(S) + K_S^2);
   - Miyaoka pairing: K_X . (3 c_2(X) - c_1(X)^2) = 3 * (2g - 2) * c_2(S) >= 0;
   - Target pairing: K_X . (a c_1(X)^2 - c_2(X)) = (2g - 2) * ((3 a - 1) * K_S^2 - c_2(S))!
4. Uniform positivity of (35 c_1^2 - c_2) . K_X on ALL products S x C:
   By Noether's surface inequality (K_S^2 >= 2 chi(O_S) - 6) and Noether's
   formula (K_S^2 + c_2(S) = 12 chi(O_S)) with K_S^2 >= 1 and chi(O_S) >= 1:
   - c_2(S) <= 5 * K_S^2 + 36 <= 41 * K_S^2;
   - Therefore, for ALL a >= 14 (and in particular a = 35, where 3a - 1 = 104!),
     K_X . (a c_1(X)^2 - c_2(X)) = (2g - 2) * ((3a - 1) K_S^2 - c_2(S)) > 0!
   - Also check the sharp Godeaux surface (K_S^2 = 1, chi = 1, c_2 = 11):
     (3a - 1) * 1 - 11 >= 0  <=>  a >= 4, and for a = 35 the value is 93 * (2g - 2) > 0!
5. Bogomolov-Miyaoka-Yau on S x C:
   If S satisfies K_S^2 <= 3 c_2(S), then K_X . (8 c_2(X) - 3 c_1(X)^2)
   = (2g - 2) * (8 c_2(S) - K_S^2) >= 0 (and strictly > 0 when c_2(S) > 0)!

Not formalized: general pseudo-effectivity of a c_1(X)^2 - c_2(X) on arbitrary
non-product minimal 3-folds of general type (which is open).

Conventions: intersection numbers and constants live in Z and Q.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_250721

theorem main : (∀ (KX3 KXc2 chiO : ℤ), KXc2 = -24 * chiO → KX3 ≤ 3 * KXc2 → KX3 ≤ -72 * chiO ∧ (0 < KX3 → 0 < KXc2 ∧ chiO < 0)) ∧ (∀ (a : ℚ) (KX3 KXc2 : ℚ), 0 < KX3 → KX3 ≤ 3 * KXc2 → KXc2 ≤ a * KX3 → (1 : ℚ) / 3 ≤ a) ∧ (∀ (g KS2 c2S : ℤ), let eC : ℤ := 2 * g - 2; let KX3 : ℤ := 3 * eC * KS2; let KXc2 : ℤ := eC * (c2S + KS2); 3 * KXc2 - KX3 = 3 * eC * c2S ∧ ∀ a : ℤ, a * KX3 - KXc2 = eC * ((3 * a - 1) * KS2 - c2S)) ∧ (∀ (g KS2 c2S chiS : ℤ), 2 ≤ g → 1 ≤ KS2 → 1 ≤ chiS → 2 * chiS - 6 ≤ KS2 → KS2 + c2S = 12 * chiS → c2S ≤ 5 * KS2 + 36 ∧ c2S ≤ 41 * KS2 ∧ ∀ a : ℤ, 14 ≤ a → 0 ≤ (2 * g - 2) * ((3 * a - 1) * KS2 - c2S) ∧ 0 < (2 * g - 2) * ((3 * 35 - 1) * KS2 - c2S)) ∧ (∀ (g : ℤ), 2 ≤ g → (∀ a : ℤ, 0 ≤ (2 * g - 2) * ((3 * a - 1) * 1 - 11) ↔ 4 ≤ a) ∧ (2 * g - 2) * ((3 * 35 - 1) * 1 - 11) = 93 * (2 * g - 2)) ∧ (∀ (g KS2 c2S : ℤ), 2 ≤ g → KS2 ≤ 3 * c2S → 0 ≤ c2S → 0 ≤ (2 * g - 2) * (8 * c2S - KS2) ∧ (0 < c2S → 0 < (2 * g - 2) * (8 * c2S - KS2))) := by sorry

end OMA.S_mo_250721
