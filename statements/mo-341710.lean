/-
Terminal divisor in a smooth projective variety: (X, D) is PLT hence log canonical

Source: https://mathoverflow.net/questions/341710
Let D be a divisor with at most terminal singularities in a smooth projective
variety X. The question asks whether the pair (X, D) is log canonical.
The top comment (score 4) answers affirmatively via inversion of adjunction:
the pair (X, D) is in fact PLT (purely log terminal), hence log canonical.

We formalize the exact discrepancy, adjunction, and blow-up log-resolution core:
1. Discrepancy hierarchy (over Q):
   For any set of exceptional valuations E and discrepancy function a : E -> Q,
   define IsTerminal (a > 0), IsCanonical (a >= 0), IsKLT (a > -1), IsPLT
   (a(E) > -1 for exceptional E and a(D) = -1), and IsLC (a >= -1 for all E
   and a(D) = -1). Prove:
     IsTerminal => IsCanonical => IsKLT => IsLC,
     and IsPLT => IsLC.
2. Adjunction + Inversion of adjunction bridge:
   Given K_Y + D' = f^*(K_X + D) + sum a(E_i, X, D) E_i on a log resolution
   restricting to K_{D'} = (f|_{D'})^* K_D + sum a(E_i, X, D) (E_i|_{D'}),
   if D is terminal (a(F, D) > 0 for every exceptional F over D) and the
   inversion-of-adjunction transfer hypothesis holds (every exceptional E over
   X with center in D inherits a(E, X, D) > -1 from a(E|_D, D) > -1, while
   outside D the ambient variety X is smooth so a(E, X, D) = a(E, X) >= 1 > -1),
   then (X, D) is PLT and therefore log canonical.
3. Explicit smooth-ambient blow-up discrepancy formula:
   For a point blow-up of a smooth n-fold X (n >= 2) at a point p with
   mult_p(D) = m, the exceptional discrepancy is a(E, X, D) = (n - 1) - m:
   - for smooth points of D (m = 1), a(E, X, D) = n - 2 >= 0 > -1;
   - for a smooth-ambient ordinary double point in dim n = 3 (A_1 surface
     singularity, m = 2), a(E) = 0 >= 0 > -1 (canonical, pair PLT and lc);
   - for a 3-fold ODP in dim n = 4 (xy - zw = 0, m = 2), a(E) = 1 > 0
     (terminal, pair PLT and lc);
   - for a nodal curve xy = 0 in A^2 (n = 2, m = 2), a(E) = -1 (lc, NOT PLT).
4. Sharpness of the terminal/klt hypothesis (cuspidal curve y^2 = x^3 in A^2):
   The 3-step log resolution produces exceptional divisors E_1, E_2, E_3 with
   canonical discrepancies (1, 2, 4) and pullback multiplicities (2, 3, 6),
   giving a(E_1) = -1, a(E_2) = -1, and a(E_3) = 4 - 6 = -2 < -1 (NOT lc!).
   The scaled pair (A^2, c D) has a(E_3, A^2, c D) = 4 - 6 c, which is lc iff
   c <= 5/6 (log canonical threshold lct(A^2, y^2 - x^3) = 5/6).
   Also explicitly verify the affine equation y^2 - x^3 = 0 under the 3 blow-up
   charts (y = x y_1, x = y_1 x_2, y_1 = x_2 y_3).

Not formalized: Kodaira-Kawamata-Viehweg vanishing theorem used in the full
general proof of inversion of adjunction (Kollar-Mori Theorem 5.50).

Conventions: discrepancies and lct thresholds live in Q.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_341710

/-- Terminal discrepancies: a(E) > 0 for every exceptional divisor E. -/
def isTerm {E : Type} (a : E → ℚ) : Prop := ∀ e, 0 < a e

/-- Canonical discrepancies: a(E) >= 0 for every exceptional divisor E. -/
def isCan {E : Type} (a : E → ℚ) : Prop := ∀ e, 0 ≤ a e

/-- KLT discrepancies: a(E) > -1 for every exceptional divisor E. -/
def isKLT {E : Type} (a : E → ℚ) : Prop := ∀ e, -1 < a e

/-- PLT pair (X, D) with coefficient 1 on D: a(E, X, D) > -1 for all exceptional E. -/
def isPLT {E : Type} (a : E → ℚ) (cD : ℚ) : Prop := cD = 1 ∧ ∀ e, -1 < a e

/-- LC pair (X, D) with coefficient 1 on D: a(E, X, D) >= -1 for all exceptional E. -/
def isLC {E : Type} (a : E → ℚ) (cD : ℚ) : Prop := cD ≤ 1 ∧ ∀ e, -1 ≤ a e

/-- Discrepancy of the exceptional divisor of a point blow-up of smooth X^n with mult_p(D) = m. -/
def blowupDisc (n m : ℕ) : ℚ := (n : ℚ) - 1 - m

/-- Discrepancy along the 3-step log resolution of (A^2, c * {y^2 = x^3}). -/
def cuspDisc (c : ℚ) : Fin 3 → ℚ
  | 0 => 1 - 2 * c
  | 1 => 2 - 3 * c
  | 2 => 4 - 6 * c

theorem main : (∀ (E : Type) (a : E → ℚ), isTerm a → isCan a ∧ isKLT a ∧ isLC a 1) ∧ (∀ (E : Type) (a : E → ℚ) (cD : ℚ), isPLT a cD → isLC a cD) ∧ (∀ (E : Type) (inD : E → Prop) (aXD aD aX : E → ℚ), isTerm aD → (∀ e, inD e → (-1 < aXD e ↔ -1 < aD e)) → (∀ e, ¬ inD e → aXD e = aX e) → (∀ e, ¬ inD e → 1 ≤ aX e) → isPLT aXD 1 ∧ isLC aXD 1) ∧ (∀ n m : ℕ, 2 ≤ n → (m = 1 → 0 ≤ blowupDisc n m ∧ -1 < blowupDisc n m) ∧ blowupDisc 3 2 = 0 ∧ blowupDisc 4 2 = 1 ∧ blowupDisc 2 2 = -1) ∧ ((∀ i : Fin 3, cuspDisc (5 / 6) i ≥ -1) ∧ cuspDisc (5 / 6) 2 = -1 ∧ (∀ c : ℚ, 0 ≤ c → ((∀ i : Fin 3, cuspDisc c i ≥ -1) ↔ c ≤ 5 / 6)) ∧ cuspDisc 1 2 = -2 ∧ cuspDisc 1 2 < -1) ∧ (∀ (R : Type) [CommRing R] (x y1 x2 y3 : R), (x * y1) ^ 2 - x ^ 3 = x ^ 2 * (y1 ^ 2 - x) ∧ y1 ^ 2 - y1 * x2 = y1 * (y1 - x2) ∧ y1 * (y1 - x2) = y1 * y1 - y1 * x2 ∧ (x2 * y3) * (x2 * y3 - x2) = x2 ^ 2 * y3 * (y3 - 1)) := by sorry

end OMA.S_mo_341710
