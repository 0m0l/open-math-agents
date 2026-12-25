/-
Tamely ramified completions along sections: Hensel e-th root extraction in A[[t]]

Source: https://mathoverflow.net/questions/254603
Let p : X -> Y be a finite morphism of smooth projective curves over A = Z[1/M],
with sections C subset X(A), D subset Y(A), p(C) = D, etale away from D and
tamely ramified of index e along C above D.
The question asks:
1. Can the completion of Y along D be written as Spec A[[t]] for a uniformizer t?
2. Can the completion of X along C be written as Spec A[[s]] for a uniformizer s
   satisfying u * s^e = t with u in A^x?

We formalize the exact tame-ramification Hensel-extraction theorem in formal
power series A[[t]] (over ANY commutative ring A with IsUnit (e : A), e.g.,
A = Z[1/M] with e | M!):
1. Tame invertibility over A = Z[1/M]:
   If e >= 1 divides M (or more generally is a unit in A), then (e : A) is a unit.
2. Exact formal power-series e-th root theorem (for ALL e >= 1 with IsUnit (e : A)):
   For ANY power series v in PowerSeries A with constantCoeff v = 1, there
   exists a UNIQUE power series w in PowerSeries A with constantCoeff w = 1
   such that w ^ e = v!
   (Geometrically: once s_0^e = u * t with u in A^x and u_1 = 1 + a_1 t + ...,
    setting s = s_0 * w where w^e = u_1^{-1} immediately puts the relation into
    the exact normal form u * s^e = t!)
3. Exact cancellation / uniformizer normalization:
   If u in (PowerSeries A)^x satisfies u = C u_0 * v with u_0 in A^x and
   constantCoeff v = 1, then writing v = w^e with constantCoeff w = 1 gives
   a uniformizer s' = s * w satisfying C u_0 * (s')^e = C u_0 * v * s^e = t
   (and s' is unique up to multiplication by an e-th root of unity in A!).
4. Wild-ramification sharpness (characteristic p | e):
   Over F_2 = ZMod 2 with e = 2 (tame condition IsUnit (2 : ZMod 2) fails!),
   the unit power series 1 + X in (ZMod 2)[[X]] has NO square root w in
   (ZMod 2)[[X]] at all (since coeff 1 (w^2) = 2 * coeff 0 w * coeff 1 w = 0 != 1!).

Not formalized: Zariski-local freeness of i_D^* Omega^1_{Y/A} (Pic(Z[1/M]) = 0)
and algebraic (vs formal) uniformizer existence.

Conventions: commutative rings live in Type; formal power series use Mathlib's
PowerSeries A.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_254603

open PowerSeries

theorem main : (∀ (A : Type) [CommRing A] (e : ℕ), 1 ≤ e → IsUnit (e : A) → ∀ v : PowerSeries A, PowerSeries.constantCoeff v = 1 → ∃! w : PowerSeries A, PowerSeries.constantCoeff w = 1 ∧ w ^ e = v) ∧ (∀ (A : Type) [CommRing A] (e : ℕ) (u0 : Aˣ) (v t s : PowerSeries A), 1 ≤ e → IsUnit (e : A) → PowerSeries.constantCoeff v = 1 → PowerSeries.C (u0 : A) * v * s ^ e = t → ∃ s' : PowerSeries A, PowerSeries.C (u0 : A) * s' ^ e = t ∧ ∃ w : PowerSeries A, PowerSeries.constantCoeff w = 1 ∧ s' = s * w) ∧ (∀ (A : Type) [CommRing A] (e : ℕ) (w1 w2 : PowerSeries A), 1 ≤ e → IsUnit (e : A) → PowerSeries.constantCoeff w1 = 1 → PowerSeries.constantCoeff w2 = 1 → w1 ^ e = w2 ^ e → w1 = w2) ∧ (¬ ∃ w : PowerSeries (ZMod 2), w ^ 2 = 1 + PowerSeries.X) ∧ (∀ (M e : ℕ), 1 ≤ M → 1 ≤ e → e ∣ M → IsUnit ((e : ℕ) : Localization.Away (M : ℤ))) := by sorry

end OMA.S_mo_254603
