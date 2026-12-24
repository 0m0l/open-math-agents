import Mathlib

/-!
# Expressing roots over the rational function field

Source: https://mathoverflow.net/questions/61185
XL _At_Here_There, MathOverflow, CC BY-SA 3.0.

The question asks which operations suffice to express the roots of a
polynomial over ℚ(x). We give one sufficient list, with exact formal
series as the representation of algebraic functions. We make no claim
of minimality or of a finite formula in radicals.

Take the monic squarefree part q by polynomial arithmetic. The two
divisibilities below say that q has exactly the original roots, ignoring
multiplicities. At every sufficiently large integer n, expand x as n+T.
The embedding of ℚ(x) in the fraction field of the power series ring
is specified on all polynomials. The coefficients of q expand to power
series, and the specialization at T=0 is separable.

Solve this last polynomial over the algebraic numbers. For each of its
roots a, start at a and use ordinary Newton iteration. After k steps
the first 2^k coefficients are exact. Thus a single power series limit
per branch suffices. We require as many distinct branches as the degree
of q, so this gives all the roots, including for inputs with repeated
factors. The zero polynomial is excluded.
-/

namespace OMA.S_mo_61185
open Polynomial Filter

abbrev K := AlgebraicClosure ℚ
abbrev R := PowerSeries K
abbrev L := FractionRing R
abbrev B := RatFunc ℚ

noncomputable def expand (n : ℕ) (u : ℚ[X]) : R :=
  ((taylor (n : ℚ) u).map (algebraMap ℚ K) : Polynomial K)

noncomputable def newton (f : Polynomial R) (a : K) : ℕ → R
  | 0 => PowerSeries.C a
  | k+1 =>
      let b := newton f a k
      b - f.eval b * (f.derivative.eval b)⁻¹

/-- All branches can be obtained from algebraic constants by formal Newton iteration. -/
theorem main :
    ∀ p : Polynomial B, p ≠ 0 →
    ∃ q : Polynomial B, q.Monic ∧ q.Separable ∧ q ∣ p ∧ (∃ m : ℕ, p ∣ q^m) ∧
      ∀ᶠ n : ℕ in atTop, ∃ (j : B →+* L) (f : Polynomial R),
        (∀ u : ℚ[X], j (algebraMap ℚ[X] B u) = algebraMap R L (expand n u)) ∧
        f.map (algebraMap R L) = q.map j ∧ f.Monic ∧
        (f.map PowerSeries.constantCoeff).Separable ∧
        (f.map PowerSeries.constantCoeff).roots.card = q.natDegree ∧
        ∀ a : K, (f.map PowerSeries.constantCoeff).IsRoot a →
          ∃ y : R, f.IsRoot y ∧ PowerSeries.constantCoeff y = a ∧
            ∀ k : ℕ, IsUnit (f.derivative.eval (newton f a k)) ∧
              (PowerSeries.X : R)^(2^k) ∣ y - newton f a k := by
  sorry

end OMA.S_mo_61185
