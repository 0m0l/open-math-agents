import Mathlib

/-!
# Rarity of nontrivial 3-Sylow subgroups of 3-class groups in totally real cubic fields

Source: https://mathoverflow.net/q/514833
Claim location: Question body (minimal discriminant `788692` with defining polynomial
`x^3 - x^2 - 243x - 1287` where `3` splits completely in a totally real cubic field and
the 3-Sylow subgroup `A'_0` of the 3-class group is nontrivial) and Will Sawin's comments
(explaining the Cohen–Lenstra–Martinet heuristic: quotienting by two rank-2 unit relations
and two independent relations from the three primes above `3` summing to `0`, and predicting
trivial `p`-Sylow probability `(1 - p^{-5})(1 - p^{-6})(1 - p^{-7}) ⋯` for primes `p > 3`).

Formalized claims:
1. Analytic properties of Will Sawin's Euler product `P(p) = ∏_{j ≥ 0} (1 - p^{-(j+5)})`
   for every integer `p ≥ 2`: multipliability, the explicit lower bound
   `1 - 1 / (p^4 (p - 1)) ≤ P(p)`, positivity and `P(p) < 1`, strict monotonicity in `p`,
   `2499 / 2500 ≤ P(5)`, and `P(p) → 1` as `p → ∞`.
2. The abelian-group quotient mechanism from the comments: if three generators satisfy
   `g₁ + g₂ + g₃ = 0`, then `⟨g₁, g₂, g₃⟩ = ⟨g₁, g₂⟩`, and the image of any element in
   the quotient vanishes iff it lies in `⟨g₁, g₂⟩`.
3. Verified arithmetic properties of the question's defining polynomial
   `f(x) = x^3 - x^2 - 243x - 1287`: its polynomial discriminant equals `3^2 * 788692`,
   it has three distinct real roots (totally real), it has no root modulo `7` (hence is
   irreducible over `ℚ`), and modulo `3` it yields three distinct simple Hensel-liftable
   roots (`x = 1` for `f`, and `y = 1, 2` for `f(3y)/9 = 3y^3 - y^2 - 81y - 143`),
   witnessing that `3` splits completely in the cubic field.

Not formalized: the Cohen–Lenstra–Martinet probability measure over number fields,
the exact `p = 3` distribution, and the SageMath computation that `A'_0 ≠ 0` for `D = 788692`
is minimal among discriminants `< 10^7`.

Conventions: `clmEulerProduct p` uses `tprod` on `ℝ`; `tayaPolyInt` and `tayaScaledInt`
are polynomials over `ℤ`.
Credit: @yhay81
-/

namespace OMA.S_mo_514833

/-- Will Sawin's Cohen–Lenstra–Martinet Euler product `(1 - p^{-5})(1 - p^{-6})(1 - p^{-7}) ⋯`. -/
noncomputable def clmEulerProduct (p : ℕ) : ℝ :=
  ∏' j : ℕ, (1 - ((p : ℝ)⁻¹) ^ (j + 5))

/-- The cubic polynomial `x^3 - x^2 - 243x - 1287` over `ℝ`. -/
def tayaPoly (x : ℝ) : ℝ := x ^ 3 - x ^ 2 - 243 * x - 1287

/-- The cubic polynomial `x^3 - x^2 - 243x - 1287` over `ℤ`. -/
noncomputable def tayaPolyInt : Polynomial ℤ :=
  Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.C 243 * Polynomial.X - Polynomial.C 1287

/-- The scaled polynomial `f(3y) / 9 = 3y^3 - y^2 - 81y - 143` over `ℤ`. -/
noncomputable def tayaScaledInt : Polynomial ℤ :=
  Polynomial.C 3 * Polynomial.X ^ 3 - Polynomial.X ^ 2 -
    Polynomial.C 81 * Polynomial.X - Polynomial.C 143

theorem main :
    (∀ p : ℕ, 2 ≤ p →
      Multipliable (fun j : ℕ ↦ 1 - ((p : ℝ)⁻¹) ^ (j + 5)) ∧
      1 - 1 / ((p : ℝ) ^ 4 * ((p : ℝ) - 1)) ≤ clmEulerProduct p ∧
      0 < clmEulerProduct p ∧
      clmEulerProduct p < 1) ∧
    (∀ p₁ p₂ : ℕ, 2 ≤ p₁ → p₁ < p₂ → clmEulerProduct p₁ < clmEulerProduct p₂) ∧
    (2499 / 2500 : ℝ) ≤ clmEulerProduct 5 ∧
    Filter.Tendsto clmEulerProduct Filter.atTop (nhds 1) ∧
    (∀ (G : Type) [AddCommGroup G] (g₁ g₂ g₃ : G), g₁ + g₂ + g₃ = 0 →
      AddSubgroup.closure ({g₁, g₂, g₃} : Set G) = AddSubgroup.closure ({g₁, g₂} : Set G) ∧
      ∀ x : G,
        QuotientAddGroup.mk' (AddSubgroup.closure ({g₁, g₂, g₃} : Set G)) x = 0 ↔
          x ∈ AddSubgroup.closure ({g₁, g₂} : Set G)) ∧
    ((-1 : ℤ) ^ 2 * (-243 : ℤ) ^ 2 - 4 * 1 * (-243 : ℤ) ^ 3 -
      4 * (-1 : ℤ) ^ 3 * (-1287 : ℤ) - 27 * 1 ^ 2 * (-1287 : ℤ) ^ 2 +
      18 * 1 * (-1) * (-243) * (-1287) = 3 ^ 2 * 788692) ∧
    (∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
      tayaPoly r₁ = 0 ∧ tayaPoly r₂ = 0 ∧ tayaPoly r₃ = 0) ∧
    (∀ x : ZMod 7, Polynomial.eval x (tayaPolyInt.map (Int.castRingHom (ZMod 7))) ≠ 0) ∧
    (3 ∣ tayaPolyInt.eval 1 ∧ ¬ (3 ∣ (Polynomial.derivative tayaPolyInt).eval 1)) ∧
    (∀ y : ℤ, tayaPolyInt.eval (3 * y) = 9 * tayaScaledInt.eval y) ∧
    (3 ∣ tayaScaledInt.eval 1 ∧ ¬ (3 ∣ (Polynomial.derivative tayaScaledInt).eval 1)) ∧
    (3 ∣ tayaScaledInt.eval 2 ∧ ¬ (3 ∣ (Polynomial.derivative tayaScaledInt).eval 2)) := by
  sorry

end OMA.S_mo_514833
