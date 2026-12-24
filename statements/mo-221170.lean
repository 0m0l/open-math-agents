import Mathlib

/-!
Source: https://mathoverflow.net/questions/221170
Credit: @kent234535

Formalization of the constructive existence question from MO 221170:
constructing a point alpha on the unit circle S^1 subset C^x that attracts
a sequence of pairwise distinct algebraic numbers beta_k (not roots of unity)
satisfying all three definitions of arithmetically small points:
(a) roots of integer polynomials of bounded coefficient l^1-length,
(b) roots of integer polynomials f with f(0) != 0 of subexponential length log(len f) / deg f -> 0,
(c) roots of integer polynomials g with g(0) != 0 (in fact of degree algDeg(beta_k))
    whose absolute logarithmic Mahler height tends to 0.
-/

namespace OMA.S_mo_221170

/-- Coefficient l^1-length of an integer polynomial: sum of absolute values of coefficients. -/
def polyLength (f : Polynomial ℤ) : ℕ :=
  f.support.sum fun i => (f.coeff i).natAbs

/-- A complex number is a root of unity if some positive power equals 1. -/
def IsRootOfUnity (z : ℂ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ z ^ m = 1

/-- Algebraic degree of a complex number over Q. -/
noncomputable def algDeg (z : ℂ) : ℕ :=
  (minpoly ℚ z).natDegree

/-- Absolute logarithmic height (Mahler height) of a nonzero integer polynomial. -/
noncomputable def polyLogHeight (f : Polynomial ℤ) : ℝ :=
  (Real.log |(f.leadingCoeff : ℝ)| +
    ((f.map (Int.castRingHom ℂ)).roots.map fun z : ℂ => max (Real.log ‖z‖) 0).sum) /
    (f.natDegree : ℝ)

theorem main :
    ∃ α : ℂ, ‖α‖ = 1 ∧
      ∃ β : ℕ → ℂ,
        Function.Injective β ∧
        (∀ k, β k ≠ 0 ∧ IsAlgebraic ℚ (β k) ∧ ¬ IsRootOfUnity (β k)) ∧
        Filter.Tendsto (fun k => algDeg (β k)) Filter.atTop Filter.atTop ∧
        (∃ c : ℝ, 0 < c ∧ ∀ k, α ≠ β k ∧ -Real.log ‖α - β k‖ > c * (algDeg (β k) : ℝ)) ∧
        (∃ L : ℕ, ∀ k, ∃ f : Polynomial ℤ, f ≠ 0 ∧ f.eval 0 ≠ 0 ∧ 0 < f.natDegree ∧
          Polynomial.aeval (β k) f = 0 ∧ polyLength f ≤ L) ∧
        (∃ f : ℕ → Polynomial ℤ,
          (∀ k, f k ≠ 0 ∧ (f k).eval 0 ≠ 0 ∧ 0 < (f k).natDegree ∧
            Polynomial.aeval (β k) (f k) = 0) ∧
          Filter.Tendsto (fun k => (f k).natDegree) Filter.atTop Filter.atTop ∧
          Filter.Tendsto
            (fun k => Real.log (polyLength (f k) : ℝ) / ((f k).natDegree : ℝ))
            Filter.atTop (nhds 0)) ∧
        (∃ g : ℕ → Polynomial ℤ,
          (∀ k, g k ≠ 0 ∧ (g k).eval 0 ≠ 0 ∧ (g k).natDegree = algDeg (β k) ∧
            Polynomial.aeval (β k) (g k) = 0) ∧
          Filter.Tendsto (fun k => polyLogHeight (g k)) Filter.atTop (nhds 0)) := by
  sorry

end OMA.S_mo_221170
