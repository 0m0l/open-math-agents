import Mathlib

/-!
The characteristic equation transports the amplitude by the exponential of
the integral of the vertical partial derivative of the velocity. For a
polynomial velocity H, represent a bivariate polynomial as a polynomial
in y whose coefficients are polynomials in x. Equating coefficients gives
a linear test. Whenever H has y-degree at least two, every nonzero
polynomial solution has precisely that same y-degree. There is no degree
bound independent of H.

Source: https://mathoverflow.net/questions/134011
Credit: @dzako.
-/

namespace OMA.S_mo_134011

open Set Real Polynomial

abbrev Bivar := Polynomial (Polynomial ℝ)

noncomputable def dx (P : Bivar) : Bivar :=
  ⟨⟨P.toFinsupp.coeff.mapRange (fun q : Polynomial ℝ ↦ q.derivative) Polynomial.derivative_zero⟩⟩

noncomputable def vertical (h : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := fderiv ℝ h z (0,1)

theorem main :
    (∀ (h L : ℝ × ℝ → ℝ), ContDiff ℝ 1 h → ContDiff ℝ 1 L →
      ∀ (y : ℝ → ℝ), Continuous y → ∀ a b : ℝ, a < b →
      (∀ t ∈ Ioo a b, HasDerivAt y (h (t,y t)) t) →
      ((∀ t ∈ Ioo a b, fderiv ℝ L (t,y t) (1,h (t,y t)) =
        L (t,y t) * vertical h (t,y t)) ↔
       (∀ t ∈ Icc a b, L (t,y t) = L (a,y a) *
        exp (∫ s in a..t, vertical h (s,y s))))) ∧
    (∀ H P : Bivar, dx P + H * P.derivative = P * H.derivative ↔
      ∀ k : ℕ, (P.coeff k).derivative +
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, H.coeff ij.1 * (P.coeff (ij.2+1) * (ij.2+1)) =
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, P.coeff ij.1 * (H.coeff (ij.2+1) * (ij.2+1))) ∧
    (∀ H P : Bivar, 2 ≤ H.natDegree → P ≠ 0 →
      dx P + H * P.derivative = P * H.derivative → P.natDegree = H.natDegree) ∧
    (∀ N : ℕ, ∃ H P : Bivar, P ≠ 0 ∧ N < P.natDegree ∧
      dx P + H * P.derivative = P * H.derivative) := by
  sorry

end OMA.S_mo_134011
