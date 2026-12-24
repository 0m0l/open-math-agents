import Mathlib

/-!
Source: https://mathoverflow.net/questions/214671

We formalize the uniform connected-component bound suggested by part 2, in dimension two.
Does there exist a positive threshold ε and a finite bound N such that every positive-degree
integer polynomial F with normalized logarithmic Mahler measure in [0, ε) has at most N
connected components in its real torus zero set?

Here the degree is the ordinary total degree, and the Mahler measure is the integral of
log |F(e^(2πit), e^(2πis))| over the unit square with Lebesgue probability measure.
The bound is stated even for ordinary polynomials whose logarithmic integrand is integrable.
At most N components means there is no list of N+1 zeroes in pairwise distinct components.
-/

namespace OMA.S_mo_214671

open MeasureTheory
open scoped unitInterval

/-- The usual unit-circle parametrization by one turn. -/
noncomputable def circlePoint (t : unitInterval) : ℂ :=
  Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I)

/-- The logarithmic integrand on the two-dimensional unit torus. -/
noncomputable def logValue (F : MvPolynomial (Fin 2) ℤ)
    (t : unitInterval × unitInterval) : ℝ :=
  Real.log ‖F.eval₂ (Int.castRingHom ℂ) ![circlePoint t.1, circlePoint t.2]‖

/-- Logarithmic Mahler measure divided by total degree. -/
noncomputable def normalizedMahler (F : MvPolynomial (Fin 2) ℤ) : ℝ :=
  (∫ t, logValue F t) / (F.totalDegree : ℝ)

/-- The zero set in the real torus with the subspace topology from the real plane. -/
def torusZeros (F : MvPolynomial (Fin 2) ℤ) : Set (ℝ × ℝ) :=
  {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ F.eval₂ (Int.castRingHom ℝ) ![p.1, p.2] = 0}

theorem main :
    ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧
      ∀ F : MvPolynomial (Fin 2) ℤ,
        0 < F.totalDegree →
        Integrable (logValue F) →
        0 ≤ normalizedMahler F →
        normalizedMahler F < ε →
        ∀ points : Fin (N + 1) → ℝ × ℝ,
          (∀ i, points i ∈ torusZeros F) →
          ¬ Function.Injective (fun i => connectedComponentIn (torusZeros F) (points i)) := by
  sorry

end OMA.S_mo_214671
