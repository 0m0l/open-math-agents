import Mathlib

/-!
# Odd distance moments in the unitary eigenangle integral

Source: https://mathoverflow.net/questions/57617
Credit: @romechenko

The unconstrained eigenangle integral in the question has the U(n)
density. A Toeplitz determinant gives the Laplace transform of the
squared distance for the Frobenius metric. A fractional Laplace
integral then recovers each odd moment. The rank-one formulas use
the separate densities for SU(2) and SO(2).
-/

open MeasureTheory

namespace OMA.S_mo_57617

def angleBox (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Icc (-Real.pi) Real.pi)

noncomputable def eigenangleWeight {n : ℕ} (θ : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·),
    (2 - 2 * Real.cos (θ i - θ j))

noncomputable def squaredDistance {n : ℕ} (θ : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (θ i) ^ 2

noncomputable def unitaryMean (n : ℕ) (f : (Fin n → ℝ) → ℝ) : ℝ :=
  (∫ θ in angleBox n, f θ * eigenangleWeight θ) /
    ((2 * Real.pi) ^ n * (n.factorial : ℝ))

noncomputable def toeplitzLaplace (n : ℕ) (t : ℝ) : ℝ :=
  Matrix.det (fun i j : Fin n =>
    (∫ θ in (-Real.pi)..Real.pi,
      Real.exp (-t * θ ^ 2) * Real.cos (((i.val : ℝ) - j.val) * θ)) /
      (2 * Real.pi))

noncomputable def oddMomentIntegrand (n m : ℕ) (t : ℝ) : ℝ :=
  (-1 : ℝ) ^ m *
    (iteratedDeriv m (toeplitzLaplace n) 0 - iteratedDeriv m (toeplitzLaplace n) t) /
      t ^ (3 / 2 : ℝ)

noncomputable def specialUnitaryTwoMoment (k : ℕ) : ℝ :=
  2 / Real.pi * ∫ θ in (0 : ℝ)..Real.pi,
    (Real.sqrt 2 * θ) ^ k * (Real.sin θ) ^ 2

noncomputable def specialOrthogonalTwoMoment (k : ℕ) : ℝ :=
  (∫ θ in (0 : ℝ)..Real.pi, (Real.sqrt 2 * θ) ^ k) / Real.pi

theorem main :
    (∀ (n : ℕ) (t : ℝ),
      unitaryMean n (fun θ => Real.exp (-t * squaredDistance θ)) = toeplitzLaplace n t) ∧
    (∀ n m : ℕ, IntegrableOn (oddMomentIntegrand n m) (Set.Ioi 0) ∧
      unitaryMean n (fun θ => (Real.sqrt (squaredDistance θ)) ^ (2 * m + 1)) =
        (∫ t in Set.Ioi (0 : ℝ), oddMomentIntegrand n m t) / (2 * Real.sqrt Real.pi)) ∧
    (specialUnitaryTwoMoment 1 = Real.pi / Real.sqrt 2) ∧
    (∀ k : ℕ, specialOrthogonalTwoMoment k = (Real.sqrt 2 * Real.pi) ^ k / (k + 1 : ℝ)) := by
  sorry

end OMA.S_mo_57617
