import Mathlib

namespace OMA.S_mo_251609

/-- Squared Euclidean norm of a lattice point x in Z^d. -/
def sqNorm {d : ℕ} (x : Fin d → ℤ) : ℝ :=
  ∑ i : Fin d, ((x i : ℝ) ^ 2)

/-- Gaussian regularization weight exp(-|x|^2 / s^2) at lattice site x with spread parameter s. -/
noncomputable def gaussianWeight {d : ℕ} (s : ℝ) (x : Fin d → ℤ) : ℝ :=
  Real.exp (-(sqNorm x) / s ^ 2)

/-- The s-regularized energy difference between two local energy functions E1 and E2
over a finite set of lattice sites S. -/
noncomputable def regEnergyDiff {d : ℕ} (S : Finset (Fin d → ℤ))
    (E1 E2 : (Fin d → ℤ) → ℝ) (s : ℝ) : ℝ :=
  ∑ x ∈ S, (E1 x - E2 x) * gaussianWeight s x

/-- For any finite set of differing lattice sites S and local energy functions E1, E2 on Z^d,
the Gaussian-regularized energy difference converges to the exact sum of energy differences
as the spread parameter s tends to infinity. -/
theorem main :
    ∀ (d : ℕ) (S : Finset (Fin d → ℤ)) (E1 E2 : (Fin d → ℤ) → ℝ),
      Filter.Tendsto (regEnergyDiff S E1 E2) Filter.atTop
        (nhds (∑ x ∈ S, (E1 x - E2 x))) := by
  sorry

end OMA.S_mo_251609
