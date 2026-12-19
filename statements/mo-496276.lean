import Mathlib

/-!
# Radius of convergence of a p-adic differential equation

Source: https://mathoverflow.net/questions/496276

For a prime p, let f be a series with computable rational coefficients in the
p-adic integers. Suppose the integer polynomials P₀, …, P_d, with P₀ nonzero,
give an equation P₀ f⁽ᵈ⁾ = P₁ f⁽ᵈ⁻¹⁾ + ⋯ + P_d f. Does this equation and the
list f(0), …, f⁽ᵈ⁻¹⁾(0) determine whether the radius of f exceeds one?

We state the finite-data question as agreement of any two admissible solutions.
Computability is a property of each coefficient sequence. The inputs of the
proposed determination are the equation and initial values.

The post also describes a gap above one for the author's particular series.
The printed fraction (p − 2)/(p − 1) is less than one for every prime p.
We model the stated gap by an arbitrary given finite threshold ρ > 1, allowing
radius one or radius at least ρ. Bounded weighted coefficients at some r > 1
express radius greater than one. Boundedness at each positive r < ρ expresses
radius at least ρ. Integrality already gives radius at least one.
-/

namespace OMA.S_mo_496276

def integralComputable (p : ℕ) (f : PowerSeries ℚ) : Prop :=
  (∀ n : ℕ, padicNorm p (PowerSeries.coeff n f) ≤ 1) ∧
    Computable (fun n : ℕ => Encodable.encode (PowerSeries.coeff n f))

def boundedAt (p : ℕ) (f : PowerSeries ℚ) (r : ℝ) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, (padicNorm p (PowerSeries.coeff n f) : ℝ) * r ^ n ≤ C

def beyondUnit (p : ℕ) (f : PowerSeries ℚ) : Prop :=
  ∃ r : ℝ, 1 < r ∧ boundedAt p f r

def hasGap (p : ℕ) (f : PowerSeries ℚ) (ρ : ℝ) : Prop :=
  ¬ beyondUnit p f ∨ ∀ r : ℝ, 0 < r → r < ρ → boundedAt p f r

def solves {d : ℕ} (P : Fin (d + 1) → Polynomial ℤ) (f : PowerSeries ℚ) : Prop :=
  let Q : Fin (d + 1) → PowerSeries ℚ := fun i =>
    ((P i).map (Int.castRingHom ℚ) : Polynomial ℚ)
  Q 0 * ((PowerSeries.derivative ℚ)^[d] f) =
    ∑ i : Fin d, Q i.succ * ((PowerSeries.derivative ℚ)^[d - (i.val + 1)] f)

theorem main :
    ∀ (p : ℕ), p.Prime →
    ∀ (ρ : ℝ), 1 < ρ →
    ∀ (d : ℕ), 0 < d →
    ∀ (P : Fin (d + 1) → Polynomial ℤ), P 0 ≠ 0 →
    ∀ f g : PowerSeries ℚ,
      integralComputable p f → integralComputable p g →
      hasGap p f ρ → hasGap p g ρ →
      solves P f → solves P g →
      (∀ i : Fin d,
        PowerSeries.constantCoeff ((PowerSeries.derivative ℚ)^[i.val] f) =
        PowerSeries.constantCoeff ((PowerSeries.derivative ℚ)^[i.val] g)) →
      (beyondUnit p f ↔ beyondUnit p g) := by
  sorry

end OMA.S_mo_496276
