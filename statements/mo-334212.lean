import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# A six-dimensional Gaussian orthant probability

Source: https://mathoverflow.net/questions/334212
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

Conditioning on a shared bivariate Gaussian pair reduces the orthant
probability to a bivariate integral. Plackett's differentiation formula
gives a one-variable identity with two types of conditional covariance.
The endpoint u = 0 has independent trivariate blocks, and u = 1 has
two copies of the same block.
-/

namespace OMA.S_mo_334212

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix

noncomputable section

abbrev Index := Fin 2 × Fin 3

def covariance (u : ℝ) : Matrix Index Index ℝ :=
  fun i j => (if i.1 = j.1 then 1 else u) * (if i.2 = j.2 then 1 else 1 / 2)

def correlatedCoordinate (u : ℝ) (v : Fin 2 → ℝ) : ℝ :=
  u * v 0 + Real.sqrt (1 - u ^ 2) * v 1

def orthantSix (u : ℝ) : ℝ :=
  ((Measure.pi fun _ : Fin 4 => Measure.pi fun _ : Fin 2 => gaussianReal 0 1)
    {z : Fin 4 → Fin 2 → ℝ | ∀ j : Fin 3,
      0 ≤ z 0 0 + z j.succ 0 ∧
      0 ≤ correlatedCoordinate u (z 0) + correlatedCoordinate u (z j.succ)}).toReal

def bivariateDensity (u : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.exp (-(z.1 ^ 2 - 2 * u * z.1 * z.2 + z.2 ^ 2) / (2 * (1 - u ^ 2))) /
    (2 * Real.pi * Real.sqrt (1 - u ^ 2))

def bivariateCDF (u : ℝ) (z : ℝ × ℝ) : ℝ :=
  ∫ w in Iic z.1 ×ˢ Iic z.2, bivariateDensity u w

def orthantOfCovariance {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ℝ :=
  ∫ x in {x : ι → ℝ | ∀ i, 0 ≤ x i},
    Real.exp (-dotProduct x (A⁻¹ *ᵥ x) / 2) /
      Real.sqrt ((2 * Real.pi) ^ Fintype.card ι * A.det)

abbrev Remaining := {j : Index // j ≠ (0, 0) ∧ j ≠ (1, 1)}

def pivot (a : Fin 2) : Index := if a = 0 then (0, 0) else (1, 1)

def unequalPairCovariance (u : ℝ) : Matrix Remaining Remaining ℝ :=
  let A := covariance u
  let S : Matrix (Fin 2) (Fin 2) ℝ := fun a b => A (pivot a) (pivot b)
  fun i j => A i.val j.val -
    ∑ a : Fin 2, ∑ b : Fin 2, A i.val (pivot a) * (S⁻¹) a b * A (pivot b) j.val

def twoOrthant (r : ℝ) : ℝ := Real.arccos (-r) / (2 * Real.pi)

def samePairProbability (u : ℝ) : ℝ :=
  (twoOrthant u) ^ 2 + (twoOrthant (1 / 3)) ^ 2 - (twoOrthant (-u / 3)) ^ 2

def derivativeFormula (u : ℝ) : ℝ :=
  3 / (2 * Real.pi) *
    (samePairProbability u / Real.sqrt (1 - u ^ 2) +
      orthantOfCovariance (unequalPairCovariance u) / Real.sqrt (1 - (u / 2) ^ 2))

theorem main :
    orthantSix 0 = 1 / 16 ∧ orthantSix 1 = 1 / 4 ∧
      ContinuousOn orthantSix (Icc 0 1) ∧
      ∀ u : ℝ, 0 < u → u < 1 →
        orthantSix u = orthantOfCovariance (covariance u) ∧
        orthantSix u = (∫ z : ℝ × ℝ, bivariateDensity u z * (bivariateCDF u z) ^ 3) ∧
        HasDerivAt orthantSix (derivativeFormula u) u := by
  sorry

end

end OMA.S_mo_334212
