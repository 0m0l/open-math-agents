import Mathlib

/-!
# The infinite-time modified heat variational problem

Source: https://mathoverflow.net/questions/363229

The displayed functional is integrated over the full positive time axis.
No initial trace is prescribed in the modified problem. A finite-energy
minimizer exists precisely for harmonic data, and is then the stationary
function given by the data. For nonharmonic data the energy is infinite
for every competitor.
-/

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_363229

noncomputable section

abbrev Space (n : ℕ) := Fin n → ℝ
abbrev Spacetime (n : ℕ) := ℝ × Space n

def positiveTime (n : ℕ) : Set (Spacetime n) := {p | 0 < p.1}

def e {n : ℕ} (i : Fin n) : Space n := Pi.single i 1
def timeDir {n : ℕ} : Spacetime n := (1, 0)
def spaceDir {n : ℕ} (i : Fin n) : Spacetime n := (0, e i)

def D {E : Type*} [AddCommGroup E] [Module ℝ E] (v : E) (g : E → ℝ) : E → ℝ :=
  fun p => lineDeriv ℝ g p v

/-- Classical spatial and time regularity, without any condition at time zero. -/
structure ClassicalHeat {n : ℕ} (u : Spacetime n → ℝ) : Prop where
  continuousOn : ContinuousOn u (positiveTime n)
  timeDifferentiable : ∀ p ∈ positiveTime n, LineDifferentiableAt ℝ u p timeDir
  timeContinuous : ContinuousOn (D timeDir u) (positiveTime n)
  spaceDifferentiable : ∀ p ∈ positiveTime n, ∀ i, LineDifferentiableAt ℝ u p (spaceDir i)
  spaceContinuous : ∀ i, ContinuousOn (D (spaceDir i) u) (positiveTime n)
  secondDifferentiable : ∀ p ∈ positiveTime n, ∀ i j,
    LineDifferentiableAt ℝ (D (spaceDir i) u) p (spaceDir j)
  secondContinuous : ∀ i j, ContinuousOn (D (spaceDir j) (D (spaceDir i) u)) (positiveTime n)

def stationary {n : ℕ} (f : Space n → ℝ) : Spacetime n → ℝ := fun p => f p.2

def lap {n : ℕ} (f : Space n → ℝ) (x : Space n) : ℝ :=
  ∑ i, D (e i) (D (e i) f) x

def spatialLap {n : ℕ} (u : Spacetime n → ℝ) (p : Spacetime n) : ℝ :=
  ∑ i, D (spaceDir i) (D (spaceDir i) u) p

def residual {n : ℕ} (u : Spacetime n → ℝ) (p : Spacetime n) : ℝ :=
  D timeDir u p - spatialLap u p

def cost {n : ℕ} (f : Space n → ℝ) (u : Spacetime n → ℝ) : ℝ≥0∞ :=
  ∫⁻ p in positiveTime n, ENNReal.ofReal ((residual u p) ^ 2 + (u p - f p.2) ^ 2)

/-- The full classification of finite energy, zero energy, and minimizers.
For nonharmonic data all competitors tie at infinity in the extended order. -/
theorem main :
    ∀ {n : ℕ} (f : Space n → ℝ), ContDiff ℝ 2 f →
    ((∃ u : Spacetime n → ℝ, ClassicalHeat u ∧ cost f u < ⊤) ↔ ∀ x, lap f x = 0) ∧
    (∀ u : Spacetime n → ℝ, ClassicalHeat u →
      (cost f u = 0 ↔ (∀ x, lap f x = 0) ∧ EqOn u (stationary f) (positiveTime n))) ∧
    (∀ u : Spacetime n → ℝ, ClassicalHeat u →
      ((∀ w : Spacetime n → ℝ, ClassicalHeat w → cost f u ≤ cost f w) ↔
        (¬ ∀ x, lap f x = 0) ∨ EqOn u (stationary f) (positiveTime n))) := by sorry

end

end OMA.S_mo_363229
