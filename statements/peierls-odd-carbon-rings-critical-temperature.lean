import Mathlib

/-!
Peierls free energy of an odd carbon ring at zero chemical potential.
https://lefttosolve.com/chemistry/p/peierls-odd-carbon-rings-critical-temperature

For positive temperature the spectral theorem gives the trace of the matrix
logarithm as the sum below. Each eigenvalue occurs with its multiplicity.
-/

namespace OMA.S_peierls_odd_carbon_rings_critical_temperature

-- Source: proofs/huckel-large-4k-annulenes-bond-alternation-stable.lean
/-- The ring matrix with bond t j between sites j and j + 1 modulo L. -/
def ringMatrix {L : ℕ} (t : ZMod L → ℝ) : Matrix (ZMod L) (ZMod L) ℝ :=
  Matrix.of fun i j => (if j = i + 1 then t i else 0) + (if i = j + 1 then t j else 0)

-- Source: statements/huckel-large-4k-annulenes-bond-alternation-stable.lean
/-- The real eigenvalues of the symmetric hopping matrix. -/
noncomputable def levels {L : ℕ} [NeZero L] (t : ZMod L → ℝ) : ZMod L → ℝ :=
  (show (ringMatrix t).IsHermitian from
    Matrix.IsHermitian.ext fun i j => by simp [ringMatrix, add_comm]).eigenvalues

/-- Elastic energy plus the electronic contribution, including both spin states. -/
noncomputable def freeEnergy (μ θ : ℝ) {L : ℕ} [NeZero L] (t : ZMod L → ℝ) : ℝ :=
  μ / 2 * (∑ j, (t j - 1) ^ 2) -
    2 * θ * (∑ i, Real.log (2 * Real.cosh (levels t i / (2 * θ))))

/-- A global minimiser among all nonnegative bond configurations. -/
def IsRingMin (μ θ : ℝ) {L : ℕ} [NeZero L] (t : ZMod L → ℝ) : Prop :=
  (∀ j, 0 ≤ t j) ∧
    ∀ t' : ZMod L → ℝ, (∀ j, 0 ≤ t' j) → freeEnergy μ θ t ≤ freeEnergy μ θ t'

def Uniform {L : ℕ} (t : ZMod L → ℝ) : Prop := ∀ i j, t i = t j

/-- Strict minimum on the uniform ray. -/
def BestRay (μ θ : ℝ) (L : ℕ) [NeZero L] (s : ℝ) : Prop :=
  0 < s ∧ ∀ y : ℝ, 0 ≤ y → y ≠ s →
    freeEnergy μ θ (fun _ : ZMod L => s) < freeEnergy μ θ (fun _ : ZMod L => y)

/-- Absence of a strictly negative second-order variation along a feasible line.
At an interior stationary point this says that the Hessian is positive semidefinite. -/
def Stable (μ θ : ℝ) (L : ℕ) [NeZero L] (s : ℝ) : Prop :=
  ∀ (v : ZMod L → ℝ) (c : ℝ), 0 < c → ∃ δ : ℝ, 0 < δ ∧
    ∀ r : ℝ, |r| < δ → (∀ i, 0 ≤ s + r * v i) →
    freeEnergy μ θ (fun _ : ZMod L => s) ≤
      freeEnergy μ θ (fun i => s + r * v i) + c * r^2

/-- Squared distance in bond space from the uniform configuration. -/
noncomputable def mass {L : ℕ} [NeZero L] (t : ZMod L → ℝ) (s : ℝ) : ℝ :=
  ∑ i, (t i - s)^2

/-- The deviation from exact alternation, summed over the cycle. -/
noncomputable def defect {L : ℕ} [NeZero L] (t : ZMod L → ℝ) (s : ℝ) : ℝ :=
  ∑ i, ((t i - s) + (t (i+1) - s))^2

/-- Above and at the critical temperature the global minimiser is unique and
uniform. At every lower positive temperature no global minimiser is uniform. -/
theorem main : ∀ μ : ℝ, 0 < μ →
    ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → Odd L →
      ∃ θc : ℝ, 0 < θc ∧
        (∀ θ : ℝ, θc ≤ θ → ∃ t : ZMod L → ℝ,
          IsRingMin μ θ t ∧ Uniform t ∧
          ∀ t' : ZMod L → ℝ, IsRingMin μ θ t' → t' = t) ∧
        (∀ θ : ℝ, 0 < θ → θ < θc →
          ∀ t : ZMod L → ℝ, IsRingMin μ θ t → ¬ Uniform t) := by
  sorry

end OMA.S_peierls_odd_carbon_rings_critical_temperature