import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Mixed moments of a normal–Wishart distribution

Source: https://mathoverflow.net/questions/280106
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

Each upper-triangular coordinate is integrated once. The even centered
location moments follow from Gaussian pairings, the adjugate formula and a
shift of the Wishart degrees of freedom. A polynomial coefficient formula
evaluates the resulting Wishart moments. Raw location moments follow by
expanding each coordinate as its center plus its centered value.
-/

namespace OMA.S_mo_280106

open MeasureTheory
open scoped BigOperators Matrix

noncomputable section

/-- Independent coordinates of a symmetric matrix. -/
abbrev Upper (d : ℕ) := {p : Fin d × Fin d // p.1 ≤ p.2}

def upperIndex {d : ℕ} (i j : Fin d) : Upper d :=
  ⟨(min i j, max i j), (min_le_left i j).trans (le_max_left i j)⟩

def symmetricMatrix {d : ℕ} {R : Type*} (z : Upper d → R) :
    Matrix (Fin d) (Fin d) R :=
  fun i j => z (upperIndex i j)

def multivariateGamma (d : ℕ) (a : ℝ) : ℝ :=
  Real.pi ^ ((d : ℝ) * ((d : ℝ) - 1) / 4) *
    ∏ j : Fin d, Real.Gamma (a - (j.val : ℝ) / 2)

def wishartDensity {d : ℕ} (ν : ℝ) (W K : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  open Classical in
  if K.PosDef then
    K.det ^ ((ν - (d : ℝ) - 1) / 2) * Real.exp (-(Matrix.trace (W⁻¹ * K)) / 2) /
      ((2 : ℝ) ^ (ν * (d : ℝ) / 2) * W.det ^ (ν / 2) * multivariateGamma d (ν / 2))
  else 0

def gaussianDensity {d : ℕ} (lam : ℝ) (K : Matrix (Fin d) (Fin d) ℝ)
    (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (lam ^ d * K.det) / ((2 * Real.pi) ^ ((d : ℝ) / 2)) *
    Real.exp (-lam * dotProduct x (K *ᵥ x) / 2)

def jointIntegrand {d n : ℕ} (ν lam : ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (μ₀ : Fin d → ℝ) (index : Fin n → Fin d) (p : MvPolynomial (Upper d) ℝ) :
    ((Fin d → ℝ) × (Upper d → ℝ)) → ℝ :=
  fun (μ, z) =>
    let K := symmetricMatrix z
    let x := μ - μ₀
    (∏ i : Fin n, x (index i)) * MvPolynomial.eval z p *
      gaussianDensity lam K x * wishartDensity ν W K

/-- Each unordered pairing is represented by its fixed-point-free involution. -/
def adjugatePairingPolynomial {d r : ℕ} (index : Fin (2 * r) → Fin d) :
    MvPolynomial (Upper d) ℝ :=
  open Classical in
  let A := (symmetricMatrix (MvPolynomial.X : Upper d → MvPolynomial (Upper d) ℝ)).adjugate
  ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (2 * r)))).filter
      (fun σ => ∀ i, σ (σ i) = i ∧ σ i ≠ i),
    ∏ i ∈ Finset.univ.filter (fun i => i < σ i), A (index i) (index (σ i))

/-- The trace pairing uses one variable per independent entry. -/
def traceParameter (d : ℕ) : Matrix (Fin d) (Fin d) (MvPolynomial (Upper d) ℝ) :=
  fun i j => MvPolynomial.C (if i = j then 1 else (1 / 2 : ℝ)) *
    MvPolynomial.X (upperIndex i j)

def wishartTaylor {d : ℕ} (ν : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) :
    MvPolynomial (Upper d) ℝ :=
  let q := 1 - Matrix.det (1 - W.map MvPolynomial.C * (2 • traceParameter d))
  ∑ k ∈ Finset.range (m + 1),
    MvPolynomial.C ((∏ j ∈ Finset.range k, (ν / 2 + (j : ℝ))) / (k.factorial : ℝ)) * q ^ k

def wishartMoment {d : ℕ} (ν : ℝ) (W : Matrix (Fin d) (Fin d) ℝ)
    (p : MvPolynomial (Upper d) ℝ) : ℝ :=
  open Classical in
  ∑ e ∈ p.support, p.coeff e * (∏ u ∈ e.support, ((e u).factorial : ℝ)) *
    (wishartTaylor ν W (e.sum fun _ k => k)).coeff e

def momentScale {d : ℕ} (ν lam : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (r : ℕ) : ℝ :=
  multivariateGamma d (ν / 2 - (r : ℝ)) /
    (lam ^ r * (2 : ℝ) ^ (r * d) * W.det ^ r * multivariateGamma d (ν / 2))

theorem main :
    ∀ (d : ℕ) (ν lam : ℝ) (W : Matrix (Fin d) (Fin d) ℝ) (μ₀ : Fin d → ℝ),
      0 < d → 0 < lam → W.PosDef → (d : ℝ) - 1 < ν →
      (∀ (n : ℕ) (index : Fin n → Fin d) (p : MvPolynomial (Upper d) ℝ),
        (d : ℝ) + (n : ℝ) - 1 < ν →
        Integrable (jointIntegrand ν lam W μ₀ index p) ∧
        (Odd n → (∫ y, jointIntegrand ν lam W μ₀ index p y) = 0)) ∧
      (∀ (r : ℕ) (index : Fin (2 * r) → Fin d) (p : MvPolynomial (Upper d) ℝ),
        (d : ℝ) + 2 * (r : ℝ) - 1 < ν →
        (∫ y, jointIntegrand ν lam W μ₀ index p y) =
          momentScale ν lam W r *
            wishartMoment (ν - 2 * (r : ℝ)) W (p * adjugatePairingPolynomial index)) := by
  sorry

end

end OMA.S_mo_280106
