import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Explicit Abel kernels for fractional Schrödinger propagation

Source: https://mathoverflow.net/questions/109443
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The power in the multiplier is `q = 2 * α`, as in the opening formula and
the two examples. At `q = 1` the Poisson kernel gives the distributional
boundary value. On either side there are convergent Gamma series. The
normalization is that of the inverse Fourier integral using the angular
frequency and multiplier `exp(i t ‖ξ‖^q)`.
-/

namespace OMA.S_mo_109443

open Filter MeasureTheory Set
open scoped SchwartzMap Topology InnerProductSpace

noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def inversePhase {n : ℕ} (x ξ : Space n) : ℂ :=
  Complex.exp (Complex.I * (⟪x, ξ⟫_ℝ : ℂ))

def dampedMultiplier {n : ℕ} (q : ℝ) (z : ℂ) (ξ : Space n) : ℂ :=
  Complex.exp (-z * (‖ξ‖ ^ q : ℝ))

def radialTermAbove (n : ℕ) (q : ℝ) (z : ℂ) (r : ℝ) (k : ℕ) : ℂ :=
  let a : ℝ := ((n : ℝ) + 2 * (k : ℝ)) / q
  let c : ℝ := 2 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2) * q)
  (c * (-r ^ 2 / 4) ^ k * Real.Gamma a /
    ((k.factorial : ℝ) * Real.Gamma ((n : ℝ) / 2 + k)) : ℝ) * z ^ (-(a : ℂ))

def radialTermBelow (n : ℕ) (q : ℝ) (z : ℂ) (r : ℝ) (k : ℕ) : ℂ :=
  let b : ℝ := q * (k : ℝ) / 2
  let c : ℝ := -Real.sin (Real.pi * b) * Real.Gamma (1 + b) *
    Real.Gamma ((n : ℝ) / 2 + b) * 4 ^ b /
    (Real.pi ^ ((n : ℝ) / 2 + 1) * (k.factorial : ℝ) * r ^ ((n : ℝ) + 2 * b))
  (c : ℂ) * (-z) ^ k

def poissonKernel (n : ℕ) (z : ℂ) (r : ℝ) : ℂ :=
  let a : ℝ := ((n : ℝ) + 1) / 2
  (Real.Gamma a / Real.pi ^ a : ℝ) * z / (z ^ (2 : ℕ) + (r ^ 2 : ℝ)) ^ (a : ℂ)

def explicitKernel (n : ℕ) (q : ℝ) (z : ℂ) (r : ℝ) : ℂ :=
  if q < 1 then ∑' k : ℕ, radialTermBelow n q z r (k + 1)
  else if q = 1 then poissonKernel n z r
  else ∑' k : ℕ, radialTermAbove n q z r k

def boundaryPair {n : ℕ} (q t : ℝ) (φ : 𝓢(Space n, ℂ)) : ℂ :=
  (1 / (2 * Real.pi) ^ n : ℝ) * ∫ ξ : Space n,
    dampedMultiplier q (-Complex.I * (t : ℂ)) ξ * ∫ x : Space n, inversePhase x ξ * φ x

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ α : ℝ, 0 < α →
      let q := 2 * α
      (∀ z : ℂ, 0 < z.re → ∀ x : Space n, q < 1 → x ≠ 0 →
        Summable (fun k : ℕ => radialTermBelow n q z ‖x‖ (k + 1))) ∧
      (∀ z : ℂ, 0 < z.re → ∀ x : Space n, 1 < q →
        Summable (fun k : ℕ => radialTermAbove n q z ‖x‖ k)) ∧
      (∀ z : ℂ, 0 < z.re → ∀ x : Space n, (1 ≤ q ∨ x ≠ 0) →
        explicitKernel n q z ‖x‖ =
          (1 / (2 * Real.pi) ^ n : ℝ) *
            ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q z ξ) ∧
      (∀ (t : ℝ) (φ : 𝓢(Space n, ℂ)),
        Tendsto (fun ε : ℝ => ∫ x : Space n,
          explicitKernel n q ((ε : ℂ) - Complex.I * (t : ℂ)) ‖x‖ * φ x)
          (𝓝[Ioi 0] 0) (𝓝 (boundaryPair q t φ))) ∧
      (∀ (t : ℝ), t ≠ 0 → ∀ (φ : 𝓢(Space n, ℂ)), HasCompactSupport φ →
        q ≠ 1 → (q < 1 → 0 ∉ tsupport φ) →
          boundaryPair q t φ = ∫ x : Space n,
            explicitKernel n q (-Complex.I * (t : ℂ)) ‖x‖ * φ x) := by
  sorry

end

end OMA.S_mo_109443
