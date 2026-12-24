import Mathlib

/-!
# Is the warm Hartree-Fock electron gas unique at each density?

Source: https://arxiv.org/abs/1812.07679 (Gontier and Lewin, 2018)
Problem page: https://lefttosolve.com/chemistry/p/hartree-fock-electron-gas-uniqueness-positive-temperature
Credit: @nlhoahiep

Let `d ≥ 1` and let `w > 0` be a radial non-increasing function on `ℝ^d` with `w ∈ L¹ + L^∞` (the Fourier transform of
a repulsive interaction, for instance Coulomb, `w(k) = c |k|^(1-d)` for `d ≥ 2`). For `g : ℝ^d → [0, 1]` with
`∫ |k|² g < ∞` the spinless translation-invariant Hartree-Fock free energy per unit volume is

`F_T(g) = (2(2π)^d)⁻¹ ∫ |k|² g - (2(2π)^d)⁻¹ ∬ w(k - k') g(k) g(k') dk dk' - T (2π)^(-d) ∫ S(g)`,

with `S(t) = -t log t - (1 - t) log (1 - t)`. Conjecture: for every density `ρ ≥ 0` and temperature `T > 0`, the minimum
of `F_T` under the constraint `(2π)^(-d) ∫ g = ρ` is attained by exactly one `g` (up to equality almost everywhere).

Conventions: Coulomb-type `w` is infinite at `0`, so positivity and monotonicity are asked away from `k = 0` (a single
point, which does not change any integral). `Real.log 0 = 0` in Mathlib, so `S 0 = S 1 = 0` as intended. The constraint
asks `g` integrable, which follows anyway from `0 ≤ g ≤ 1` and `∫ |k|² g < ∞`. The double integral is written as an
iterated one; it is absolutely convergent since `w ∈ L¹ + L^∞` and `g ∈ L¹ ∩ L^∞`.
-/

namespace OMA.S_hartree_fock_electron_gas_uniqueness_positive_temperature

open MeasureTheory

/-- `ℝ^d`. -/
abbrev Rd (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The entropy function `S(t) = -t log t - (1 - t) log (1 - t)`. -/
noncomputable def S (t : ℝ) : ℝ := -(t * Real.log t) - (1 - t) * Real.log (1 - t)

/-- `w` is positive and radial non-increasing (away from `0`) and lies in `L¹ + L^∞`. -/
def IsAdmissibleInteraction (d : ℕ) (w : Rd d → ℝ) : Prop :=
  (∀ k : Rd d, k ≠ 0 → 0 < w k) ∧ (∀ k k' : Rd d, k ≠ 0 → ‖k‖ ≤ ‖k'‖ → w k' ≤ w k) ∧
    ∃ w₁ w₂ : Rd d → ℝ, Integrable w₁ ∧ MemLp w₂ ⊤ ∧ w =ᵐ[volume] w₁ + w₂

/-- The admissible occupation functions at density `ρ`. -/
def IsAdmissible (d : ℕ) (ρ : ℝ) (g : Rd d → ℝ) : Prop :=
  Measurable g ∧ (∀ k, 0 ≤ g k ∧ g k ≤ 1) ∧ Integrable (fun k => ‖k‖ ^ 2 * g k) ∧ Integrable g ∧
    ((2 * Real.pi) ^ d)⁻¹ * ∫ k, g k = ρ

/-- The free energy `F_T(g)` per unit volume. -/
noncomputable def freeEnergy (d : ℕ) (w : Rd d → ℝ) (T : ℝ) (g : Rd d → ℝ) : ℝ :=
  (2 * (2 * Real.pi) ^ d)⁻¹ * ∫ k, ‖k‖ ^ 2 * g k
    - (2 * (2 * Real.pi) ^ d)⁻¹ * ∫ k, ∫ k', w (k - k') * g k * g k'
    - T / (2 * Real.pi) ^ d * ∫ k, S (g k)

/-- For all `d ≥ 1`, all admissible `w`, all `ρ ≥ 0` and `T > 0`, the constrained minimum of `F_T` is attained, and
any two minimisers agree almost everywhere. -/
theorem main : ∀ d : ℕ, 1 ≤ d → ∀ w : Rd d → ℝ, IsAdmissibleInteraction d w →
    ∀ ρ : ℝ, 0 ≤ ρ → ∀ T : ℝ, 0 < T →
      ∃ g : Rd d → ℝ, IsAdmissible d ρ g ∧
        (∀ g', IsAdmissible d ρ g' → freeEnergy d w T g ≤ freeEnergy d w T g') ∧
        ∀ g', IsAdmissible d ρ g' → (∀ g'', IsAdmissible d ρ g'' → freeEnergy d w T g' ≤ freeEnergy d w T g'') →
          g' =ᵐ[volume] g := by
  sorry

end OMA.S_hartree_fock_electron_gas_uniqueness_positive_temperature
