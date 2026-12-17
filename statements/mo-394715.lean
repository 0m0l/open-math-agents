import Mathlib

/-!
# Hilbert-Schmidt Norm Decay of Spatially Truncated Laplacian Resolvent

Source: https://mathoverflow.net/questions/394715

Consider the operator `-Δ` on `L²(ℝᵈ)` for `1 ≤ d ≤ 3`, realized via the unitary `L²` Fourier
transform as multiplication by `4 * π ^ 2 * ‖ξ‖ ^ 2`. For unit cubes `Γ_m = m + [0, 1]^d`
(`m ∈ ℤ^d`) and `z ∈ ℂ \ [0, ∞)`, let `T_{n, m}(z) = 1_{Γ_n} (-Δ - z)⁻¹ 1_{Γ_m}`.

The question asks whether there exist constants `C > 0` and `α > 0` such that the Hilbert-Schmidt
norm satisfies `‖T_{n, m}(z)‖₂ ≤ C |z| ^ (-α)` for all `z ∈ ℂ \ [0, ∞)`.
-/

namespace OMA.S_mo_394715

open MeasureTheory Complex
open scoped FourierTransform

/-- The unit cube `Γ_m = m + [0, 1]^d` in `ℝᵈ` for `m : Fin d → ℤ`. -/
def unitCube {d : ℕ} (m : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, (m i : ℝ) ≤ x i ∧ x i ≤ (m i : ℝ) + 1}

/-- The Fourier multiplier `ξ ↦ (4 * π ^ 2 * ‖ξ‖ ^ 2 - z)⁻¹` of `(-Δ - z)⁻¹`. -/
noncomputable def resolventSymbol {d : ℕ} (z : ℂ) (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) - z)⁻¹

/-- Multiplication by the indicator function of `unitCube m` on `L²(ℝᵈ, ℂ)`. -/
noncomputable def mulCube {d : ℕ} (m : Fin d → ℤ)
    (f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2) :
    Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 :=
  open Classical in
  if h : MemLp ((unitCube m).indicator f) 2 volume then h.toLp _ else 0

/-- Multiplication by `resolventSymbol z` on `L²(ℝᵈ, ℂ)`. -/
noncomputable def mulResolvent {d : ℕ} (z : ℂ)
    (f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2) :
    Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 :=
  open Classical in
  if h : MemLp (fun ξ => resolventSymbol z ξ * f ξ) 2 volume then h.toLp _ else 0

/-- The spatially truncated resolvent `1_{Γ_n} (-Δ - z)⁻¹ 1_{Γ_m}` on `L²(ℝᵈ, ℂ)`. -/
noncomputable def truncatedResolvent {d : ℕ} (n m : Fin d → ℤ) (z : ℂ)
    (f : Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2) :
    Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 :=
  mulCube n (𝓕⁻ (mulResolvent z (𝓕 (mulCube m f))))

/-- `T` has Hilbert-Schmidt norm at most `B` if `∑ i, ‖T (e i)‖^2 ≤ B^2` for every finite
orthonormal family `e`. -/
def HasHSNormLe {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H → H) (B : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (e : ι → H), Orthonormal ℂ e → ∑ i : ι, ‖T (e i)‖ ^ 2 ≤ B ^ 2

theorem main :
    ∀ (d : ℕ), 1 ≤ d → d ≤ 3 →
    ∀ (n m : Fin d → ℤ),
      ∃ C > (0 : ℝ), ∃ α > (0 : ℝ),
        ∀ (z : ℂ), ¬ (0 ≤ z.re ∧ z.im = 0) →
          HasHSNormLe (truncatedResolvent n m z) (C * ‖z‖ ^ (-α)) := by
  sorry

end OMA.S_mo_394715
