import Mathlib

/-!
# Radial symmetry of long-time averages in the equal-vortex model

Source: https://arxiv.org/abs/2607.00721
Credit: @nlhoahiep

Conjecture, as the problem states it: "for Lebesgue-almost every initial condition X(0) ∈ Ω_N, the
weak-* limit μ̄ := lim_{T→∞} ν_T exists, and it is rotationally invariant about the centre of
vorticity, i.e. (ρ_{c,θ})_# μ̄ = μ̄ for every θ ∈ ℝ", for the planar point-vortex system with `N ≥ 4`
equal unit circulations
`ẋᵢ = ∑_{j ≠ i} (xᵢ − xⱼ)^⊥ / |xᵢ − xⱼ|²` on the collision-free configuration space.

Conventions:
* Positions are in `EuclideanSpace ℝ (Fin 2)`; `perp v` is the rotation of `v` by `+π/2`, and
  `rot c θ x = c + R_θ (x − c)`. A configuration is `X : Fin N → EuclideanSpace ℝ (Fin 2)`, and
  `Omega N` is the set of collision-free ones.
* `IsFlow N X` says `X : ℝ → (Fin N → …)` solves the system for all `t ≥ 0` (`HasDerivAt` in each
  coordinate) and stays collision-free. Only solutions that exist for all positive times are
  considered, as the conjecture is about their long-time averages.
* The time average `ν_T` is the measure `φ ↦ (1/T) ∫₀^T (1/N) ∑ᵢ φ(xᵢ(t)) dt`; the weak-* limit is
  stated in its tested form: a probability measure `μ̄` with
  `(1/T) ∫₀^T (1/N) ∑ᵢ φ(xᵢ(t)) dt → ∫ φ dμ̄` for every bounded continuous `φ`, which is exactly
  weak-* convergence of `ν_T` to `μ̄`.
* "Lebesgue-almost every initial condition" is for the Lebesgue measure on
  `Fin N → EuclideanSpace ℝ (Fin 2)` (`MeasureTheory.volume`), and `c` is the conserved centre of
  vorticity of the initial configuration.

`main` states the conjecture for every `N ≥ 4`. Its negation disproves it.
-/

namespace OMA.S_radial_time_averages_equal_vortex_model

/-- Rotation of a planar vector by `+π/2`. -/
def perp (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-v 1, v 0]

/-- Rotation by `θ` about `c`. -/
noncomputable def rot (c : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![c 0 + Real.cos θ * (x 0 - c 0) - Real.sin θ * (x 1 - c 1),
    c 1 + Real.sin θ * (x 0 - c 0) + Real.cos θ * (x 1 - c 1)]

/-- The collision-free configurations. -/
def Omega (N : ℕ) : Set (Fin N → EuclideanSpace ℝ (Fin 2)) :=
  {X | ∀ i j, i ≠ j → X i ≠ X j}

/-- `X` solves the equal-circulation point-vortex system for all positive times, without
collisions. -/
def IsFlow (N : ℕ) (X : ℝ → Fin N → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ t, 0 ≤ t → X t ∈ Omega N) ∧
    ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun r => X r i)
      (∑ j ∈ Finset.univ.erase i, (‖X t i - X t j‖ ^ 2)⁻¹ • perp (X t i - X t j)) t

/-- The centre of vorticity. -/
noncomputable def centre {N : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (N : ℝ)⁻¹ • ∑ i, X i

/-- The long-time averages of the empirical measure are radial about the centre of vorticity, for
almost every initial condition. -/
theorem main : ∀ N : ℕ, 4 ≤ N →
    ∀ᵐ X₀ : Fin N → EuclideanSpace ℝ (Fin 2),
      X₀ ∈ Omega N → ∀ X : ℝ → Fin N → EuclideanSpace ℝ (Fin 2), X 0 = X₀ → IsFlow N X →
        ∃ μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 2)),
          MeasureTheory.IsProbabilityMeasure μ ∧
          (∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ, Continuous φ → (∃ C, ∀ x, |φ x| ≤ C) →
            Filter.Tendsto
              (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, (N : ℝ)⁻¹ * ∑ i, φ (X t i))
              Filter.atTop (nhds (∫ x, φ x ∂μ))) ∧
          ∀ θ : ℝ, MeasureTheory.Measure.map (rot (centre X₀) θ) μ = μ := by
  sorry

end OMA.S_radial_time_averages_equal_vortex_model
