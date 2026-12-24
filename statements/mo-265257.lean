import Mathlib

/-!
# Helfrich and Willmore Bending Energies: Spheres, Cylinders, and Kissing-Sphere Necks

Source: https://mathoverflow.net/q/265257 (question body defining the Helfrich bending
energy `E = ∫ (H - H₀)² dA`, the Willmore special case `H₀ = 0`, the Gauss–Bonnet term
reduction, area/volume constraints, and the infinitesimally-narrow-neck phenomenon).

We formalize five exact, self-contained analytic components of the Helfrich/Willmore
energy:
1. **Pointwise Willmore–Gauss–Bonnet identity:** for principal curvatures `κ₁, κ₂ : ℝ`,
   with mean curvature `H = (κ₁ + κ₂)/2` and Gaussian curvature `K = κ₁ κ₂`,
   `H² - K = ((κ₁ - κ₂)/2)² ≥ 0`, with equality iff `κ₁ = κ₂` (umbilic point).
2. **Scale covariance and Willmore scale invariance:** under scaling `H ↦ λ⁻¹ H`,
   `dA ↦ λ² dA` (`λ > 0`), `E_{H₀}(λ M) = E_{λ H₀}(M)`; in particular, for `H₀ = 0`
   the Willmore energy `∫ H² dA` is strictly scale-invariant.
3. **Round sphere `S²(R)` (`R > 0`, `H = 1/R`, `A = 4π R²`):**
   - `E_{H₀}(R) = 4π (1 - H₀ R)²`,
   - for `H₀ = 0`, `E_0(R) = 4π` independent of `R`,
   - for `H₀ > 0`, `E_{H₀}(R) ≥ 0` with unique global minimum `0` at `R = 1 / H₀`,
   - for `H₀ < 0`, `4π < E_{H₀}(R)` and `R ↦ E_{H₀}(R)` is strictly increasing on `(0, ∞)`.
4. **Cylinder neck and catenoid:**
   - on a cylinder of radius `r > 0` and length `L > 0` (`κ₁ = 1/r`, `κ₂ = 0`,
     `H = 1/(2r)`, `A = 2π r L`), `E_{H₀}(r, L) = (π L / (2 r)) (1 - 2 H₀ r)²`;
     for `H₀ > 0`, `r = 1 / (2 H₀)` gives zero energy for every `L > 0`, while for
     any `H₀ : ℝ` and `L > 0`, `E_{H₀}(r, L) → +∞` as `r → 0⁺` (narrow-neck blow-up);
   - on any minimal surface (`H = 0`, e.g. catenoid), `E_{H₀} = H₀² A`.
5. **Two-sphere dumbbell with infinitesimally narrow neck (fixed volume `V`):**
   - the Willmore energy of two disjoint spheres of any radii `r₁, r₂ > 0` is identically
     `8π` (independent of `r₁, r₂`), strictly above the single-sphere minimum `4π`;
   - for two equal spheres of total volume `V = (4π / 3) R³` (`r₁ = r₂ = R / 2^{1/3}`),
     the total area is strictly larger (`2^{1/3} · 4π R² > 4π R²`), yet at spontaneous
     curvature `H₀ = 2^{1/3} / R` the two-sphere Helfrich energy is `0`, strictly below
     the single sphere's Helfrich energy `4π (1 - 2^{1/3})² > 0`.
6. **Willmore lower bound from Gauss–Bonnet (`∫ K dμ = 4π`):** on any finite measure
   space `(S, μ)` with integrable `κ₁², κ₂², κ₁ κ₂` satisfying `∫ κ₁ κ₂ dμ = 4π`,
   `4π ≤ ∫ ((κ₁ + κ₂)/2)² dμ`.

Not stated here: existence/regularity of Helfrich energy minimizers among embedded
surfaces with area and volume constraints, or the full proof of the Willmore conjecture.

Credit: @yhay81
-/

namespace OMA.S_mo_265257

theorem main :
    (∀ k1 k2 : ℝ,
      ((k1 + k2) / 2) ^ 2 - k1 * k2 = ((k1 - k2) / 2) ^ 2 ∧
      k1 * k2 ≤ ((k1 + k2) / 2) ^ 2 ∧
      (((k1 + k2) / 2) ^ 2 = k1 * k2 ↔ k1 = k2)) ∧
    (∀ (α : Type) [MeasurableSpace α] (μ : MeasureTheory.Measure α) (H : α → ℝ) (H0 lam : ℝ),
      0 < lam →
      (∫ x, (lam⁻¹ * H x - H0) ^ 2 ∂(ENNReal.ofReal (lam ^ 2) • μ)) =
        ∫ x, (H x - lam * H0) ^ 2 ∂μ ∧
      (∫ x, (lam⁻¹ * H x) ^ 2 ∂(ENNReal.ofReal (lam ^ 2) • μ)) = ∫ x, (H x) ^ 2 ∂μ) ∧
    (∀ (H0 R : ℝ), 0 < R →
      let E : ℝ → ℝ := fun r => 4 * Real.pi * r ^ 2 * (1 / r - H0) ^ 2
      E R = 4 * Real.pi * (1 - H0 * R) ^ 2 ∧
      (H0 = 0 → E R = 4 * Real.pi) ∧
      (0 < H0 → 0 ≤ E R ∧ (E R = 0 ↔ R = 1 / H0)) ∧
      (H0 < 0 → 4 * Real.pi < E R ∧ StrictMonoOn E (Set.Ioi 0))) ∧
    (∀ (H0 r L : ℝ), 0 < r → 0 < L →
      let Ecyl : ℝ → ℝ := fun s => 2 * Real.pi * s * L * (1 / (2 * s) - H0) ^ 2
      Ecyl r = Real.pi * L / (2 * r) * (1 - 2 * H0 * r) ^ 2 ∧
      (0 < H0 → Ecyl (1 / (2 * H0)) = 0) ∧
      Filter.Tendsto Ecyl (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop) ∧
    (∀ (H0 R : ℝ), 0 < R →
      let Esph : ℝ → ℝ := fun r => 4 * Real.pi * r ^ 2 * (1 / r - H0) ^ 2
      let r2 : ℝ := R / (2 : ℝ) ^ (1 / 3 : ℝ)
      (∀ s1 s2 : ℝ, 0 < s1 → 0 < s2 →
        4 * Real.pi * s1 ^ 2 * (1 / s1) ^ 2 + 4 * Real.pi * s2 ^ 2 * (1 / s2) ^ 2 = 8 * Real.pi ∧
        4 * Real.pi < 8 * Real.pi) ∧
      (4 * Real.pi / 3) * r2 ^ 3 + (4 * Real.pi / 3) * r2 ^ 3 = (4 * Real.pi / 3) * R ^ 3 ∧
      4 * Real.pi * R ^ 2 < 4 * Real.pi * r2 ^ 2 + 4 * Real.pi * r2 ^ 2 ∧
      (H0 = (2 : ℝ) ^ (1 / 3 : ℝ) / R → Esph r2 + Esph r2 = 0 ∧ 0 < Esph R)) ∧
    (∀ (α : Type) [MeasurableSpace α] (μ : MeasureTheory.Measure α) (k1 k2 : α → ℝ),
      MeasureTheory.Integrable (fun x => ((k1 x + k2 x) / 2) ^ 2) μ →
      MeasureTheory.Integrable (fun x => k1 x * k2 x) μ →
      (∫ x, k1 x * k2 x ∂μ) = 4 * Real.pi →
      4 * Real.pi ≤ ∫ x, ((k1 x + k2 x) / 2) ^ 2 ∂μ) := by
  sorry

end OMA.S_mo_265257
