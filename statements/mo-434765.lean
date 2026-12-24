import Mathlib

/-!
# No positive integrable radial function on SL(2, ℝ) has a compactly supported spherical transform

Source: https://mathoverflow.net/questions/434765
Credit: @pankajarm

Question: for a non-compact semisimple Lie group `G` with finite center (for example `SL₂(ℝ)`),
maximal compact subgroup `K` and spherical functions `φ_r` (`r ∈ 𝔞*`), is there a positive,
non-zero, bi-`K`-invariant (radial) function `f` whose spherical transform
`f̂(r) = ∫_G f(g) φ_r(g) dg` is smooth with compact support?  More precisely the asker wants,
for each small `ε`, such an `h > 1_{B(ε)}` with `‖h‖₁ ≪ vol(B(ε))`.

Answer formalized here: no, as soon as `f ∈ L¹(G)` (which the requested bound `‖h‖₁ < ∞`
demands).  For `f ∈ L¹` the transform extends holomorphically to the strip `|Im r| < 1/2`
(the spherical functions stay bounded there), so a compactly supported transform vanishes
identically, while at `r = 0` it equals `∫ f φ₀ > 0` for `f ≥ 0`, `f ≠ 0`.  Any `h` with
`1_{B(ε)} < h` is non-negative with positive integral, so the more precise request fails too,
for every `ε` and without even using the norm bound.

Reading choices:
* `G = SL₂(ℝ)`, the asker's example: Mathlib has no general structure theory (Iwasawa
  decomposition, spherical functions) for semisimple Lie groups.  The asker's construction is
  meant for every such `G`, so the answer for `SL₂(ℝ)` already settles it negatively.
* `K = SO(2)`, given by `kᵀ k = 1`; radial means bi-`K`-invariant.
* We identify `𝔞* ≅ ℝ` through `diag(t, -t) ↦ t`; then `ρ = 1`.  The Iwasawa projection
  `g ∈ K · diag(e^{a(g)}, e^{-a(g)}) · N` is `a(g) = (1/2) log (g₀₀² + g₁₀²)` (half the log of
  the squared length of the first column), and Harish-Chandra's formula gives
  `φ_r(g) = (1/2π) ∫₀^{2π} exp((i r - 1) a(g k_θ)) dθ` with `k_θ` the rotation by `θ`.
* `dg` is any Haar measure on `G` (the Borel σ-algebra of the matrix topology).
* positive non-zero: `f ≥ 0` everywhere with `∫ f > 0` (this covers `f > 0` everywhere as well);
  `f` is integrable; smooth means `C^∞` as a function `ℝ → ℂ`.
-/

namespace OMA.S_mo_434765

open MeasureTheory
open scoped ContDiff

/-- The group `SL₂(ℝ)` of real `2 × 2` matrices of determinant one. -/
abbrev G : Type := Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- Borel sets of `SL₂(ℝ)`. -/
instance : MeasurableSpace G := borel G

instance : BorelSpace G := ⟨rfl⟩

/-- `k` belongs to `SO(2)`, the standard maximal compact subgroup of `SL₂(ℝ)`. -/
def IsOrthogonal (k : G) : Prop :=
  (k : Matrix (Fin 2) (Fin 2) ℝ).transpose * (k : Matrix (Fin 2) (Fin 2) ℝ) = 1

/-- Bi-`SO(2)`-invariance (radial functions). -/
def IsRadial (f : G → ℝ) : Prop :=
  ∀ a b x : G, IsOrthogonal a → IsOrthogonal b → f (a * x * b) = f x

/-- Rotation by the angle `θ`. -/
noncomputable def kθ (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

/-- Iwasawa `A`-coordinate: half the logarithm of the squared length of the first column. -/
noncomputable def iwasawaA (m : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Real.log (m 0 0 ^ 2 + m 1 0 ^ 2) / 2

/-- Harish-Chandra's spherical function of parameter `r ∈ ℝ ≅ 𝔞*` (here `ρ = 1`). -/
noncomputable def sphFun (r : ℝ) (x : G) : ℂ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    Complex.exp ((Complex.I * r - 1) * iwasawaA ((x : Matrix (Fin 2) (Fin 2) ℝ) * kθ θ))

/-- Spherical transform of `f` with respect to the measure `μ`. -/
noncomputable def sphTransform (μ : Measure G) (f : G → ℝ) (r : ℝ) : ℂ :=
  ∫ x, (f x : ℂ) * sphFun r x ∂μ

/-- For every Haar measure on `SL₂(ℝ)`, no non-negative, non-zero, integrable radial function
has a smooth compactly supported spherical transform. -/
theorem main : ∀ μ : Measure G, μ.IsHaarMeasure → ∀ f : G → ℝ,
    IsRadial f → (∀ x, 0 ≤ f x) → 0 < ∫ x, f x ∂μ → Integrable f μ →
      ContDiff ℝ ∞ (sphTransform μ f) → ¬ HasCompactSupport (sphTransform μ f) := by
  sorry

end OMA.S_mo_434765
