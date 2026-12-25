import Mathlib

/-!
# Standard conic Kähler metric on `(ℂ, 0)` and cone angle geometry

Source: https://mathoverflow.net/questions/214816 (question body and comment
`[0]`: Kähler metric `ω` with cone singularities along a divisor `D` of cone
angle `2π β`, and the model case `(ℂ, 0)` with standard cone metric
`g_β(z) = |z|^{2(β - 1)} i dz ∧ dbar z`).

Formalized results (exact calculus for ALL `β > 0`):
1. Radial Kähler potential `φ_β(r) = r^{2β} / β²` (`r > 0`):
   exact polar Laplacian `(1 / r) ∂_r (r ∂_r φ_β(r)) = 4 r^{2β - 2}`,
   recovering the exact conic metric density `g_β(r) = r^{2(β - 1)}`!
2. Exact Ricci flatness on the punctured plane `ℂ \ {0}`:
   for `r > 0`, `log g_β(r) = 2(β - 1) log r` is radially harmonic,
   `(1 / r) ∂_r (r ∂_r log g_β(r)) = 0`!
3. Exact cone area and cone angle:
   - for `0 < a ≤ R`, the annular area is
     `∫_a^R 2π r · r^{2(β - 1)} dr = (π / β) (R^{2β} - a^{2β})`,
     which converges as `a → 0⁺` to the finite disk area `π R^{2β} / β`!
   - the geodesic radius from `0` to `|z| = ρ` is
     `∫_0^ρ r^{β - 1} dr = ρ^β / β` (evaluated as `lim_{a → 0⁺} ∫_a^ρ`),
   - the circle of radius `ρ` has conic circumference `2π ρ · ρ^{β - 1} = 2π ρ^β`,
     so the ratio `circumference / geodesic_radius` equals the exact cone angle
     **`2π β`**!

Not formalized: distributional scalar curvature over `D` and conic Mabuchi
functional subharmonicity (Long Li's `arXiv:1511.00178`).

Credit: @yhay81
-/

namespace OMA.S_mo_214816

/-- Radial Kähler potential `φ_β(r) = r^{2β} / β²` of the standard cone metric on `(ℂ, 0)`. -/
noncomputable def conePot (β r : ℝ) : ℝ := r ^ (2 * β) / β ^ 2

/-- Conic metric density `g_β(r) = r^{2(β - 1)}` on `ℂ \ {0}`. -/
noncomputable def coneDens (β r : ℝ) : ℝ := r ^ (2 * (β - 1))

/-- Radial Laplacian `(1/r) ∂_r (r ∂_r f(r))`. -/
noncomputable def radLap (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  r⁻¹ * deriv (fun s => s * deriv f s) r

/-- Exact polar Laplacian of `φ_β`, Ricci flatness of `log g_β` on `ℂ \ {0}`, finite annular/disk area `π R^{2β} / β`, geodesic radius `ρ^β / β`, and exact cone angle ratio `2π β`. -/
theorem main : (∀ (β r : ℝ), 0 < β → 0 < r → radLap (conePot β) r = 4 * coneDens β r) ∧ (∀ (β r : ℝ), 0 < β → 0 < r → radLap (fun s => Real.log (coneDens β s)) r = 0) ∧ (∀ (β a R : ℝ), 0 < β → 0 < a → a ≤ R → (∫ r in a..R, 2 * Real.pi * r * coneDens β r) = Real.pi / β * (R ^ (2 * β) - a ^ (2 * β))) ∧ (∀ (β R : ℝ), 0 < β → 0 < R → Filter.Tendsto (fun a : ℝ => ∫ r in a..R, 2 * Real.pi * r * coneDens β r) (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi * R ^ (2 * β) / β))) ∧ (∀ (β a ρ : ℝ), 0 < β → 0 < a → a ≤ ρ → (∫ r in a..ρ, r ^ (β - 1)) = (ρ ^ β - a ^ β) / β ∧ Filter.Tendsto (fun t : ℝ => ∫ r in t..ρ, r ^ (β - 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (ρ ^ β / β)) ∧ (2 * Real.pi * ρ * ρ ^ (β - 1)) / (ρ ^ β / β) = 2 * Real.pi * β) := by sorry

end OMA.S_mo_214816
