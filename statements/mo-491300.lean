import Mathlib

/-!
# Feix complexification of Kähler forms on `X × X⁻`

Source: https://mathoverflow.net/questions/491300 (question body: Feix's
construction of a hyperkähler manifold on a neighborhood `U` of the diagonal
in `X × X⁻`, obtained by analytically continuing a real-analytic Kähler form
`ω` to a holomorphic symplectic form `Ω` on `U`).

Formalized results (exact model complexifications for flat `ℂ` and `ℂP¹`):
1. Flat model `Φ(z, w) = z · w` on `ℂ × ℂ⁻` (holomorphic coordinates `(z, w)`
   with diagonal embedding `ι(z) = (z, z̄)` and anti-holomorphic involution
   `σ(z, w) = (w̄, z̄)`):
   - Polarized holomorphic symplectic 2-form `Ω(u, v) = i (u₁ v₂ - u₂ v₁)`:
     skew-symmetric, nondegenerate (`det ![![0, i], ![-i, 0]] = -1 ≠ 0`),
   - Pullback to the diagonal `ι(z) = (z, z̄)` recovers `ω(a, b) = -2 Im(a · b̄)`
     (`Ω((a, ā), (b, b̄)) = -2 Im(a · b̄)` — real-valued Kähler form on `ℂ`!),
   - Reality condition under `σ(z, w) = (w̄, z̄)`:
     `Ω(σ u, σ v) = star(Ω(u, v))` and `Fix(σ) = {(z, z̄) : z ∈ ℂ}` (exact
     diagonal!).
2. Fubini–Study polarization `Φ_FS(z, w) = log(1 + z w)` on `ℂ × ℂ⁻`:
   - Mixed complex derivative `∂_z ∂_w Φ_FS(z, w) = (1 + z w)^{-2}` whenever
     `1 + z w ≠ 0`,
   - Nondegeneracy locus `U_FS = {(z, w) : 1 + z w ≠ 0}` is strictly larger
     than and contains the entire diagonal `{(z, z̄) : z ∈ ℂ}` (since
     `1 + z z̄ = 1 + |z|² ≥ 1 > 0`), while strictly excluding `{(z, w) : z w = -1}`
     (e.g. `(1, -1)` — illustrating why Feix restricts to a neighborhood `U` of
     the diagonal!).
   - Diagonal restriction equals the exact Fubini–Study metric density
     `∂_z ∂_w Φ_FS(z, z̄) = (1 + |z|²)^{-2} > 0`!

Not formalized: global Feix twistor space construction, simply-connected fiber
condition, and general real-analytic Kähler manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_491300

/-- Polarized holomorphic symplectic 2-form `Ω((u₀, u₁), (v₀, v₁)) = i (u₀ v₁ - u₁ v₀)` on `ℂ × ℂ⁻`. -/
def polSymp (u v : ℂ × ℂ) : ℂ := Complex.I * (u.1 * v.2 - u.2 * v.1)

/-- Anti-holomorphic involution `σ(z, w) = (w̄, z̄)` fixing the diagonal `w = z̄`. -/
def diagConj (p : ℂ × ℂ) : ℂ × ℂ := (star p.2, star p.1)

/-- Polarized Fubini–Study mixed derivative `∂_z ∂_w log(1 + z w) = (1 + z w)^{-2}`. -/
noncomputable def fsPol (z w : ℂ) : ℂ := ((1 + z * w) ^ 2)⁻¹

/-- Flat and Fubini–Study Feix complexifications on `ℂ × ℂ⁻`: nondegeneracy of `Ω`, pullback to `2 Im(a b̄)` on the diagonal, anti-holomorphic reality under `σ(z, w) = (w̄, z̄)`, `∂_z ∂_w log(1 + z w) = (1 + z w)^{-2}`, and diagonal inclusion / properness of `{1 + z w ≠ 0}`. -/
theorem main : (∀ (u v : ℂ × ℂ), polSymp v u = -polSymp u v ∧ polSymp u u = 0 ∧ ((∀ w, polSymp u w = 0) → u = 0) ∧ (Matrix.of ![![(0 : ℂ), Complex.I], ![-Complex.I, 0]]).det = -1) ∧ (∀ (a b : ℂ), polSymp (a, star a) (b, star b) = ((-2 * (a * star b).im : ℝ) : ℂ)) ∧ (∀ (p u v : ℂ × ℂ), diagConj (diagConj p) = p ∧ (diagConj p = p ↔ p.2 = star p.1) ∧ polSymp (diagConj u) (diagConj v) = star (polSymp u v)) ∧ (∀ (z w : ℂ), 1 + z * w ∈ Complex.slitPlane → deriv (fun s : ℂ => deriv (fun t : ℂ => Complex.log (1 + s * t)) w) z = fsPol z w) ∧ ((∀ z : ℂ, 1 + z * star z ∈ Complex.slitPlane ∧ fsPol z (star z) = (((1 + Complex.normSq z) ^ 2)⁻¹ : ℝ)) ∧ (∃ p : ℂ × ℂ, 1 + p.1 * p.2 = 0)) := by sorry

end OMA.S_mo_491300
