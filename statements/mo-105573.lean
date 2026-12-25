import Mathlib

/-!
# Ricci flow scaling evolution on Einstein and `S² × ℝ` geometric 3-manifolds

Source: https://mathoverflow.net/questions/105573 (question body and answer
score 1: Thurston's 8 geometric pieces in dimension 3 and their simple scaling
evolution under Ricci flow `∂_t g = -2 Ric(g)`).

Formalized results (exact Ricci flow ODEs on homogeneous geometric pieces):
1. Einstein scaling evolution `g(t) = (1 - 2 λ t) * g₀` with `Ric(g) = λ * g₀`
   (scale-invariant Ricci tensor for homogeneous Einstein pieces `S³` (`λ > 0`),
   `ℝ³` (`λ = 0`), and `ℍ³` (`λ < 0`)):
   - solves the exact Ricci flow ODE `g'(t) = -2 λ g₀ = -2 Ric(g(t))` for all `t`,
   - 3D volume evolution `V(t) = (1 - 2 λ t)^{3/2} V₀` solves `V'(t) = -R(t) V(t)`
     where `R(t) = 3 λ / (1 - 2 λ t)` is the scalar curvature!
   - exact scalar curvature ODE (Hamilton's equation for homogeneous Einstein):
     `R'(t) = (2 / 3) * R(t)²`!
2. Exact trichotomy of maximal existence time for the 3 geometries:
   - `S³` (`λ > 0`): positive on `[0, 1 / (2 λ))` with finite-time extinction
     `V(t) → 0` and blow-up `R(t) → +∞` as `t → (1 / (2 λ))⁻`!
   - `ℝ³` (`λ = 0`): stationary `g(t) = g₀` for all `t ∈ ℝ`.
   - `ℍ³` (`λ < 0`): immortal for all `t ≥ 0`, expanding `V(t) → +∞` and
     `R(t) → 0⁻` as `t → +∞`!
3. Product geometry `S² × ℝ` (`Ric = diag(λ, λ, 0)` with `λ > 0`):
   the anisotropic solution `g_{S²}(t) = (1 - 2 λ t) g_{S²}`, `g_ℝ(t) = g_ℝ`
   solves `∂_t g = -2 Ric(g)` identically, with neckpinch extinction on `S²` at
   `T = 1 / (2 λ)` while the `ℝ`-factor stays constant!

Not formalized: Perelman's Ricci flow with surgery on general closed 3-manifolds
and Thurston's geometrization decomposition.

Credit: @yhay81
-/

namespace OMA.S_mo_105573

/-- Einstein Ricci-flow scale factor `s(λ, t) = 1 - 2 λ t`. -/
def einsteinScale (lam t : ℝ) : ℝ := 1 - 2 * lam * t

/-- Evolving scalar curvature `R(λ, t) = 3 λ / (1 - 2 λ t)` of a 3D Einstein Ricci flow. -/
noncomputable def einsteinScal (lam t : ℝ) : ℝ := 3 * lam / einsteinScale lam t

/-- Evolving 3D volume `V(λ, t) = (1 - 2 λ t)^{3/2} V₀` of a 3D Einstein Ricci flow. -/
noncomputable def einsteinVol (lam V₀ t : ℝ) : ℝ := (einsteinScale lam t) ^ ((3 : ℝ) / 2) * V₀

/-- Exact Ricci flow ODEs for 3D Einstein metrics (`g' = -2λ`, `V' = -R V`, `R' = (2/3) R²`), trichotomy of `S³` extinction / `ℝ³` stationarity / `ℍ³` immortal expansion, and `S² × ℝ` neckpinch evolution. -/
theorem main : (∀ (lam V₀ t : ℝ), 0 < einsteinScale lam t → HasDerivAt (einsteinScale lam) (-2 * lam) t ∧ HasDerivAt (einsteinVol lam V₀) (-(einsteinScal lam t * einsteinVol lam V₀ t)) t ∧ HasDerivAt (einsteinScal lam) ((2 / 3 : ℝ) * (einsteinScal lam t) ^ 2) t) ∧ (∀ (lam V₀ : ℝ), 0 < lam → 0 < V₀ → (∀ t : ℝ, 0 ≤ t → t < 1 / (2 * lam) → 0 < einsteinScale lam t) ∧ Filter.Tendsto (einsteinVol lam V₀) (nhdsWithin (1 / (2 * lam)) (Set.Iio (1 / (2 * lam)))) (nhds 0) ∧ Filter.Tendsto (einsteinScal lam) (nhdsWithin (1 / (2 * lam)) (Set.Iio (1 / (2 * lam)))) Filter.atTop) ∧ (∀ (V₀ t : ℝ), einsteinScale 0 t = 1 ∧ einsteinVol 0 V₀ t = V₀ ∧ einsteinScal 0 t = 0) ∧ (∀ (lam V₀ : ℝ), lam < 0 → 0 < V₀ → (∀ t : ℝ, 0 ≤ t → 1 ≤ einsteinScale lam t) ∧ Filter.Tendsto (einsteinVol lam V₀) Filter.atTop Filter.atTop ∧ Filter.Tendsto (einsteinScal lam) Filter.atTop (nhds 0)) ∧ (∀ (lam t : ℝ), HasDerivAt (fun τ => (einsteinScale lam τ, (1 : ℝ))) (-2 * lam, 0) t ∧ (0 < lam → einsteinScale lam (1 / (2 * lam)) = 0)) := by sorry

end OMA.S_mo_105573
