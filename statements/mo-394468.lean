import Mathlib

/-!
# Vector-bundle spectral Green's operator, 1D periodic Green kernel, and log bounds

Source: https://mathoverflow.net/q/394468 (question body: scalar Green's
function `C log(d(x, y)^2) ≤ G(x, y) ≤ 0` satisfying `u = ∫ u + ∫ G u` on a
compact Riemann surface, and existence of a negative-definite Green's function
`G ∈ Γ(E ⊠ E^*)` for a Hermitian holomorphic vector bundle `(E, h)`; comment:
what it means for `G` in `E ⊠ E^*` to be negative-definite).

Formalized results:
1. Spectral bundle Green operator on `ℂ^m` (finite-rank Hermitian bundle
   Laplacian model): given any unitary eigenbasis `U` (`Uᴴ U = U Uᴴ = I`) and
   nonnegative spectrum `λ_k ≥ 0`, define the positive-semidefinite Laplacian
   `L = U diag(λ_k) Uᴴ`, kernel projection `P_0 = U diag(1_{λ_k=0}) Uᴴ`, and
   Green operator `G = U diag(if λ_k = 0 then 0 else -λ_k^{-1}) Uᴴ`. Then:
   - `G` is Hermitian (`Gᴴ = G`).
   - `G` is negative-semidefinite as a Hermitian quadratic form on `ℂ^m`:
     `Re ⟨s, G s⟩ ≤ 0` and `Im ⟨s, G s⟩ = 0` for all `s ∈ ℂ^m`.
   - Exact representation formula `u = P_0 u - G (L u)` (equivalently
     `u = P_0 u + G (-L u)`).
   - Two-sided spectral bounds on `(ker L)⊥`: whenever `P_0 s = 0` and
     `0 < λ_min ≤ λ_k ≤ λ_max` for all `λ_k > 0`,
     `-λ_min^{-1} ‖s‖^2 ≤ Re ⟨s, G s⟩ ≤ -λ_max^{-1} ‖s‖^2`.
2. Explicit 1D periodic scalar Green kernel `g₁(t) = (t^2 - t) / 2` on `[0, 1]`
   (shifted by `-1/12` from the zero-mean Green function `(t^2 - t + 1/6)/2` so
   that the pointwise kernel is nonpositive everywhere):
   - `-1/8 ≤ g₁(t) ≤ 0` for all `t ∈ [0, 1]`, `g₁(0) = g₁(1) = 0`, and symmetry
     `g₁(t) = g₁(1 - t)`.
   - Exact representation formula for every `C^2` periodic function `u`
     (`u(0) = u(1)`): `u(0) = (∫_0^1 u(t) dt) + ∫_0^1 g₁(t) (-u''(t)) dt`
     (with geometric Laplacian `Δ u = -u'' ≥ 0`).
3. Elementary 2D logarithmic kernel bound: for all `0 < d ≤ 1` and `C ≥ 1`,
   `C log(d^2) ≤ log(d^2) ≤ 0`.

Not formalized: elliptic parametrix construction of `G(x, y)` on a smooth
compact Riemann surface or the pointwise diagonal singularity bound for
infinite-dimensional bundle Laplacians.

Credit: @yhay81
-/

namespace OMA.S_mo_394468

/-- Positive-semidefinite Hermitian bundle Laplacian `U diag(λ) Uᴴ`. -/
noncomputable def specLap {m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) (lam : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℂ :=
  U * Matrix.diagonal (fun k => (lam k : ℂ)) * U.conjTranspose

/-- Negative-semidefinite spectral Green operator `U diag(-λ_k⁻¹) Uᴴ` (0 on `ker L`). -/
noncomputable def specGreen {m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) (lam : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℂ :=
  U * Matrix.diagonal (fun k => if lam k = 0 then (0 : ℂ) else -((lam k : ℂ)⁻¹)) * U.conjTranspose

/-- Orthogonal projection onto `ker L`. -/
noncomputable def specProj0 {m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) (lam : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℂ :=
  U * Matrix.diagonal (fun k => if lam k = 0 then (1 : ℂ) else 0) * U.conjTranspose

/-- Explicit nonpositive 1D periodic scalar Green kernel `(t^2 - t) / 2` on `[0, 1]`. -/
noncomputable def green1D (t : ℝ) : ℝ :=
  (t ^ 2 - t) / 2

/-- Spectral bundle Green operator (Hermitian, negative-semidefinite, representation formula, two-sided spectral bounds), 1D periodic nonpositive Green kernel with exact representation formula, and 2D logarithmic kernel bound. -/
theorem main : (∀ (m : ℕ) (U : Matrix (Fin m) (Fin m) ℂ) (lam : Fin m → ℝ), U.conjTranspose * U = 1 → U * U.conjTranspose = 1 → (∀ k, 0 ≤ lam k) → (specGreen U lam).conjTranspose = specGreen U lam ∧ (∀ s : Fin m → ℂ, (dotProduct (star s) ((specGreen U lam).mulVec s)).re ≤ 0 ∧ (dotProduct (star s) ((specGreen U lam).mulVec s)).im = 0) ∧ (∀ u : Fin m → ℂ, u = (specProj0 U lam).mulVec u - (specGreen U lam).mulVec ((specLap U lam).mulVec u)) ∧ (∀ (s : Fin m → ℂ) (lmin lmax : ℝ), (specProj0 U lam).mulVec s = 0 → 0 < lmin → (∀ k, 0 < lam k → lmin ≤ lam k ∧ lam k ≤ lmax) → -lmin⁻¹ * (dotProduct (star s) s).re ≤ (dotProduct (star s) ((specGreen U lam).mulVec s)).re ∧ (dotProduct (star s) ((specGreen U lam).mulVec s)).re ≤ -lmax⁻¹ * (dotProduct (star s) s).re)) ∧ (∀ t : ℝ, 0 ≤ t → t ≤ 1 → -(1 / 8 : ℝ) ≤ green1D t ∧ green1D t ≤ 0 ∧ green1D 0 = 0 ∧ green1D 1 = 0 ∧ green1D t = green1D (1 - t)) ∧ (∀ u : ℝ → ℝ, ContDiff ℝ 2 u → u 0 = u 1 → u 0 = (∫ t in (0 : ℝ)..1, u t) + ∫ t in (0 : ℝ)..1, green1D t * (-deriv (deriv u) t)) ∧ (∀ (d C : ℝ), 0 < d → d ≤ 1 → 1 ≤ C → C * Real.log (d ^ 2) ≤ Real.log (d ^ 2) ∧ Real.log (d ^ 2) ≤ 0) := by sorry

end OMA.S_mo_394468
