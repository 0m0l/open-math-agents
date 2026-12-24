import Mathlib

/-!
# Parallel transport on a vector bundle: expansion of the correspondence between normal and tubular coordinates

Source: https://mathoverflow.net/questions/463787

We work in Fermi coordinates `(Z, x)` in `(Fin m -> R) x R` centered at `x_0 = 0` on a neighborhood
of `0` contained in a normal coordinate ball around `x_0`, where `m = n - 1` is the dimension of the
boundary, `Z` parametrizes the boundary directions, and `x` is the inward normal coordinate.
The transition map `Phi = psi^(-1) o exp^M_{x_0}` from normal to Fermi coordinates (with local
inverse `Psi = Phi^(-1)`) is a `C^2` local diffeomorphism fixing `0` with differential `Id` at `0`.
In a local frame of the rank-`r` complex vector bundle `E` extending an orthonormal basis `(e_i)` at
`x_0`, the connection `nabla^E = d + A` is given by a `C^2` matrix-valued 1-form `A`.
Parallel transport of `(e_i)` along `gamma_1(t) = (t Z, 0)` and then `gamma_2(t) = (Z, t x)` yields
the frame `(g_i)`, while radial parallel transport along the geodesic `sigma(t) = Phi(t Psi(Z, x))`
yields the frame `(f_i)`. The transition matrix `P(Z, x)` defined by `f_i = sum_k P_{ik} g_k` satisfies
`P(0, 0) = I`, has vanishing first-order term, and has second-order term
`(1/2) * x * (R^E(0)((Z, 0), (0, 1)))^T` with `O(||(Z, x)||^3)` remainder.
Moreover, if `A` is skew-Hermitian near `0` (a Hermitian connection in an orthonormal frame), then
`P(Z, x)` is unitary near `0`.
-/

namespace OMA.S_mo_463787

open scoped Matrix.Norms.L2Operator

/-- Local Fermi coordinates `(Z, x)` near a boundary point `x₀`, where `Z ∈ ℝᵐ` parametrizes
the boundary hypersurface and `x ∈ ℝ` is the inward normal coordinate. -/
abbrev Coord (m : ℕ) : Type := (Fin m → ℝ) × ℝ

/-- First segment of the Fermi parallel-transport path: `γ₁(t) = (t • Z, 0)` along the boundary. -/
def gamma1 {m : ℕ} (Z : Fin m → ℝ) (t : ℝ) : Coord m :=
  (t • Z, 0)

/-- Second segment of the Fermi parallel-transport path: `γ₂(t) = (Z, t * x)` along the normal
geodesic. -/
def gamma2 {m : ℕ} (Z : Fin m → ℝ) (x : ℝ) (t : ℝ) : Coord m :=
  (Z, t * x)

/-- Radial geodesic of `M` from `x₀` to `ψ(Z, x)`, expressed in Fermi coordinates via the
normal-to-Fermi transition map `Φ = ψ⁻¹ ∘ exp^M_{x₀}` and its local inverse `Ψ = Φ⁻¹`. -/
def radialGeodesic {m : ℕ} (Φ Ψ : Coord m → Coord m) (p : Coord m) (t : ℝ) : Coord m :=
  Φ (t • Ψ p)

/-- Parallel transport ODE for a matrix of column frame vectors `U` along a curve `γ` on `[0, 1]`
with respect to a local connection 1-form `A`: `U'(t) = -A(γ(t))(γ'(t)) * U(t)`. -/
def IsParallelTransport {m r : ℕ}
    (A : Coord m → Coord m →L[ℝ] Matrix (Fin r) (Fin r) ℂ)
    (γ : ℝ → Coord m) (U : ℝ → Matrix (Fin r) (Fin r) ℂ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivWithinAt U (-(A (γ t) (deriv γ t)) * U t) (Set.Icc (0 : ℝ) 1) t

/-- Curvature 2-form `R^E(u, v) = (dA)(u, v) + [A(u), A(v)]` of the connection `d + A` at `0`. -/
noncomputable def curvatureAtZero {m r : ℕ}
    (A : Coord m → Coord m →L[ℝ] Matrix (Fin r) (Fin r) ℂ)
    (u v : Coord m) : Matrix (Fin r) (Fin r) ℂ :=
  fderiv ℝ A 0 u v - fderiv ℝ A 0 v u + A 0 u * A 0 v - A 0 v * A 0 u

theorem main :
    ∀ (m r : ℕ) (Φ Ψ : Coord m → Coord m)
      (A : Coord m → Coord m →L[ℝ] Matrix (Fin r) (Fin r) ℂ),
      ContDiffAt ℝ 2 Φ 0 →
      ContDiffAt ℝ 2 Ψ 0 →
      Φ 0 = 0 →
      Ψ 0 = 0 →
      (∀ᶠ p in nhds (0 : Coord m), Φ (Ψ p) = p ∧ Ψ (Φ p) = p) →
      HasFDerivAt Φ (ContinuousLinearMap.id ℝ (Coord m)) 0 →
      ContDiffAt ℝ 2 A 0 →
      ∃ P : Coord m → Matrix (Fin r) (Fin r) ℂ,
        P 0 = 1 ∧
        (∀ᶠ p in nhds (0 : Coord m),
          ∃ G₁ G₂ F : ℝ → Matrix (Fin r) (Fin r) ℂ,
            G₁ 0 = 1 ∧ IsParallelTransport A (gamma1 p.1) G₁ ∧
            G₂ 0 = G₁ 1 ∧ IsParallelTransport A (gamma2 p.1 p.2) G₂ ∧
            F 0 = 1 ∧ IsParallelTransport A (radialGeodesic Φ Ψ p) F ∧
            IsUnit (G₂ 1) ∧
            (∀ i j, F 1 j i = ∑ k, P p i k * G₂ 1 j k) ∧
            (∀ G₁' G₂' F' : ℝ → Matrix (Fin r) (Fin r) ℂ,
              G₁' 0 = 1 → IsParallelTransport A (gamma1 p.1) G₁' →
              G₂' 0 = G₁' 1 → IsParallelTransport A (gamma2 p.1 p.2) G₂' →
              F' 0 = 1 → IsParallelTransport A (radialGeodesic Φ Ψ p) F' →
              ∀ Q : Matrix (Fin r) (Fin r) ℂ,
                (∀ i j, F' 1 j i = ∑ k, Q i k * G₂' 1 j k) → Q = P p)) ∧
        ((∀ᶠ q in nhds (0 : Coord m), ∀ v, (A q v).conjTranspose = -(A q v)) →
          ∀ᶠ p in nhds (0 : Coord m), (P p).conjTranspose * P p = 1) ∧
        (fun p : Coord m =>
          P p - (1 + ((1 / 2 : ℂ) * (p.2 : ℂ)) •
            (curvatureAtZero A (p.1, 0) (0, 1)).transpose))
          =O[nhds (0 : Coord m)] (fun p : Coord m => ‖p‖ ^ 3) := by
  sorry

end OMA.S_mo_463787
