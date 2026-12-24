import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
MathOverflow 483823: Eigenfunctions of the Laplacian on `ℝ^d` in Fourier space.
https://mathoverflow.net/questions/483823

Characterizes distributions `T` on `ℝ^d` supported on the unit sphere `S^{d-1}` (with
finite radial order `n`, decomposed as `T(φ) = ∑_{k=0}^n U_k(∂_r^k φ|_{S^{d-1}})` where
`∂_r^k φ(ω) = (d^k / dr^k)|_{r=1} φ(r · ω)`) that satisfy the Fourier-space Helmholtz
equation `(|x|^2 - 1) T = 0`:
  `T(x ↦ (‖x‖^2 - 1) φ(x)) = 0` for all smooth `φ` on `ℝ^d \ {0}`
if and only if `U_k = 0` on smooth spherical functions for every `1 ≤ k ≤ n`, i.e., `T`
is purely the extension of a distribution `U_0` on `S^{d-1}` (no radial derivatives).
-/

namespace OMA.S_mo_483823

/-- The unit sphere `S^{d-1} ⊆ ℝ^d`. -/
abbrev Sphere (d : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

/-- Homogeneous degree-0 radial extension of a function `g : S^{d-1} → ℝ` to `ℝ^d`
(sending `0 ↦ 0` and `x ≠ 0 ↦ g (‖x‖⁻¹ • x)`). -/
noncomputable def radialExt {d : ℕ} (g : Sphere d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if hx : x = 0 then 0
  else g ⟨‖x‖⁻¹ • x, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)⟩

/-- Smoothness of a function `g : S^{d-1} → ℝ` via smoothness of its radial extension on `ℝ^d \ {0}`. -/
def IsSmoothOnSphere {d : ℕ} (g : Sphere d → ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (radialExt g) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d)))

/-- The `k`-th radial derivative `∂_r^k φ|_{S^{d-1}}` of `φ : ℝ^d → ℝ` evaluated at `r = 1`. -/
noncomputable def radialDerivOnSphere {d : ℕ} (k : ℕ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (ω : Sphere d) : ℝ :=
  iteratedDeriv k (fun r : ℝ => φ (r • (ω : EuclideanSpace ℝ (Fin d)))) 1

/-- A distribution supported on `S^{d-1}` of radial order at most `n` (given by linear
functionals `U_0, ..., U_n` on functions on `S^{d-1}`) annihilates `(‖x‖^2 - 1) · φ`
for every smooth `φ` on `ℝ^d \ {0}` if and only if `U_k g = 0` for every smooth `g` on
`S^{d-1}` and every `1 ≤ k ≤ n`. -/
theorem main :
    ∀ {d n : ℕ} (U : Fin (n + 1) → (Sphere d → ℝ) →ₗ[ℝ] ℝ),
      (∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) φ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) →
        ∑ k : Fin (n + 1),
          U k (radialDerivOnSphere k.1 (fun x => (‖x‖ ^ 2 - 1) * φ x)) = 0) ↔
      (∀ (k : Fin (n + 1)), 0 < k.1 →
        ∀ g : Sphere d → ℝ, IsSmoothOnSphere g → U k g = 0) := by
  sorry

end OMA.S_mo_483823
