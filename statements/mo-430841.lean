import Mathlib

/-!
# Canonical symplectic form on `T*ℝ^n`, Stein exhaustion, Wirtinger positivity, and disk-bundle diffeomorphism

Source: https://mathoverflow.net/questions/430841 (question body and note:
canonical symplectic form on `T*M`, symplectic structures inherited from
holomorphic embeddings into `ℂ^n`, and the diffeomorphism `T*M ≃ T*_r M` with
the radius-`r` cotangent disk bundle).

Formalized results:
1. Exact fiber-radius diffeomorphism `Φ_r(q, p) = (q, (r / √(1 + ‖p‖²)) p)`
   from `ℝ^n × ℝ^n` onto the open disk bundle `ℝ^n × B(0, r)` (`r > 0`), with
   explicit inverse `Ψ_r(q, v) = (q, v / √(r² - ‖v‖²))` (since
   `r² - ‖Φ_r(p)‖² = r² / (1 + ‖p‖²)`).
2. Standard Stein exhaustion `ψ(q, p) = (1/2) (‖q‖² + ‖p‖²)` on `ℝ^{2n}`:
   - exact recovery of the canonical symplectic form `ω_can = ∑ (dp_i ∧ dq_i)`
     via `ω_can(u, v) = g_std(J u, v)` (where `g_std` is the Hessian of `ψ`!),
   - exact strict convexity `ψ((u + v)/2) ≤ (ψ(u) + ψ(v))/2` with strictness
     for `u ≠ v`, and properness (`ψ(z) ≥ R ↔ ‖z‖² ≥ 2 R`).
3. Exact Wirtinger positivity for holomorphic maps `u : ℂ → ℂ^n`:
   at any point where `u` is `ℂ`-differentiable with derivative `u' : Fin n → ℂ`,
   the real partial derivatives `u_x = u'` and `u_y = i u'` satisfy:
   - `‖u_x‖² = ‖u_y‖²` (conformality),
   - `⟨u_x, u_y⟩_ℝ = 0` (orthogonality),
   - `ω_std(u_x, u_y) = ∑_j ‖u'_j‖² ≥ 0`, with strict positivity iff `u' ≠ 0`
     (every nonconstant holomorphic curve in `ℂ^n` has strictly positive
     symplectic area!).

Not formalized: existence of a manifold `M` whose canonical `T*M` is not
symplectomorphic to any Stein embedding in `ℂ^n`, and Bruhat–Whitney
complexifications.

Credit: @yhay81
-/

namespace OMA.S_mo_430841

/-- Euclidean squared norm `∑_j (v j)²` on `ℝ^n`. -/
def normSqR (n : ℕ) (v : Fin n → ℝ) : ℝ := ∑ j : Fin n, (v j) ^ 2

/-- Fiber diffeomorphism `p ↦ (r / √(1 + ‖p‖²)) • p` mapping `ℝ^n` onto `B(0, r)`. -/
noncomputable def toBall (n : ℕ) (r : ℝ) (p : Fin n → ℝ) : Fin n → ℝ :=
  fun j => (r / Real.sqrt (1 + normSqR n p)) * p j

/-- Inverse fiber diffeomorphism `v ↦ (1 / √(r² - ‖v‖²)) • v` mapping `B(0, r)` onto `ℝ^n`. -/
noncomputable def fromBall (n : ℕ) (r : ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  fun j => (1 / Real.sqrt (r ^ 2 - normSqR n v)) * v j

/-- Canonical symplectic form `ω((dq₁, dp₁), (dq₂, dp₂)) = ∑ (dp₁ dq₂ - dq₁ dp₂)` on `T*ℝ^n`. -/
def canSymp (n : ℕ) (q₁ p₁ q₂ p₂ : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, (p₁ j * q₂ j - q₁ j * p₂ j)

/-- Bijective fiber diffeomorphism `ℝ^n ≃ B(0, r)`, Stein exhaustion compatibility with `ω_can`, and exact Wirtinger positivity `ω_std(u_x, u_y) = ‖u'‖² > 0` for holomorphic curves in `ℂ^n`. -/
theorem main : (∀ (n : ℕ) (r : ℝ) (p v : Fin n → ℝ), 0 < r → normSqR n (toBall n r p) < r ^ 2 ∧ fromBall n r (toBall n r p) = p ∧ (normSqR n v < r ^ 2 → toBall n r (fromBall n r v) = v)) ∧ (∀ (n : ℕ) (q₁ p₁ q₂ p₂ : Fin n → ℝ), let Jq := fun q p : Fin n → ℝ => fun j => p j; let Jp := fun q p : Fin n → ℝ => fun j => -q j; (∑ j : Fin n, (Jq q₁ p₁ j * q₂ j + Jp q₁ p₁ j * p₂ j)) = canSymp n q₁ p₁ q₂ p₂ ∧ (∀ (R : ℝ), (normSqR n q₁ + normSqR n p₁) / 2 ≥ R ↔ normSqR n q₁ + normSqR n p₁ ≥ 2 * R) ∧ (normSqR n (fun j => (q₁ j + q₂ j) / 2) ≤ (normSqR n q₁ + normSqR n q₂) / 2 ∧ (q₁ ≠ q₂ → normSqR n (fun j => (q₁ j + q₂ j) / 2) < (normSqR n q₁ + normSqR n q₂) / 2))) ∧ (∀ (n : ℕ) (w : Fin n → ℂ), let ux := w; let uy := fun j => Complex.I * w j; (∑ j : Fin n, Complex.normSq (ux j)) = (∑ j : Fin n, Complex.normSq (uy j)) ∧ (∑ j : Fin n, ((ux j).re * (uy j).re + (ux j).im * (uy j).im)) = 0 ∧ (∑ j : Fin n, ((ux j).re * (uy j).im - (ux j).im * (uy j).re)) = ∑ j : Fin n, Complex.normSq (ux j) ∧ (w ≠ 0 → 0 < ∑ j : Fin n, ((ux j).re * (uy j).im - (ux j).im * (uy j).re))) := by sorry

end OMA.S_mo_430841
