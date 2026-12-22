import Mathlib

/-!
# Self-adjointness and negativity of the dual generator of an SDE
Source: https://mathoverflow.net/questions/382923

For the SDE `dX = b(X) dt + σ(X) dB` on `ℝⁿ` with smooth coefficients, the dual (Fokker-Planck)
operator is `L* f = - ∑ᵢ ∂ᵢ(f bᵢ) + ½ ∑ᵢⱼ ∂ⱼ ∂ᵢ ((σσᵀ)ᵢⱼ f)`.
The asker wants conditions (an "iff") under which `L*` is self-adjoint and negative definite.

Claim: `L*` is formally self-adjoint (`∫ f L*h = ∫ h L*f` for all smooth compactly supported `f, h`)
if and only if `bᵢ = ½ ∑ⱼ ∂ⱼ (σσᵀ)ᵢⱼ` for all `i` (the reversibility / detailed balance condition
for the Lebesgue measure), and in that case `∫ f L*f ≤ 0` for every smooth compactly supported `f`.
-/

namespace OMA.S_mo_382923

open scoped ContDiff

/-- Partial derivative in the `i`-th coordinate direction. -/
noncomputable def pd {n : ℕ} (i : Fin n) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ g x (EuclideanSpace.single i 1)

/-- The diffusion matrix `(σσᵀ)ᵢⱼ`. -/
noncomputable def diffusion {n : ℕ}
    (σ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) : ℝ :=
  ∑ k, σ x i k * σ x j k

/-- The dual of the infinitesimal generator:
`L* f = - ∑ᵢ ∂ᵢ(f bᵢ) + ½ ∑ᵢⱼ ∂ⱼ ∂ᵢ ((σσᵀ)ᵢⱼ f)`. -/
noncomputable def dualGen {n : ℕ} (b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)
    (σ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(∑ i, pd i (fun y => f y * b y i) x)
    + (1 / 2) * (∑ i, ∑ j, pd j (pd i (fun y => diffusion σ y i j * f y)) x)

theorem main : ∀ (n : ℕ) (b : EuclideanSpace ℝ (Fin n) → Fin n → ℝ)
    (σ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (_hb : ∀ i, ContDiff ℝ ∞ (fun x => b x i))
    (_hσ : ∀ i j, ContDiff ℝ ∞ (fun x => σ x i j)),
    ((∀ f h : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        ContDiff ℝ ∞ h → HasCompactSupport h →
        ∫ x, f x * dualGen b σ h x = ∫ x, h x * dualGen b σ f x) ↔
      (∀ x i, b x i = (1 / 2) * (∑ j, pd j (fun y => diffusion σ y i j) x))) ∧
    ((∀ x i, b x i = (1 / 2) * (∑ j, pd j (fun y => diffusion σ y i j) x)) →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        ∫ x, f x * dualGen b σ f x ≤ 0) := by
  sorry

end OMA.S_mo_382923
