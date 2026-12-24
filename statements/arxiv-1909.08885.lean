import Mathlib

/-!
# Blow-up for Strauss type wave equation with damping and potential

Source: Wei Dai, Hideo Kubo, Motohiro Sobajima, *Blow-up for Strauss type wave equation
with damping and potential*, Lemma 2.2 (label le:Q_d), Section 2.
https://arxiv.org/abs/1909.08885
Credit: @pankajarm

What is stated: Lemma 2.2. For the self-similar ansatz
Φ_β(t, r; λ) = (t + r + λ)^(-β) φ(2r/(t + r + λ)) with λ ≥ 0, Φ_β solves the radial equation
(2.4) ∂_t²Φ - A r⁻¹ ∂_tΦ - ∂_r²Φ - (n - 1 + 2ρ) r⁻¹ ∂_rΦ = 0 on the region
t > 0, 0 < r < t + λ (the set Q_λ of the paper, with the paper's t > 0, r > 0) if and only if
φ solves the hypergeometric equation
z(1 - z)φ'' + (γ - (α + β + 1)z)φ' - αβφ = 0 on 0 < z < 1, where
α = (n + A - 1 + 2ρ)/2 and γ = n - 1 + 2ρ.
Reading choices: n is a natural number, A, ρ, β, λ are real (ρ enters only through
γ, so no relation between ρ and the potential B is needed); φ is assumed twice
differentiable on (0, 1), with derivatives φ1 and φ2 given as hypotheses; partial
derivatives are the one-variable derivatives `deriv` in t (r fixed) and in r (t fixed);
powers are real powers of the positive base t + r + λ.
Asks left out: none for this lemma (the companion Corollary 2.3 on the Gauss
hypergeometric solution is not stated).
How it is settled: proved by the chain-rule computation of the paper, in the proof file.
-/

namespace OMA.S_arxiv_1909_08885

/-- The ansatz `Φ_β(t, r; λ) = (t + r + λ)^(-β) φ(2r/(t + r + λ))`. -/
noncomputable def Phi (β lam : ℝ) (φ : ℝ → ℝ) (t r : ℝ) : ℝ :=
  (t + r + lam) ^ (-β) * φ (2 * r / (t + r + lam))

theorem main : ∀ (n : ℕ) (A ρ β lam : ℝ) (φ φ1 φ2 : ℝ → ℝ), 0 ≤ lam →
    (∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ1 z) z) →
    (∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ1 (φ2 z) z) →
    ((∀ t r : ℝ, 0 < t → 0 < r → r < t + lam →
        deriv (fun s => deriv (fun s' => Phi β lam φ s' r) s) t
          - A / r * deriv (fun s => Phi β lam φ s r) t
          - deriv (fun s => deriv (fun s' => Phi β lam φ t s') s) r
          - ((n : ℝ) - 1 + 2 * ρ) / r * deriv (fun s => Phi β lam φ t s) r = 0) ↔
      (∀ z ∈ Set.Ioo (0 : ℝ) 1,
        z * (1 - z) * φ2 z
          + (((n : ℝ) - 1 + 2 * ρ) - (((n : ℝ) + A - 1 + 2 * ρ) / 2 + β + 1) * z) * φ1 z
          - ((n : ℝ) + A - 1 + 2 * ρ) / 2 * β * φ z = 0)) := by
  sorry

end OMA.S_arxiv_1909_08885
