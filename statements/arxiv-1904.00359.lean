import Mathlib

/-!
# Factorization and Holder estimates for discrete tent spaces

Source: https://arxiv.org/abs/1904.00359 (`main.tex`, Proposition `\ref{factor}`
and its proof identities for $T^p_\infty(Z)$ and $T^\infty_q(Z)$, Section 2.2).

For an $r$-lattice $Z = \{a_k\}$ in the unit ball $\mathbb{B}_n$, Koranyi
approach regions $\Gamma(\xi)$, Carleson tents $T(B)$ over boundary balls $B$
on the sphere $\mathbb{S}_n$, and exponents $0 < p, p_1, p_2, q, q_1, q_2 < \infty$
satisfying $1/p_1 + 1/p_2 = 1/p$ and $1/q_1 + 1/q_2 = 1/q$, Proposition
`\ref{factor}` asserts $T^p_q(Z) = T^{p_1}_{q_1}(Z) \cdot T^{p_2}_{q_2}(Z)$.
Its proof states the exact endpoint factorizations
$$T^p_\infty(Z) = T^{p_1}_\infty(Z) \cdot T^{p_2}_\infty(Z), \qquad
  T^\infty_q(Z) = T^\infty_{q_1}(Z) \cdot T^\infty_{q_2}(Z),$$
and uses Holder's inequality for the forward inclusion
$T^{p_1}_{q_1}(Z) \cdot T^{p_2}_{q_2}(Z) \subseteq T^p_q(Z)$.

Conventions mapped to Mathlib:
- `(Ω, σ)` is an arbitrary measurable space with measure `σ` (abstracting
  $(\mathbb{S}_n, \sigma)$).
- `κ` is a countable index type (abstracting the $r$-lattice $Z = \{a_k\}$),
  `Γ : Ω → Set κ` gives measurable cone memberships `∀ k, MeasurableSet {ξ | k ∈ Γ ξ}`.
- `ι` indexes boundary balls `B`, with tent subsets `T : ι → Set κ`, weights
  `w : κ → ℝ≥0∞` (abstracting $(1 - |a_k|^2)^n$), and positive finite measures
  `σB : ι → ℝ≥0∞` (abstracting $\sigma(B)$).
- `tentQuasinorm`, `tentPInfQuasinorm`, and `tentInfQQuasinorm` formalize the
  discrete tent-space quasinorms in `ℝ≥0∞` using `tsum`, `iSup`, and `lintegral`.
- `main` proves:
  1. the Holder bound and exact membership factorization for `T^p_\infty`;
  2. the Holder bound and exact membership factorization for `T^\infty_q`;
  3. the forward Holder bound `‖α · β‖_{T^p_q} ≤ ‖α‖_{T^{p₁}_{q₁}} · ‖β‖_{T^{p₂}_{q₂}}`
     (hence `T^{p₁}_{q₁} · T^{p₂}_{q₂} ⊆ T^p_q`).

Not stated: the reverse inclusion $T^p_q(Z) \subseteq T^{p_1}_{q_1}(Z) \cdot
T^{p_2}_{q_2}(Z)$, which relies on the stopping-time / Carleson duality
factorization `\eqref{infinf}` ($T^p_q = T^p_\infty \cdot T^\infty_q$), nor the
main boundedness/compactness theorems for $J_b$.

Credit: @yhay81
-/

namespace OMA.S_arxiv_1904_00359

open MeasureTheory
open scoped ENNReal
open scoped Classical

/-- Discrete tent-space quasinorm $\| \lambda \|_{T^p_q(Z)}$ in `ℝ≥0∞`. -/
noncomputable def tentQuasinorm {Ω κ : Type} [MeasurableSpace Ω] (σ : Measure Ω)
    (Γ : Ω → Set κ) (p q : ℝ) (lam : κ → ℂ) : ℝ≥0∞ :=
  (∫⁻ ξ, (∑' k : κ, if k ∈ Γ ξ then ‖lam k‖ₑ ^ q else 0) ^ (p / q) ∂σ) ^ (1 / p)

/-- Discrete tent-space quasinorm $\| \lambda \|_{T^p_\infty(Z)}$ in `ℝ≥0∞`. -/
noncomputable def tentPInfQuasinorm {Ω κ : Type} [MeasurableSpace Ω] (σ : Measure Ω)
    (Γ : Ω → Set κ) (p : ℝ) (lam : κ → ℂ) : ℝ≥0∞ :=
  (∫⁻ ξ, (⨆ k : κ, if k ∈ Γ ξ then ‖lam k‖ₑ else 0) ^ p ∂σ) ^ (1 / p)

/-- Discrete Carleson tent-space quasinorm $\| \lambda \|_{T^\infty_q(Z)}$ in `ℝ≥0∞`. -/
noncomputable def tentInfQQuasinorm {ι κ : Type} (T : ι → Set κ) (w : κ → ℝ≥0∞)
    (σB : ι → ℝ≥0∞) (q : ℝ) (lam : κ → ℂ) : ℝ≥0∞ :=
  (⨆ i : ι, (∑' k : κ, if k ∈ T i then ‖lam k‖ₑ ^ q * w k else 0) / σB i) ^ (1 / q)

theorem main :
    ∀ (Ω κ ι : Type) [MeasurableSpace Ω] [Countable κ]
      (σ : Measure Ω) (Γ : Ω → Set κ) (_hΓ : ∀ k : κ, MeasurableSet {ξ : Ω | k ∈ Γ ξ})
      (T : ι → Set κ) (w : κ → ℝ≥0∞) (σB : ι → ℝ≥0∞)
      (_hσB : ∀ i : ι, σB i ≠ 0 ∧ σB i ≠ ⊤)
      (p p₁ p₂ q q₁ q₂ : ℝ)
      (_hp : 0 < p) (_hp₁ : 0 < p₁) (_hp₂ : 0 < p₂)
      (_hq : 0 < q) (_hq₁ : 0 < q₁) (_hq₂ : 0 < q₂)
      (_hpeq : 1 / p₁ + 1 / p₂ = 1 / p)
      (_hqeq : 1 / q₁ + 1 / q₂ = 1 / q),
      (∀ α β : κ → ℂ,
        tentPInfQuasinorm σ Γ p (fun k => α k * β k) ≤
          tentPInfQuasinorm σ Γ p₁ α * tentPInfQuasinorm σ Γ p₂ β) ∧
      (∀ lam : κ → ℂ,
        tentPInfQuasinorm σ Γ p lam < ⊤ ↔
          ∃ α β : κ → ℂ, (∀ k, lam k = α k * β k) ∧
            tentPInfQuasinorm σ Γ p₁ α < ⊤ ∧ tentPInfQuasinorm σ Γ p₂ β < ⊤) ∧
      (∀ α β : κ → ℂ,
        tentInfQQuasinorm T w σB q (fun k => α k * β k) ≤
          tentInfQQuasinorm T w σB q₁ α * tentInfQQuasinorm T w σB q₂ β) ∧
      (∀ lam : κ → ℂ,
        tentInfQQuasinorm T w σB q lam < ⊤ ↔
          ∃ α β : κ → ℂ, (∀ k, lam k = α k * β k) ∧
            tentInfQQuasinorm T w σB q₁ α < ⊤ ∧ tentInfQQuasinorm T w σB q₂ β < ⊤) ∧
      (∀ α β : κ → ℂ,
        tentQuasinorm σ Γ p q (fun k => α k * β k) ≤
          tentQuasinorm σ Γ p₁ q₁ α * tentQuasinorm σ Γ p₂ q₂ β) := by sorry

end OMA.S_arxiv_1904_00359
