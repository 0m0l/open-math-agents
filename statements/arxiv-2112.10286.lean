import Mathlib

/-!
# Uniform Continuity Estimates for the Leading Reconstruction Kernel `Ψ_l` (arXiv:2112.10286)

Source: https://arxiv.org/abs/2112.10286
Paper: Resolution of 2D reconstruction of functions with nonsmooth edges from discrete Radon
transform data
Claim formalized: Lemma `\ref{lem:Psi-cont}` (equation `\eqref{Psi-cont}`), giving the three
uniform continuity bounds for
`Ψ_l(α̃, p̂, q) = ∑_{j ∈ ℤ} K(p̂ - j) g_l(α̃, j - q)`
where
`g_l(α̃, s) = A₀ ∫_ℝ (∫_0^{H_0(α̃ + θ)} w(s - (R₀/2) θ² - t) dt) dθ`:
1. `|Ψ_l(α̃ + Δα̃, p̂, q) - Ψ_l(α̃, p̂, q)| ≤ C₁ |Δα̃|^γ`,
2. `|Ψ_l(α̃, p̂ + Δp̂, q) - Ψ_l(α̃, p̂, q)| ≤ C₂ |Δp̂|^μ` (for any `0 < μ < 1`),
3. `|Ψ_l(α̃, p̂, q + Δq) - Ψ_l(α̃, p̂, q)| ≤ C₃ |Δq|`,
uniformly for all `α̃, p̂, q ∈ ℝ` and all perturbations `|Δ| ≤ δ₀` (hence in particular as
`Δ → 0` uniformly on bounded sets of `(p̂, q)` and all `α̃ ∈ ℝ`).

Conventions mapped to Mathlib:
- `gL A0 R0 H0 w α s := A0 * ∫ θ : ℝ, ∫ t in (0 : ℝ)..H0 (α + θ), w (s - (R0 / 2) * θ ^ 2 - t)`
  implements `\eqref{gpm-fn-lt}` with `A0 = Δf(x₀) R₀`.
- `psiL K A0 R0 H0 w α p q := ∑' j : ℤ, K (p - j) * gL A0 R0 H0 w α (j - q)` implements
  `\eqref{frst-sub}` with `K = Hκ'`.
- `H0` satisfies conditions `H1` (`∀ u, |H0 u| ≤ M_H`) and `H2`
  (`∀ u h, |H0 (u + h) - H0 u| ≤ L_H * |h|^γ`, `0 < γ ≤ 1`).
- `w` is compactly supported (`∀ x, B < |x| → w x = 0`), bounded (`∀ x, |w x| ≤ M_w`), and
  Lipschitz (`∀ x y, |w x - w y| ≤ L_w * |x - y|`), hence continuous.
- `K` satisfies the decay `∀ t, |K t| ≤ C_K / (1 + t²)` and the Hölder-Zygmund bound
  `\eqref{hphi}` from the proof of Lemma `\ref{lem:Psi-cont}`:
  for `|Δt| ≤ δ₀`, `|K (t + Δt) - K t| ≤ c₁ * (if c₂ ≤ |t| then |Δt| / (1 + t²) else |Δt|^μ)`.

Not stated: We do not formalize the pseudodifferential/Hölder-Zygmund theorem from Abels
implying `\eqref{hphi}` for `Hκ'`, the asymptotic decay Lemma `\ref{lem:Psi-asympt}`, or
the main reconstruction theorem `\ref{main-res}`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2112_10286

/-- Leading edge profile `g_l(α̃, s)` from equation `\eqref{gpm-fn-lt}`. -/
noncomputable def gL (A0 R0 : ℝ) (H0 w : ℝ → ℝ) (α s : ℝ) : ℝ :=
  A0 * ∫ θ : ℝ, ∫ t in (0 : ℝ)..H0 (α + θ), w (s - (R0 / 2) * θ ^ 2 - t)

/-- Leading reconstruction kernel `Ψ_l(α̃, p̂, q)` from equation `\eqref{frst-sub}`. -/
noncomputable def psiL (K : ℝ → ℝ) (A0 R0 : ℝ) (H0 w : ℝ → ℝ) (α p q : ℝ) : ℝ :=
  ∑' j : ℤ, K (p - (j : ℝ)) * gL A0 R0 H0 w α ((j : ℝ) - q)

theorem main :
    ∀ (K H0 w : ℝ → ℝ) (A0 R0 M_H L_H γ B M_w L_w C_K c₁ c₂ μ δ₀ : ℝ),
      0 < R0 → 0 ≤ M_H → 0 ≤ L_H → 0 < γ → γ ≤ 1 →
      0 ≤ B → 0 ≤ M_w → 0 ≤ L_w → 0 ≤ C_K → 0 ≤ c₁ → 0 ≤ c₂ →
      0 < μ → μ < 1 → 0 < δ₀ → δ₀ ≤ 1 →
      Continuous H0 →
      (∀ u : ℝ, |H0 u| ≤ M_H) →
      (∀ u h : ℝ, |H0 (u + h) - H0 u| ≤ L_H * |h| ^ γ) →
      (∀ x : ℝ, B < |x| → w x = 0) →
      (∀ x : ℝ, |w x| ≤ M_w) →
      (∀ x y : ℝ, |w x - w y| ≤ L_w * |x - y|) →
      (∀ t : ℝ, |K t| ≤ C_K / (1 + t ^ 2)) →
      (∀ t Δt : ℝ, |Δt| ≤ δ₀ →
        |K (t + Δt) - K t| ≤
          if c₂ ≤ |t| then c₁ * |Δt| / (1 + t ^ 2) else c₁ * |Δt| ^ μ) →
      ∃ C₁ C₂ C₃ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
        (∀ α p q Δα : ℝ, |Δα| ≤ δ₀ →
          |psiL K A0 R0 H0 w (α + Δα) p q - psiL K A0 R0 H0 w α p q| ≤ C₁ * |Δα| ^ γ) ∧
        (∀ α p q Δp : ℝ, |Δp| ≤ δ₀ →
          |psiL K A0 R0 H0 w α (p + Δp) q - psiL K A0 R0 H0 w α p q| ≤ C₂ * |Δp| ^ μ) ∧
        (∀ α p q Δq : ℝ, |Δq| ≤ δ₀ →
          |psiL K A0 R0 H0 w α p (q + Δq) - psiL K A0 R0 H0 w α p q| ≤ C₃ * |Δq|) := by
  sorry

end OMA.S_arxiv_2112_10286
