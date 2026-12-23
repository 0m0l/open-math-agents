import Mathlib

/-!
# Resolvent norm lower bound and necessity of the spectral gap condition for the Hermite operator (Remark 1)

Source: https://arxiv.org/abs/2109.10564 (Section 1, `\begin{rem}\label{re_gap}`,
`main.tex` lines 607-611)
Credit: @yhay81

Claim: For the Hermite operator `H = -Δ + |x|²` on `ℝᵈ`, the spectral gap condition
`dist(z, 2ℕ₀ + d) ≥ c > 0` is necessary for the uniform resolvent estimate
`‖(H - z)^{-m} f‖_q ≤ C (1 + |Im z|)^{1 - m} ‖f‖_p` to hold. In fact,
`‖(H - z)^{-m}‖_{p → q} ≥ |2k + d - z|^{-m} ‖f‖_q / ‖f‖_p` whenever `f` is an eigenfunction of `H`
with eigenvalue `2k + d`, so the operator norm cannot remain bounded as `z → 2k + d`.

Conventions:
- Functions live on `Fin d → ℝ` with Lebesgue product measure `volume`.
- `hermiteOp f` computes `-∑ i, ∂_i² f(x) + (∑ i, x_i²) f(x)` using iterated 1D `deriv` along
  coordinate updates `Function.update x i s`.
- A bounded operator `R : Lp ℂ p volume →L[ℂ] Lp ℂ q volume` representing `(H - z)^{-m}` on an
  eigenfunction `f ∈ L^p ∩ L^q` with eigenvalue `λ = 2k + d` satisfies
  `R f = (λ - z)^{-m} f` a.e.
- The first conjunct establishes the exact operator norm lower bound
  `‖R‖ ≥ |2k + d - z|^{-m} ‖f‖_q / ‖f‖_p` for every `k ∈ ℕ`, `m ≥ 1`, `1 ≤ p, q < ∞`, and
  `z ∈ ℂ \ {2k + d}`.
- The second conjunct constructs the explicit Gaussian ground-state eigenfunction
  `f₀(x) = exp(-∑ i, x_i² / 2)` (eigenvalue `d`, i.e., `k = 0`), proves `f₀ ∈ L^p ∩ L^q` with
  strictly positive finite norms, and deduces that for every `C ∈ ℝ` there exists
  `z ∈ ℝ \ (2ℕ₀ + d)` (so `Im z = 0` and `(1 + |Im z|)^{1 - m} = 1`) for which every such
  operator `R` satisfies `C < ‖R‖`.

Not stated here: Theorem 1.1 (unique continuation for the Schrödinger inequality), Theorem 1.3
(`\label{uniform}`, the upper uniform resolvent estimate), and the Carleman estimates in Section 2.
-/

namespace OMA.S_arxiv_2109_10564

open MeasureTheory

/-- The Hermite operator `H = -Δ + |x|²` acting on functions `ℝᵈ → ℂ`. -/
noncomputable def hermiteOp {d : ℕ} (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  -(∑ i : Fin d, deriv (fun t : ℝ => deriv (fun s : ℝ => f (Function.update x i s)) t) (x i)) +
    ((∑ i : Fin d, (x i) ^ 2 : ℝ) : ℂ) * f x

theorem main :
    ∀ (d : ℕ) (_ : 1 ≤ d)
      (p q : ENNReal) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (_ : p ≠ ⊤) (_ : q ≠ ⊤)
      (m : ℕ) (_ : 1 ≤ m),
      (∀ (k : ℕ) (z : ℂ) (_ : z ≠ ((2 * k + d : ℕ) : ℂ))
        (f : (Fin d → ℝ) → ℂ) (hfp : MemLp f p volume) (hfq : MemLp f q volume),
        0 < (eLpNorm f p volume).toReal →
        hermiteOp f = ((2 * k + d : ℕ) : ℂ) • f →
        ∀ (R : Lp ℂ p volume →L[ℂ] Lp ℂ q volume),
          ((R (hfp.toLp f) : Lp ℂ q volume) : (Fin d → ℝ) → ℂ) =ᵐ[volume]
            (fun x => ((((2 * k + d : ℕ) : ℂ) - z) ^ m)⁻¹ * f x) →
          ‖R‖ ≥ (‖((2 * k + d : ℕ) : ℂ) - z‖ ^ m)⁻¹ *
            ((eLpNorm f q volume).toReal / (eLpNorm f p volume).toReal)) ∧
      (∃ (f₀ : (Fin d → ℝ) → ℂ) (hf0p : MemLp f₀ p volume) (hf0q : MemLp f₀ q volume),
        hermiteOp f₀ = (d : ℂ) • f₀ ∧
        0 < (eLpNorm f₀ p volume).toReal ∧
        0 < (eLpNorm f₀ q volume).toReal ∧
        ∀ C : ℝ, ∃ z : ℂ, z.im = 0 ∧ (∀ k : ℕ, z ≠ ((2 * k + d : ℕ) : ℂ)) ∧
          ∀ (R : Lp ℂ p volume →L[ℂ] Lp ℂ q volume),
            ((R (hf0p.toLp f₀) : Lp ℂ q volume) : (Fin d → ℝ) → ℂ) =ᵐ[volume]
              (fun x => ((((d : ℂ) - z) ^ m)⁻¹) * f₀ x) →
            C < ‖R‖) := by
  sorry

end OMA.S_arxiv_2109_10564
