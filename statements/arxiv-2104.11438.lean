import Mathlib

/-!
# Maximal Partial-Sum Tail Bound for Martingale Difference Arrays

Source: https://arxiv.org/abs/2104.11438 (Lemma 1, `\label{lem1}`)
Credit: @yhay81

Claim: Let `0 ≤ τ₁ n < τ₂ n ≤ 1` (possibly depending on `n`), let `r n` be a real scaling
sequence with `r_n^2 (⌊n τ₂ n⌋ - ⌊n τ₁ n⌋) h_n → 0`, and let `{M_{n,i}}_{i=1}^n` be a
`d`-dimensional martingale difference array with `E[‖M_{n,i}‖^2] ≤ C h_n`. If random indices
`k_n, ℓ_n` satisfy `⌊n τ₁ n⌋ < k_n ≤ ⌊n τ₂ n⌋` and `⌊n τ₁ n⌋ ≤ ℓ_n < ⌊n τ₂ n⌋` on measurable
events `A_n` with `P(A_n) → 1`, then both
`r_n ‖∑_{i = ⌊n τ₁ n⌋ + 1}^{k_n} M_{n,i}‖` and `r_n ‖∑_{i = ℓ_n + 1}^{⌊n τ₂ n⌋} M_{n,i}‖`
converge to `0` in probability as `n → ∞`.

Conventions:
- The ambient vector space is `EuclideanSpace ℝ (Fin d)` for any `d : ℕ`.
- The paper writes that `{M_i}_{i=1}^n` is a martingale while applying Burkholder's inequality
  to its partial sums; in standard terminology this means a martingale difference sequence,
  formalized here as `StronglyMeasurable[ℱ n i] (M n i)`, `MemLp (M n i) 2 P`, and
  `P[M n i | ℱ n (i - 1)] =ᵐ[P] 0` for `1 ≤ i ≤ n` with respect to a filtration `ℱ n`.
- Allowing `M`, `ℱ`, `τ₁`, `τ₂`, and `h` to depend on `n` matches the paper's high-frequency
  asymptotic applications with step size `h = h_n`.
- Nonnegativity `0 ≤ C` and `∀ n, 0 ≤ h n` are stated explicitly, and `|r n|` is used in place
  of `r_n` so negative scalings are also covered.
- Convergence in probability `o_p(1)` is stated as
  `∀ ε > 0, Tendsto (fun n => P {ω | ε < |r n| * ‖...‖}) atTop (nhds 0)`.
- Not stated here: the change-point test statistics and their asymptotic results (Theorems 1-6),
  which depend on diffusion-process model assumptions `[C1]-[C6]`, `[D6]`, `[E1]-[E3]`, `[H3]`.
-/

namespace OMA.S_arxiv_2104_11438

open Filter MeasureTheory

theorem main :
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P]
      (d : ℕ)
      (ℱ : ℕ → Filtration ℕ mΩ)
      (M : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d))
      (τ₁ τ₂ r h : ℕ → ℝ) (C : ℝ)
      (k ℓ : ℕ → Ω → ℕ)
      (A : ℕ → Set Ω),
      (∀ n, 0 ≤ τ₁ n ∧ τ₁ n < τ₂ n ∧ τ₂ n ≤ 1) →
      0 ≤ C →
      (∀ n, 0 ≤ h n) →
      Tendsto (fun n : ℕ =>
        (r n) ^ 2 * ((⌊(n : ℝ) * τ₂ n⌋₊ : ℝ) - (⌊(n : ℝ) * τ₁ n⌋₊ : ℝ)) * h n)
        atTop (nhds 0) →
      (∀ n i, 1 ≤ i → i ≤ n → StronglyMeasurable[ℱ n i] (M n i)) →
      (∀ n i, 1 ≤ i → i ≤ n → MemLp (M n i) 2 P) →
      (∀ n i, 1 ≤ i → i ≤ n → P[M n i | ℱ n (i - 1)] =ᵐ[P] 0) →
      (∀ n i, 1 ≤ i → i ≤ n → ∫ ω, ‖M n i ω‖ ^ 2 ∂P ≤ C * h n) →
      (∀ n, MeasurableSet (A n)) →
      Tendsto (fun n => P (A n)) atTop (nhds 1) →
      (∀ n ω, ω ∈ A n → ⌊(n : ℝ) * τ₁ n⌋₊ < k n ω ∧ k n ω ≤ ⌊(n : ℝ) * τ₂ n⌋₊) →
      (∀ n ω, ω ∈ A n → ⌊(n : ℝ) * τ₁ n⌋₊ ≤ ℓ n ω ∧ ℓ n ω < ⌊(n : ℝ) * τ₂ n⌋₊) →
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun n : ℕ =>
          P {ω | ε < |r n| *
            ‖∑ i ∈ Finset.Icc (⌊(n : ℝ) * τ₁ n⌋₊ + 1) (k n ω), M n i ω‖})
          atTop (nhds 0)) ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun n : ℕ =>
          P {ω | ε < |r n| *
            ‖∑ i ∈ Finset.Icc (ℓ n ω + 1) ⌊(n : ℝ) * τ₂ n⌋₊, M n i ω‖})
          atTop (nhds 0)) := by
  sorry

end OMA.S_arxiv_2104_11438
