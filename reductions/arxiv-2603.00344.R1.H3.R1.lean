import OMAReductions.R_arxiv_2603_00344_R1
import Mathlib

/-!
Positivity of the action integral. A strict subcritical tilt exists
at some point of the generating function. The derivative is bounded
away from zero on the feasible set, giving an integrable majorant.
-/

namespace OMA.R_arxiv_2603_00344_R1_H3_R1
open OMA.S_arxiv_2603_00344 Finset Filter MeasureTheory
open scoped ENNReal Topology Classical

/-- A strict generating function inequality and a derivative lower bound. -/
def H1 : Prop := ∀ μ : PMF ℕ,
    (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤ → 1 < (∑' k : ℕ, (k : ℝ≥0∞) * μ k) →
    (μ 0 ≠ 0 ∨ μ 1 ≠ 0) →
    let f (z : ℝ) := ∑' k : ℕ, (μ k).toReal * z^k
    let g (z : ℝ) := ∑' k : ℕ, (μ k).toReal * k * z^(k-1)
    (∃ z : ℝ, 0 ≤ z ∧ z < 1 ∧ f z < z ∧ g z < 1) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℝ, 0 ≤ z → z < 1 → f z ≤ z → c ≤ g z

/-- The pointwise tilt has positive integral by comparison with the
integrable Cauchy kernel. -/
def H2 : Prop := ∀ f g : ℝ → ℝ, (∀ z : ℝ, 0 ≤ z → 0 ≤ f z) →
    ((∃ z : ℝ, 0 ≤ z ∧ z < 1 ∧ f z < z ∧ g z < 1) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℝ, 0 ≤ z → z < 1 → f z ≤ z → c ≤ g z) →
    0 < ∫ x in Set.Ici (0:ℝ), sSup {t : ℝ | 0 ≤ t ∧ ∃ z : ℝ, 0 ≤ z ∧ z < 1 ∧
      Real.exp t * f z ≤ z ∧ Real.exp ((1+x^2)*t) * g z ≤ 1}

/-- Comparison for loops surviving the first scale but failing the next one. -/
def H3 : Prop := ∀ μ : PMF ℕ,
    (∑' k : ℕ, (k : ℝ≥0∞) * μ k) < ⊤ → 1 < (∑' k : ℕ, (k : ℝ≥0∞) * μ k) →
    (μ 0 ≠ 0 ∨ μ 1 ≠ 0) →
    let f (z : ℝ) := ∑' k : ℕ, (μ k).toReal * z^k
    let g (z : ℝ) := ∑' k : ℕ, (μ k).toReal * k * z^(k-1)
    let A := ∫ x in Set.Ici (0:ℝ), sSup {t : ℝ | 0 ≤ t ∧ ∃ z : ℝ, 0 ≤ z ∧ z < 1 ∧
      Real.exp t * f z ≤ z ∧ Real.exp ((1+x^2)*t) * g z ≤ 1}
    0 < A → ∀ u : ℝ, 0 < u → u^3 < A →
    let R (n : ℕ) := annealedReturn μ (2*n)
    let t (n : ℕ) := (2 * (n:ℝ))^((1:ℝ)/3)
    ∃ G : ℝ → ℕ → ℝ, (∀ n, G 0 n = R n) ∧
    (∀ a : ℝ, 0 < a → ∀ᶠ n in atTop, G a n ≤ Real.exp (-(a^2/2) * t n)) ∧
    ∀ a b : ℝ, 0 ≤ a → a < b → ∀ᶠ n in atTop,
      G a n ≤ G b n + Real.exp (-(a^2/2 + u^3/b) * t n)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2603_00344_R1.H3 := by
  intro pgf action loops μ hm hs h01 f g A
  have pos : 0 < A := action f g (fun z hz => tsum_nonneg fun k => by positivity) (pgf μ hm hs h01)
  exact ⟨pos,loops μ hm hs h01 pos⟩

end OMA.R_arxiv_2603_00344_R1_H3_R1
