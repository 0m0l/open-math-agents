import OMAReductions.R_wp_selberg_s_orthogonality_conjecture_R2

/-!
Splits `wp-selberg-s-orthogonality-conjecture.R2.H3` (Selberg orthogonality for pairs of distinct
primitive Selberg series) into self-dual (real prime-coefficient) pairs versus pairs where at least
one factor has a non-real prime coefficient.
-/

open OMA.S_wp_selberg_s_orthogonality_conjecture

namespace OMA.R_wp_selberg_s_orthogonality_conjecture_R2_H3_R1

/-- Selberg orthogonality for distinct primitive pairs whose prime coefficients are all real. -/
def H1 : Prop :=
  ∀ F G : SelbergSeries, Primitive F → Primitive G → ¬ sameSeries F.value G.value →
    (∀ p : ℕ, p.Prime → (F.coefficient p).im = 0) →
    (∀ p : ℕ, p.Prime → (G.coefficient p).im = 0) →
    ∃ C : ℝ, ∀ x : ℕ, 2 ≤ x → ‖primeCorrelation F G x‖ ≤ C

/-- Selberg orthogonality when at least one primitive series has a non-real prime coefficient. -/
def H2 : Prop :=
  ∀ F G : SelbergSeries, Primitive F → Primitive G → ¬ sameSeries F.value G.value →
    ((∃ p : ℕ, p.Prime ∧ (F.coefficient p).im ≠ 0) ∨
     (∃ p : ℕ, p.Prime ∧ (G.coefficient p).im ≠ 0)) →
    ∃ C : ℝ, ∀ x : ℕ, 2 ≤ x → ‖primeCorrelation F G x‖ ≤ C

theorem main : H1 → H2 → OMA.R_wp_selberg_s_orthogonality_conjecture_R2.H3 := by
  intro h1 h2 F G hF hG hne
  by_cases hFr : ∀ p : ℕ, p.Prime → (F.coefficient p).im = 0
  · by_cases hGr : ∀ p : ℕ, p.Prime → (G.coefficient p).im = 0
    · exact h1 F G hF hG hne hFr hGr
    · push Not at hGr
      exact h2 F G hF hG hne (Or.inr hGr)
  · push Not at hFr
    exact h2 F G hF hG hne (Or.inl hFr)

end OMA.R_wp_selberg_s_orthogonality_conjecture_R2_H3_R1
