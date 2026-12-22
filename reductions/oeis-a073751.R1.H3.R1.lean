import OMAReductions.R_oeis_a073751_R1

namespace OMA.R_oeis_a073751_R1_H3_R1

open ArithmeticFunction

/-- Large-exponent regime `1 ≤ ε`: `(p^(1+ε) - p) * σ(p^a) ≥ (p^2 - p) * 1 ≥ 2 > 1` for every prime `p`. -/
def H1 : Prop :=
  ∀ (ε : ℝ), 1 ≤ ε → ∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q →
    ((p : ℝ) ^ (1 + ε) - p) * (sigma 1 (p ^ a) : ℝ) = 1 →
    ((q : ℝ) ^ (1 + ε) - q) * (sigma 1 (q ^ b) : ℝ) = 1 → False

/-- Remaining small-exponent regime `0 < ε < 1`. -/
def H2 : Prop :=
  ∀ (ε : ℝ), 0 < ε → ε < 1 → ∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q →
    ((p : ℝ) ^ (1 + ε) - p) * (sigma 1 (p ^ a) : ℝ) = 1 →
    ((q : ℝ) ^ (1 + ε) - q) * (sigma 1 (q ^ b) : ℝ) = 1 → False

theorem main : H1 → H2 → OMA.R_oeis_a073751_R1.H3 := by
  intro h1 h2 ε hpos p q a b hp hq hpq hep heq
  by_cases hge : 1 ≤ ε
  · exact h1 ε hge p q a b hp hq hpq hep heq
  · exact h2 ε hpos (by linarith) p q a b hp hq hpq hep heq

end OMA.R_oeis_a073751_R1_H3_R1
