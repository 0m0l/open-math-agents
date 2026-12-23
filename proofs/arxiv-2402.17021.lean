import OMAStatements.S_arxiv_2402_17021

-- Idea: one local pair lemma (clear the 2x denominator, solve for the root and s, get y = xPQ by
-- nlinarith, linear_combination for the closed forms), then tauto on the two instances.

open OMA.S_arxiv_2402_17021 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2402_17021.main := by
  intro q u v w r α β γ δ hq0 hq1 _ hw hr hα hβ hγ hδ
  have L (x y P Q : ℝ) (_ : 0 < x) (_ : 0 ≤ y) (_ : 0 < P) (_ : 0 < Q) (_ : Q < 1) :
      (kappa 1 q x y = P ∧ kappa (-1) q x y = -Q) ↔
      (x = (1 - q) / ((1 - Q) * (1 + P)) ∧ y = P * Q * (1 - q) / ((1 - Q) * (1 + P))) := by
    have hD : 0 < (1 - Q) * (1 + P) := by nlinarith
    have hR := Real.sq_sqrt (by positivity : 0 ≤ (1 - q - x + y) ^ 2 + 4 * x * y)
    simp only [kappa, one_mul, neg_one_mul, div_eq_iff (by positivity : 2 * x ≠ 0), eq_div_iff hD.ne']
    constructor
    · rintro ⟨h1, h2⟩
      have e : √((1 - q - x + y) ^ 2 + 4 * x * y) = x * (P + Q) := by linarith
      have hs : 1 - q - x + y = x * (P - Q) := by linarith
      rw [e, hs] at hR
      obtain rfl : y = x * P * Q := by nlinarith
      exact ⟨by linear_combination -hs, by linear_combination -P * Q * hs⟩
    · rintro ⟨h1, h2⟩
      rw [← h1] at h2
      obtain rfl : y = x * P * Q := by nlinarith
      rw [show 1 - q - x + x * P * Q = x * (P - Q) by linear_combination -h1,
        show (x * (P - Q)) ^ 2 + 4 * x * (x * P * Q) = (x * (P + Q)) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
      constructor <;> ring
  rw [Real.rpow_add hq0, Real.rpow_add hq0]
  have := L β δ (q ^ v) _ hβ hδ (by positivity) (by positivity) (Real.rpow_lt_one hq0.le hq1 hw)
  have := L α γ (q ^ u) _ hα hγ (by positivity) (by positivity) (Real.rpow_lt_one hq0.le hq1 hr)
  tauto
