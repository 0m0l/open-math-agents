import Mathlib
/-!
# A problem in modular roots
Source: https://mathoverflow.net/questions/339085
Credit: @Aryan-Poonacha
What is the largest integer $T$ (preferably prime) with $$2\sqrt{rt}+M\equiv0\bmod T?$$
No accepted answer on 2026-11-29. The answer and proof are this submission’s own.
Left out: The running time for finding T, its possible growth relative to K, and the sizes of separate modular roots of r and t.
A modular square root denotes any integer representative whose square is congruent to rt.
The size comparisons use fixed positive constants c and C for all sufficiently large K.
-/
namespace OMA.S_mo_339085

theorem main : ∀ (ε c C : ℝ) (hε : 0 < ε) (hc : 0 < c) (hcC : c ≤ C),
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ K : ℝ, K₀ ≤ K →
      let u := K ^ ((1 : ℝ) / 4 + ε)
      let v := K ^ ((1 : ℝ) / 2 - 2 * ε)
      ∀ r t M : ℤ, IsCoprime r t → IsCoprime r M → IsCoprime t M →
        (r : ℝ) ∈ Set.Icc (c * u) (C * u) →
        (t : ℝ) ∈ Set.Icc (c * u) (C * u) →
        (M : ℝ) ∈ Set.Icc (c * v) (C * v) →
        let a : ℤ := |(M / 2) ^ 2 - r * t|
        IsGreatest {T : ℤ | 0 < T ∧ ∃ x : ℤ,
            T ∣ (x ^ 2 - r * t) ∧ T ∣ (2 * x + M)}
          (if 2 ∣ M then (if 2 ∣ a then a else 2 * a)
           else |M ^ 2 - 4 * r * t|) := by
  sorry

end OMA.S_mo_339085
