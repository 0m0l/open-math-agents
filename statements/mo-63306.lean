import Mathlib

/-!
# Question on randomness extractors
Source: https://mathoverflow.net/questions/63306

A finite joint distribution p on W and private information Y has marginal
min-entropy k. Assuming an extractor guarantee for every source of that
min-entropy, the adversary's marginal output (with an independent uniform
seed) satisfies the same statistical-distance bound.
-/
namespace OMA.S_mo_63306

 theorem main : ∀ {W Y S R : Type*} [Fintype W] [Fintype Y] [Fintype S] [Fintype R]
    [Nonempty S] [Nonempty R] (p : W → Y → ℝ) (hp : ∀ w y, 0 ≤ p w y)
    (hn : ∑ w, ∑ y, p w y = 1) (k ε : ℝ) (y₀ : Y)
    (hm : (∀ w, ∑ y, p w y ≤ (2 : ℝ) ^ (-k)) ∧
      ∃ w, ∑ y, p w y = (2 : ℝ) ^ (-k))
    (hy : 0 < ∑ w, p w y₀)
    (hc : (∀ w, p w y₀ / (∑ v, p v y₀) ≤ (2 : ℝ) ^ (-k/3)) ∧
      ∃ w, p w y₀ / (∑ v, p v y₀) = (2 : ℝ) ^ (-k/3))
    (ext : W → S → R)
    (strong : ∀ q : W → ℝ, (∀ w, 0 ≤ q w) → (∑ w, q w) = 1 →
      (∀ w, q w ≤ (2 : ℝ) ^ (-k)) → ∀ t : S → R → Bool,
      |(∑ s, ∑ w, if t s (ext w s) then q w else 0) / Fintype.card S -
       (∑ s, ∑ r, if t s r then (1:ℝ) else 0) / (Fintype.card S * Fintype.card R : ℝ)| ≤ ε)
    (t : S → R → Bool),
      |(∑ s, ∑ y, ∑ w, if t s (ext w s) then p w y else 0) / Fintype.card S -
       (∑ s, ∑ r, if t s r then (1:ℝ) else 0) / (Fintype.card S * Fintype.card R : ℝ)| ≤ ε := by
  sorry
end OMA.S_mo_63306
