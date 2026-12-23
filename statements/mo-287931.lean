import Mathlib

/-!
# Removing outliers from circular average data
Source: https://mathoverflow.net/questions/287931

Select a most populated closed arc of prescribed angular width by testing the observed starts. On the retained indices take the circular mean (argument of the resultant); it maximizes total cosine similarity to the retained data. If the resultant vanishes this score is constant.
-/
namespace OMA.S_mo_287931

noncomputable def inliers {n : ℕ} (a : Fin n → ℝ) (w s : ℝ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j => ∃ k : ℤ,
    s ≤ a j + (k : ℝ) * (2 * Real.pi) ∧ a j + (k : ℝ) * (2 * Real.pi) ≤ s + w

noncomputable def resultant {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n)) : ℂ :=
  ⟨∑ j ∈ S, Real.cos (a j), ∑ j ∈ S, Real.sin (a j)⟩

theorem main : ∀ {n : ℕ}, 0 < n → ∀ (a : Fin n → ℝ) (w : ℝ),
    0 ≤ w → w < 2 * Real.pi →
    ∃ i : Fin n, let S := inliers a w (a i)
      S.Nonempty ∧ (∀ s : ℝ, (inliers a w s).card ≤ S.card) ∧
      ∀ b : ℝ, (∑ j ∈ S, Real.cos (a j - b)) ≤
        ∑ j ∈ S, Real.cos (a j - (resultant a S).arg) := by
  sorry

end OMA.S_mo_287931
