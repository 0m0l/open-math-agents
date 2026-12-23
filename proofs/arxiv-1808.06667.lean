import OMAStatements.S_arxiv_1808_06667
import Mathlib
open OMA.S_arxiv_1808_06667 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1808_06667.main := by
  intro J k useSine u m n b₁ b₂ r hr hcenter hmargin a₁ a₂ ha₁ ha₂ j
  have htrig : ∀ (f : ℝ → ℝ), (∀ x y, |f x - f y| ≤ |x - y|) →
      ∀ i, |u j i * f (m j i * a₁ + n j i * a₂) - u j i * f (m j i * b₁ + n j i * b₂)| ≤
        r * (|u j i| * (|m j i| + |n j i|)) := by
    intro f hf i
    rw [← mul_sub, abs_mul]
    have h1 := hf (m j i * a₁ + n j i * a₂) (m j i * b₁ + n j i * b₂)
    have h2 : |m j i * a₁ + n j i * a₂ - (m j i * b₁ + n j i * b₂)| ≤
        |m j i| * r + |n j i| * r := by
      have e : m j i * a₁ + n j i * a₂ - (m j i * b₁ + n j i * b₂) =
          m j i * (a₁ - b₁) + n j i * (a₂ - b₂) := by ring
      rw [e]
      calc |m j i * (a₁ - b₁) + n j i * (a₂ - b₂)|
          ≤ |m j i * (a₁ - b₁)| + |n j i * (a₂ - b₂)| := abs_add_le _ _
        _ = |m j i| * |a₁ - b₁| + |n j i| * |a₂ - b₂| := by rw [abs_mul, abs_mul]
        _ ≤ |m j i| * r + |n j i| * r := by gcongr
    calc |u j i| * |f (m j i * a₁ + n j i * a₂) - f (m j i * b₁ + n j i * b₂)|
        ≤ |u j i| * (|m j i| * r + |n j i| * r) := by gcongr; exact h1.trans h2
      _ = r * (|u j i| * (|m j i| + |n j i|)) := by ring
  have hdiff : |trigSum (useSine j) (u j) (m j) (n j) a₁ a₂ -
      trigSum (useSine j) (u j) (m j) (n j) b₁ b₂| ≤ r * gradientBound (u j) (m j) (n j) := by
    unfold trigSum gradientBound
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    cases useSine j
    · exact htrig Real.cos Real.abs_cos_sub_cos_le i
    · exact htrig Real.sin Real.abs_sin_sub_sin_le i
  have := hmargin j
  have := (abs_le.1 hdiff).1
  linarith
