import OMAStatements.S_arxiv_2509_15018
import Mathlib

open OMA.S_arxiv_2509_15018

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2509_15018.main) := by
  rintro ⟨d, -, -, -, -, hc⟩
  have hh : homogeneous true h := by
    simp [homogeneous, sigma, h, signed]
  have h1 : h * h = -(h * h) := by
    first
      | exact hc true true h h hh hh
      | simpa [signed] using hc true true h h hh hh
  have h2 : (2 : A) * (h * h) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact two_ne_zero h3
  · have h4 : h = 0 := mul_self_eq_zero.mp h3
    simp [h] at h4
