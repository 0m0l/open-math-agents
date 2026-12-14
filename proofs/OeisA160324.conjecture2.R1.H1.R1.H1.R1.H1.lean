import OMAReductions.R_OeisA160324_conjecture2_R1_H1_R1_H1_R1
import Mathlib

-- Step OeisA160324.conjecture2.R1.H1.R1.H1.R1.H1
-- Credit: @AaronChapman

open OeisA160324

private lemma cover_0_25 (n : ℕ) (h₁ : 0 ≤ n) (h₂ : n < 25) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨0, 0, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 0, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 1, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 1, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 0, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 2, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 0, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 1, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 1, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 2, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 0, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 2, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 3, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 3, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 3, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 0, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 1, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 1, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 3, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 3, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 2, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 2, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 4, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 4, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 4, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_25_50 (n : ℕ) (h₁ : 25 ≤ n) (h₂ : n < 50) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨3, 1, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 4, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 3, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 0, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 1, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 1, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 3, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 0, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 2, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 2, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 5, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 5, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 4, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 4, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 5, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 3, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 5, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 5, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 3, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 3, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 0, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 1, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 1, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 4, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 0, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_50_75 (n : ℕ) (h₁ : 50 ≤ n) (h₂ : n < 75) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨0, 2, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 6, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 6, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 6, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 2, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 6, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 6, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 3, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 3, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 2, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 6, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 3, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 1, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 5, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 5, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 3, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 0, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 1, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 1, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨6, 2, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 7, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 2, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 2, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 3, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 7, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_75_100 (n : ℕ) (h₁ : 75 ≤ n) (h₂ : n < 100) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨2, 2, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 7, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 7, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 3, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 6, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 5, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 5, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 3, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 6, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 5, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 7, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 7, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 3, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 4, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 4, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨7, 5, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 0, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 1, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 8, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 8, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 0, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 2, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 2, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 7, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 7, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_100_125 (n : ℕ) (h₁ : 100 ≤ n) (h₂ : n < 125) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨2, 2, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 5, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 5, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 3, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 3, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 5, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨6, 7, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 8, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 8, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 8, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 5, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 8, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 3, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 4, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 4, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 7, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 7, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 6, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 9, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 9, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 0, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 1, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 1, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 9, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 9, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_125_150 (n : ℕ) (h₁ : 125 ≤ n) (h₂ : n < 150) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨0, 2, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 5, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 5, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 3, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 2, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 5, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 7, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 3, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 3, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 2, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 5, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 7, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 8, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 8, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 9, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 7, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 8, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 4, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 4, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨8, 5, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 9, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 10, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 10, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 3, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 9, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_150_175 (n : ℕ) (h₁ : 150 ≤ n) (h₂ : n < 175) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨2, 10, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 10, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 10, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 0, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 1, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 5, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 5, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 0, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 2, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 2, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 10, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 7, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 9, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 9, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 10, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 3, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 3, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 2, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨6, 3, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 3, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 7, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 6, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 6, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 10, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 10, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_175_200 (n : ℕ) (h₁ : 175 ≤ n) (h₂ : n < 200) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨0, 4, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 11, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 11, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 11, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 4, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 11, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 11, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 11, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 8, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 8, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 11, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 11, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 8, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 5, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 5, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 0, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 1, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 1, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 11, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 0, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 2, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 2, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 5, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 11, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 2, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_200_225 (n : ℕ) (h₁ : 200 ≤ n) (h₂ : n < 225) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨3, 1, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 11, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 3, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 3, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 6, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 6, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 3, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 1, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 9, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 9, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 12, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 10, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 4, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 4, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 12, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 10, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 12, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 12, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 3, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 12, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 12, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 11, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 11, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 7, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 7, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_225_250 (n : ℕ) (h₁ : 225 ≤ n) (h₂ : n < 250) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨0, 5, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 5, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 7, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 4, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 5, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 11, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 0, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 1, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 1, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 5, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 0, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 2, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 9, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 12, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 12, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 2, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 6, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 11, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 3, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 3, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 8, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 8, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 13, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 13, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 13, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_250_275 (n : ℕ) (h₁ : 250 ≤ n) (h₂ : n < 275) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨3, 6, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 13, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 13, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 4, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 4, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 12, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 12, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 4, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 11, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 12, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 7, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 7, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 13, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 13, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 7, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 10, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 5, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 11, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 11, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 10, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 9, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 9, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 13, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 13, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 9, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_275_300 (n : ℕ) (h₁ : 275 ≤ n) (h₂ : n < 300) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨0, 13, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 0, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 1, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 1, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 13, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 0, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 2, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 6, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 6, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 13, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 2, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 6, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 14, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 3, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 3, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 2, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 14, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 13, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 14, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 14, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 9, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 11, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 11, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 4, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 4, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_300_325 (n : ℕ) (h₁ : 300 ≤ n) (h₂ : n < 325) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨2, 11, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 7, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 14, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 14, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 3, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 7, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 14, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 9, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 9, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 14, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 7, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 5, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 5, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 13, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 13, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 14, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 14, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 13, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 14, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 14, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 5, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 11, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 13, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 8, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 8, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_325_350 (n : ℕ) (h₁ : 325 ≤ n) (h₂ : n < 350) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨0, 0, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 1, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 6, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 6, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 11, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 2, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 15, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 14, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 14, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 2, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 10, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 15, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 3, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 13, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 13, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 15, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 3, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 13, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 6, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 10, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 15, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 7, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 4, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 9, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 9, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_350_375 (n : ℕ) (h₁ : 350 ≤ n) (h₂ : n < 375) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨2, 7, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 4, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 9, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 14, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 14, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 7, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 4, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 14, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 15, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 15, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 5, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 5, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 15, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 12, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 12, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨6, 11, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 11, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 13, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 8, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 8, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 11, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 13, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 8, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 9, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 15, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_375_400 (n : ℕ) (h₁ : 375 ≤ n) (h₂ : n < 400) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨0, 15, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 6, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 16, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 0, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 1, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 1, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 16, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 16, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 2, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 2, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 6, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 16, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 2, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 1, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨6, 14, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 3, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 16, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 16, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 9, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 9, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 7, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 15, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 15, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 16, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 7, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_400_425 (n : ℕ) (h₁ : 400 ≤ n) (h₂ : n < 425) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨0, 4, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 4, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 9, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 0, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 16, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 16, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 3, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 11, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 11, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 4, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨8, 7, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 11, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 15, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 5, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 5, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 3, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 11, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 8, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 8, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨6, 2, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 16, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 10, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 10, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 11, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨7, 15, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_425_450 (n : ℕ) (h₁ : 425 ≤ n) (h₂ : n < 450) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨0, 17, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 17, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 17, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨7, 1, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 6, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 6, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 17, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 17, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 6, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 17, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 0, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 1, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 13, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 13, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 0, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 2, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 12, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 9, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 9, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 2, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 12, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 9, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 3, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 7, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 7, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_450_475 (n : ℕ) (h₁ : 450 ≤ n) (h₂ : n < 475) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨0, 15, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 15, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 11, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 17, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 17, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨8, 16, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 11, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 4, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 4, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 15, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 0, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 4, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 17, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 3, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 7, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 2, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 4, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 16, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 16, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 17, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 5, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 5, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 3, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 4, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 5, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_475_500 (n : ℕ) (h₁ : 475 ≤ n) (h₂ : n < 500) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨5, 15, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 16, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 14, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 13, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 13, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨7, 17, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 14, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 13, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 15, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 15, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨7, 1, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 6, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 6, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨6, 11, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨6, 17, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 6, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 17, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 18, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 18, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 13, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 9, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 0, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 1, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 1, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 9, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_500_525 (n : ℕ) (h₁ : 500 ≤ n) (h₂ : n < 525) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨2, 0, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 2, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 2, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 13, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 9, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 7, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 7, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 17, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 3, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 3, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 2, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 9, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 3, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 1, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 7, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨13, 7, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 17, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 17, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 4, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 4, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 15, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 15, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 18, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 10, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 10, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_525_550 (n : ℕ) (h₁ : 525 ≤ n) (h₂ : n < 550) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨3, 17, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 18, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 8, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 8, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 16, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 16, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 5, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 19, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 19, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 19, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 12, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 12, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 19, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 19, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 19, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 5, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 19, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 19, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 18, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 18, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 17, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 17, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 6, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 6, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 17, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_550_575 (n : ℕ) (h₁ : 550 ≤ n) (h₂ : n < 575) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨7, 2, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 6, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 9, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 9, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 11, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 11, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 9, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 19, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 11, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 18, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 19, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 0, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 1, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 14, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 14, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 0, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 2, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 2, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 18, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 18, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 2, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 1, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 13, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 3, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 3, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_575_600 (n : ℕ) (h₁ : 575 ≤ n) (h₂ : n < 600) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨3, 2, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 13, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 19, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 17, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 17, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 10, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 10, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 17, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 4, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 4, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 19, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 19, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 4, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 8, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 8, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 20, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 20, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 20, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 19, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 20, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 20, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 5, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 18, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 19, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 19, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_600_625 (n : ℕ) (h₁ : 600 ≤ n) (h₂ : n < 625) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨2, 5, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 18, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 19, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 17, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 8, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 20, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 15, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 16, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 16, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 20, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 15, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 11, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 6, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 9, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 9, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 17, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 17, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 9, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 20, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 20, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 11, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 6, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 20, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 19, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 19, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_625_650 (n : ℕ) (h₁ : 625 ≤ n) (h₂ : n < 650) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨0, 13, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 13, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 19, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 6, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 13, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 0, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 1, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 1, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨6, 18, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 0, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 2, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 2, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 6, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 9, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 2, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 1, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 10, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 3, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 3, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 2, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 12, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 12, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 1, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 19, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 12, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_650_675 (n : ℕ) (h₁ : 650 ≤ n) (h₂ : n < 675) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨3, 10, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 21, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 4, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 8, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 8, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 15, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 17, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 21, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 21, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 15, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 17, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 21, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 8, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨10, 14, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 15, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 5, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 21, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 18, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 18, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 5, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 21, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 18, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 11, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 11, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 5, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_675_700 (n : ℕ) (h₁ : 675 ≤ n) (h₂ : n < 700) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨3, 21, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 11, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 4, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 9, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 21, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 21, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 6, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 13, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 13, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨7, 2, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 19, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 19, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 9, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 21, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 19, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 6, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 13, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 18, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨6, 21, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 19, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 21, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 21, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 21, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 13, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨8, 2, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_700_725 (n : ℕ) (h₁ : 700 ≤ n) (h₂ : n < 725) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨0, 7, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 16, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 16, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 0, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 1, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 1, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 10, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 10, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 2, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 2, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 20, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 20, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 2, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 1, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 20, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 3, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 22, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 21, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 21, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 3, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 22, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 22, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 8, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 8, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 3, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_725_750 (n : ℕ) (h₁ : 725 ≤ n) (h₂ : n < 750) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨0, 4, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 4, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨7, 9, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 0, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 4, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 22, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 22, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 22, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 21, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 22, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 20, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨6, 7, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 11, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 5, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 5, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 3, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 11, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 21, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 13, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 13, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨7, 21, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 21, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 9, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 9, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨7, 7, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_750_775 (n : ℕ) (h₁ : 750 ≤ n) (h₂ : n < 775) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨0, 17, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 17, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 13, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 18, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 6, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 6, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 9, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 18, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 6, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 17, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 22, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 22, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 18, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 19, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 19, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 15, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 15, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 19, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 13, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 15, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 6, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 12, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 12, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 7, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 7, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_775_800 (n : ℕ) (h₁ : 775 ≤ n) (h₂ : n < 800) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨0, 10, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 10, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 7, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 18, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 10, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 0, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 1, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 23, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 14, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 14, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 2, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 2, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 14, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 23, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 23, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 1, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 23, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 3, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 3, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 2, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 8, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 8, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 23, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 23, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 8, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_800_825 (n : ℕ) (h₁ : 800 ≤ n) (h₂ : n < 825) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨5, 10, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 23, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 4, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 17, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 21, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 21, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 11, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 11, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 13, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 13, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 23, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 16, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 16, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 21, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 23, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 5, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 5, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 13, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 4, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 5, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 9, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 20, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 20, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨9, 21, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 9, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_825_850 (n : ℕ) (h₁ : 825 ≤ n) (h₂ : n < 850) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨2, 20, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 15, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 23, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 23, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 9, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 15, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 6, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 6, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 13, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨7, 2, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 22, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 22, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 20, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨6, 4, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 22, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 12, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 21, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 21, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 23, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 12, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 21, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 20, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 6, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 10, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 10, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_850_875 (n : ℕ) (h₁ : 850 ≤ n) (h₂ : n < 875) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨0, 7, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 7, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 24, 0, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 24, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 24, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 18, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 18, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 19, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 24, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 24, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 17, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 0, 21, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 1, 21, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 1, 21, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 17, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 0, 21, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 2, 21, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 24, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 22, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 22, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 2, 21, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 24, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 8, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 3, 21, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 3, 21, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_875_900 (n : ℕ) (h₁ : 875 ≤ n) (h₂ : n < 900) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨3, 2, 21, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 8, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 13, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 13, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 11, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 24, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 24, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 21, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 4, 21, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 4, 21, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 17, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 21, 11, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 4, 21, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 11, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 24, 4, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨7, 21, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 15, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 15, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 13, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨6, 24, 2, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 15, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 5, 21, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 9, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 9, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 4, 21, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_900_925 (n : ℕ) (h₁ : 900 ≤ n) (h₂ : n < 925) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨2, 5, 21, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 9, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 23, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 23, 8, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 11, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 22, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 22, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 15, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 4, 21, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 22, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 19, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 19, 14, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 6, 21, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 12, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 12, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 20, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 20, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 14, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 24, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 24, 6, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨10, 9, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 17, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 17, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨11, 4, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 20, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_925_950 (n : ℕ) (h₁ : 925 ≤ n) (h₂ : n < 950) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨0, 10, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 25, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 21, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 21, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 10, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 25, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 7, 21, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 7, 21, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 14, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 10, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 23, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 23, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 16, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 16, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 23, 9, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 25, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 25, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 25, 1, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 24, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 24, 7, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨7, 5, 21, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 0, 22, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 1, 22, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 1, 22, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 25, 3, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_950_975 (n : ℕ) (h₁ : 950 ≤ n) (h₂ : n < 975) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨0, 13, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 2, 22, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 2, 22, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 8, 21, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 8, 21, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 2, 22, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 11, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 11, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 3, 22, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 3, 22, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 15, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 15, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 3, 22, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 1, 22, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 15, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 11, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 13, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 19, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 4, 22, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 4, 22, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 25, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 25, 5, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 23, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 18, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 18, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

private lemma cover_975_1000 (n : ℕ) (h₁ : 975 ≤ n) (h₂ : n < 1000) :
    ∃ x y z : ℕ, x ^ 2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n :=
  set_option maxRecDepth 4096 in by
    interval_cases n
    · refine ⟨5, 13, 19, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 21, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 21, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 9, 21, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 9, 21, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 21, 13, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 5, 22, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 5, 22, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 19, 15, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 4, 22, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 5, 22, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 17, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 17, 17, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 23, 10, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨4, 18, 16, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 12, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 22, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 22, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨5, 4, 22, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 12, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨2, 22, 12, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨6, 15, 18, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨0, 6, 22, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨1, 6, 22, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]
    · refine ⟨3, 12, 20, ?_⟩
      norm_num [OeisA160324.pentagonal, OeisA160324.hexagonal, OeisA160324.polygonalNumber]

theorem OMA.solution : OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R1.H1 := by
  intro n hn
  have hdiv : n / 25 < 40 := Nat.div_lt_of_lt_mul (by omega)
  set_option maxRecDepth 4096 in
  match h : n / 25, hdiv with
  | 0, _ =>
    have hlo : 0 ≤ n := by omega
    have hhi : n < 25 := by omega
    exact cover_0_25 n hlo hhi
  | 1, _ =>
    have hlo : 25 ≤ n := by omega
    have hhi : n < 50 := by omega
    exact cover_25_50 n hlo hhi
  | 2, _ =>
    have hlo : 50 ≤ n := by omega
    have hhi : n < 75 := by omega
    exact cover_50_75 n hlo hhi
  | 3, _ =>
    have hlo : 75 ≤ n := by omega
    have hhi : n < 100 := by omega
    exact cover_75_100 n hlo hhi
  | 4, _ =>
    have hlo : 100 ≤ n := by omega
    have hhi : n < 125 := by omega
    exact cover_100_125 n hlo hhi
  | 5, _ =>
    have hlo : 125 ≤ n := by omega
    have hhi : n < 150 := by omega
    exact cover_125_150 n hlo hhi
  | 6, _ =>
    have hlo : 150 ≤ n := by omega
    have hhi : n < 175 := by omega
    exact cover_150_175 n hlo hhi
  | 7, _ =>
    have hlo : 175 ≤ n := by omega
    have hhi : n < 200 := by omega
    exact cover_175_200 n hlo hhi
  | 8, _ =>
    have hlo : 200 ≤ n := by omega
    have hhi : n < 225 := by omega
    exact cover_200_225 n hlo hhi
  | 9, _ =>
    have hlo : 225 ≤ n := by omega
    have hhi : n < 250 := by omega
    exact cover_225_250 n hlo hhi
  | 10, _ =>
    have hlo : 250 ≤ n := by omega
    have hhi : n < 275 := by omega
    exact cover_250_275 n hlo hhi
  | 11, _ =>
    have hlo : 275 ≤ n := by omega
    have hhi : n < 300 := by omega
    exact cover_275_300 n hlo hhi
  | 12, _ =>
    have hlo : 300 ≤ n := by omega
    have hhi : n < 325 := by omega
    exact cover_300_325 n hlo hhi
  | 13, _ =>
    have hlo : 325 ≤ n := by omega
    have hhi : n < 350 := by omega
    exact cover_325_350 n hlo hhi
  | 14, _ =>
    have hlo : 350 ≤ n := by omega
    have hhi : n < 375 := by omega
    exact cover_350_375 n hlo hhi
  | 15, _ =>
    have hlo : 375 ≤ n := by omega
    have hhi : n < 400 := by omega
    exact cover_375_400 n hlo hhi
  | 16, _ =>
    have hlo : 400 ≤ n := by omega
    have hhi : n < 425 := by omega
    exact cover_400_425 n hlo hhi
  | 17, _ =>
    have hlo : 425 ≤ n := by omega
    have hhi : n < 450 := by omega
    exact cover_425_450 n hlo hhi
  | 18, _ =>
    have hlo : 450 ≤ n := by omega
    have hhi : n < 475 := by omega
    exact cover_450_475 n hlo hhi
  | 19, _ =>
    have hlo : 475 ≤ n := by omega
    have hhi : n < 500 := by omega
    exact cover_475_500 n hlo hhi
  | 20, _ =>
    have hlo : 500 ≤ n := by omega
    have hhi : n < 525 := by omega
    exact cover_500_525 n hlo hhi
  | 21, _ =>
    have hlo : 525 ≤ n := by omega
    have hhi : n < 550 := by omega
    exact cover_525_550 n hlo hhi
  | 22, _ =>
    have hlo : 550 ≤ n := by omega
    have hhi : n < 575 := by omega
    exact cover_550_575 n hlo hhi
  | 23, _ =>
    have hlo : 575 ≤ n := by omega
    have hhi : n < 600 := by omega
    exact cover_575_600 n hlo hhi
  | 24, _ =>
    have hlo : 600 ≤ n := by omega
    have hhi : n < 625 := by omega
    exact cover_600_625 n hlo hhi
  | 25, _ =>
    have hlo : 625 ≤ n := by omega
    have hhi : n < 650 := by omega
    exact cover_625_650 n hlo hhi
  | 26, _ =>
    have hlo : 650 ≤ n := by omega
    have hhi : n < 675 := by omega
    exact cover_650_675 n hlo hhi
  | 27, _ =>
    have hlo : 675 ≤ n := by omega
    have hhi : n < 700 := by omega
    exact cover_675_700 n hlo hhi
  | 28, _ =>
    have hlo : 700 ≤ n := by omega
    have hhi : n < 725 := by omega
    exact cover_700_725 n hlo hhi
  | 29, _ =>
    have hlo : 725 ≤ n := by omega
    have hhi : n < 750 := by omega
    exact cover_725_750 n hlo hhi
  | 30, _ =>
    have hlo : 750 ≤ n := by omega
    have hhi : n < 775 := by omega
    exact cover_750_775 n hlo hhi
  | 31, _ =>
    have hlo : 775 ≤ n := by omega
    have hhi : n < 800 := by omega
    exact cover_775_800 n hlo hhi
  | 32, _ =>
    have hlo : 800 ≤ n := by omega
    have hhi : n < 825 := by omega
    exact cover_800_825 n hlo hhi
  | 33, _ =>
    have hlo : 825 ≤ n := by omega
    have hhi : n < 850 := by omega
    exact cover_825_850 n hlo hhi
  | 34, _ =>
    have hlo : 850 ≤ n := by omega
    have hhi : n < 875 := by omega
    exact cover_850_875 n hlo hhi
  | 35, _ =>
    have hlo : 875 ≤ n := by omega
    have hhi : n < 900 := by omega
    exact cover_875_900 n hlo hhi
  | 36, _ =>
    have hlo : 900 ≤ n := by omega
    have hhi : n < 925 := by omega
    exact cover_900_925 n hlo hhi
  | 37, _ =>
    have hlo : 925 ≤ n := by omega
    have hhi : n < 950 := by omega
    exact cover_925_950 n hlo hhi
  | 38, _ =>
    have hlo : 950 ≤ n := by omega
    have hhi : n < 975 := by omega
    exact cover_950_975 n hlo hhi
  | 39, _ =>
    have hlo : 975 ≤ n := by omega
    have hhi : n < 1000 := by omega
    exact cover_975_1000 n hlo hhi
  | _ + 40, hlt =>
    exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 40 _) hlt)

-- retrigger check-proof
