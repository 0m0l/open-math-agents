import OMAReductions.R_oeis_a343862_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a343862_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a343862_R1_H2_R1.H1
  intro p hp h3 h2 h100
  interval_cases p
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first
      | exact ⟨1, 3, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
      | exact ⟨1, 3, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
      | (refine ⟨1, 3, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp only []; norm_num)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first
      | exact ⟨1, 3, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
      | exact ⟨1, 3, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
      | (refine ⟨1, 3, 7, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp only []; norm_num)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first
      | exact ⟨2, 1, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
      | exact ⟨2, 1, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
      | (refine ⟨2, 1, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp only []; norm_num)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first
      | exact ⟨4, 3, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
      | exact ⟨4, 3, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
      | (refine ⟨4, 3, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp only []; norm_num)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first
      | exact ⟨1, 2, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
      | exact ⟨1, 2, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
      | (refine ⟨1, 2, 4, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp only []; norm_num)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first
      | exact ⟨2, 1, 9, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
      | exact ⟨2, 1, 9, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
      | (refine ⟨2, 1, 9, 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp only []; norm_num)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first
      | exact ⟨1, 1, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
      | exact ⟨1, 1, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
      | (refine ⟨1, 1, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp only []; norm_num)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first
      | exact ⟨1, 4, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
      | exact ⟨1, 4, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
      | (refine ⟨1, 4, 6, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp only []; norm_num)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first
      | exact ⟨4, 9, 23, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
      | exact ⟨4, 9, 23, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
      | (refine ⟨4, 9, 23, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp only []; norm_num)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first
      | exact ⟨1, 5, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
      | exact ⟨1, 5, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
      | (refine ⟨1, 5, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp only []; norm_num)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first
      | exact ⟨7, 9, 25, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
      | exact ⟨7, 9, 25, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
      | (refine ⟨7, 9, 25, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp only []; norm_num)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first
      | exact ⟨5, 9, 25, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
      | exact ⟨5, 9, 25, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
      | (refine ⟨5, 9, 25, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩; simp only []; norm_num)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
  · first | omega | (norm_num at hp)
