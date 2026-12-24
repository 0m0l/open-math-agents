import OMAReductions.R_arxiv_2002_06221_R2_H4_R1
import Mathlib
open Finset

private noncomputable def decay (i j : ℕ) : ℝ :=
  if i ≤ j then (1/2 : ℝ)^(j-i) else 0

theorem OMA.solution : OMA.R_arxiv_2002_06221_R2_H4_R1.H3 := by
  intro c C cp cs cl p hp
  refine ⟨{0},fun _ => 0,fun _ => 8,1,fun _ => 1,fun _ _ => 1,
    by simp,by simpa using hp,by norm_num,by simp,?_,?_,?_⟩
  · intro i hi j hj _ _
    simp only [mem_singleton] at hi hj
    subst i
    subst j
    norm_num
  · intro i _
    simp
    linarith
  · intro i _ j _
    change (∑ _x : Fin 1, (1 : ℝ) * 1 * 1) ≤ C *
      (8*8 + decay 0 0 * 8 + decay 0 0 * 8)
    norm_num [decay]
    linarith
