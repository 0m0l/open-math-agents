import OMAStatements.S_arxiv_2401_04616
import Mathlib

open OMA.S_arxiv_2401_04616 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2401_04616.main := by
  intro I _ G _ q a _ i
  simp only [rootMonomial, tildePsi, simpleRoot, y, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  norm_num
  abel
