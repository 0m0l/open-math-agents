import OMAStatements.S_arxiv_2609_10148
open OMA.S_arxiv_2609_10148 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2609_10148.main) := fun h =>
  absurd (h 11 (by norm_num) {0, 1, 2, 4} {0, 1, 2, 3, 4} (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel)).1 (by unfold IsArithProg; decide +kernel)
