import OMAStatements.S_arxiv_2510_19508

-- Disproof at n = 3: the conjectured spectrum (6/26, 6/26, then 2/26) makes the first Hildebrand
-- matrix (1/26) [[4,-4,-4],[-4,4,0],[-4,0,4]], whose quadratic form at (1,1,1) is -4/26 < 0.
open OMA.S_arxiv_2510_19508 Matrix in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2510_19508.main) := fun h =>
  absurd ((h 3 (by simp)).2.1.2.2.2.1.dotProduct_mulVec_nonneg 1)
    (by norm_num [hild1, conjSpectrum, topCount, shift, vecHead, vecTail])
