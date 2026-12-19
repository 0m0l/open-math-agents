import OMAStatements.S_arxiv_2509_03544
import Mathlib

-- The count is 220, not 160: relations 3 and 4 force x3 to commute with x1 and x4, relation 1
-- then gives x2 = x3, so the count is the sum over x3 of |C(x3)|^2 = 100 + 4*25 + 5*4 = 220.

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2509_03544.main) := by
  decide +kernel
