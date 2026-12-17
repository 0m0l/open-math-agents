import OMAStatements.S_arxiv_2407_01341

open OMA.S_arxiv_2407_01341

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2407_01341.main) := by
  intro h
  have hp := Real.pi_pos
  have hh := h (-(Real.pi / 4)) (Real.pi / 4) (by linarith) (by linarith) (by linarith)
  rw [Real.tan_neg] at hh
  have he : (Real.pi / 4 - -(Real.pi / 4)) / 2 = Real.pi / 4 := by ring
  rw [he] at hh
  linarith
