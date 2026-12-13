import OMAStatements.S_arxiv_2211_02778
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_02778.main := by
  intro d A B p1 p2 h1 h12 x1 x2 hx1 hx2
  have a := hx1 x2
  have b := hx2 x1
  have hpos : 0 < p2 - p1 := by linarith
  by_contra hlt
  rw [not_le] at hlt
  nlinarith [mul_pos hpos (sub_pos.mpr hlt)]
