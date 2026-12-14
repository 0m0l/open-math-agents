import OMAStatements.S_arxiv_2105_08580
import Mathlib

open OMA.S_arxiv_2105_08580 in
theorem arxiv210508580_h1 :
    H 3 ![[2], [1], [1, 1]] ![0, 1, 2] = {-2, -1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3} := by
  decide

open OMA.S_arxiv_2105_08580 in
theorem arxiv210508580_h2 :
    H 2 ![[3, 1], [2, 1, 1]] ![0, 2] = {-2, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 5} := by
  decide

open OMA.S_arxiv_2105_08580 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2105_08580.main := by
  rw [arxiv210508580_h1, arxiv210508580_h2]
  refine ⟨rfl, by decide, by decide, by decide, ?_, rfl, by decide, by decide⟩
  intro e he
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro a ha hd
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
  have hpos : 0 < e := by omega
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · have h2 := Nat.le_of_dvd (by norm_num) (Int.natAbs_dvd_natAbs.2 hd)
    norm_num at h2
    omega
