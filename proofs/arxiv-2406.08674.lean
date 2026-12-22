import OMAStatements.S_arxiv_2406_08674
import Mathlib

open OMA.S_arxiv_2406_08674

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_08674.main := by
  intro V _ _ E ext
  have hsum : ∑ v, internalDegree E v = 2 * E.card := by
    simp only [internalDegree]
    rw [Multiset.sum_count_eq_card (s := Finset.univ) (fun a _ => Finset.mem_univ a)]
    simp; ring
  have hsumR : ∑ v, (internalDegree E v : ℝ) = 2 * (E.card : ℝ) := by
    exact_mod_cast hsum
  rw [← Finset.mul_sum]
  congr 1
  simp only [Nat.cast_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hsumR]
  simp; ring
