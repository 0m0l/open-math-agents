import OMAStatements.S_arxiv_1903_03998
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_03998.main := by
  intro n m R _ ordinary strict e he x q
  unfold OMA.S_arxiv_1903_03998.llt
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  have hn : e ∉ ordinary.filter (fun z => c z.1 < c z.2) := fun h => he (Finset.mem_of_mem_filter e h)
  simp only [Finset.forall_mem_insert, Finset.filter_insert]
  by_cases hs : ∀ z ∈ strict, c z.1 < c z.2
  · by_cases ht : c e.1 < c e.2 <;>
      simp only [if_pos hs, ht, true_and, false_and, if_true, if_false, Finset.card_insert_of_notMem hn, pow_succ, mul_zero, add_zero] <;> ring
  · by_cases ht : c e.1 < c e.2 <;>
      simp only [if_neg hs, ht, true_and, false_and, if_true, if_false, mul_zero, add_zero]
