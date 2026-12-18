import OMAStatements.S_arxiv_2112_04238
import Mathlib

open Finset MvPolynomial OMA.S_arxiv_2112_04238

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_04238.main := by
  intro n m _ hm
  unfold elementary
  simp_rw [Finset.mul_sum]
  have hR : ∑ u ∈ (univ : Finset (Fin n)).powersetCard m,
      (m : MvPolynomial (Fin n) ℚ) * ∏ j ∈ u, X j =
      ∑ u ∈ (univ : Finset (Fin n)).powersetCard m, ∑ i ∈ u, ∏ j ∈ u, (X j : MvPolynomial (Fin n) ℚ) := by
    apply sum_congr rfl
    intro u hu
    rw [sum_const, (mem_powersetCard.1 hu).2, nsmul_eq_mul]
  rw [hR, sum_comm' (t' := univ) (s' := fun i => ((univ : Finset (Fin n)).powersetCard m).filter (i ∈ ·))]
  · apply sum_congr rfl
    intro i _
    apply sum_nbij' (fun t => insert i t) (fun u => u.erase i)
    · intro t ht
      rw [mem_powersetCard] at ht
      have hit : i ∉ t := fun h => by simpa using ht.1 h
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_insert_self, and_true]
      rw [card_insert_of_notMem hit, ht.2]
      omega
    · intro u hu
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hu
      rw [mem_powersetCard]
      refine ⟨erase_subset_erase i (subset_univ u), ?_⟩
      rw [card_erase_of_mem hu.2, hu.1]
    · intro t ht
      rw [mem_powersetCard] at ht
      have hit : i ∉ t := fun h => by simpa using ht.1 h
      exact erase_insert hit
    · intro u hu
      simp only [mem_filter] at hu
      exact insert_erase hu.2
    · intro t ht
      rw [mem_powersetCard] at ht
      have hit : i ∉ t := fun h => by simpa using ht.1 h
      rw [prod_insert hit]
  · intro u i
    simp only [mem_filter, mem_univ, and_true]
