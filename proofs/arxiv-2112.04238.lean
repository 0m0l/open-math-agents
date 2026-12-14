import OMAStatements.S_arxiv_2112_04238
import Mathlib

open Finset MvPolynomial

theorem OMA.key (n m : ℕ) (hm : 1 ≤ m) (i : Fin n) :
    X i * OMA.S_arxiv_2112_04238.elementary (univ.erase i) (m - 1) =
      ∑ T ∈ (univ.powersetCard m).filter (fun T => i ∈ T),
        ∏ j ∈ T, (X j : MvPolynomial (Fin n) ℚ) := by
  unfold OMA.S_arxiv_2112_04238.elementary
  rw [Finset.mul_sum]
  apply Finset.sum_nbij' (fun t => insert i t) (fun T => T.erase i)
  · intro t ht
    simp only [mem_coe, mem_powersetCard, mem_filter] at ht ⊢
    have : i ∉ t := fun h => by simpa using ht.1 h
    refine ⟨⟨subset_univ _, ?_⟩, mem_insert_self _ _⟩
    rw [card_insert_of_notMem this, ht.2]; omega
  · intro T hT
    simp only [mem_coe, mem_powersetCard, mem_filter] at hT ⊢
    refine ⟨?_, ?_⟩
    · intro x hx; simp only [mem_erase] at hx ⊢; exact ⟨hx.1, mem_univ _⟩
    · rw [card_erase_of_mem hT.2, hT.1.2]
  · intro t ht
    simp only [mem_coe, mem_powersetCard] at ht
    have : i ∉ t := fun h => by simpa using ht.1 h
    exact erase_insert this
  · intro T hT
    simp only [mem_coe, mem_powersetCard, mem_filter] at hT
    exact insert_erase hT.2
  · intro t ht
    simp only [mem_powersetCard] at ht
    have : i ∉ t := fun h => by simpa using ht.1 h
    rw [prod_insert this]

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_04238.main := by
  intro n m _ hm
  simp_rw [OMA.key n m hm]
  unfold OMA.S_arxiv_2112_04238.elementary
  rw [Finset.mul_sum]
  rw [Finset.sum_comm' (t' := univ.powersetCard m) (s' := fun T => T)]
  · apply Finset.sum_congr rfl
    intro T hT
    rw [mem_powersetCard] at hT
    rw [sum_const, hT.2, nsmul_eq_mul]
  · intro i T
    simp [mem_filter, mem_powersetCard]
    tauto
