import OMAReductions.R_arxiv_2101_03537_R2
import Mathlib

open Finset OMA.S_arxiv_2101_03537

-- Count the ones in the original rectangle in both orders.
-- Restricting the columns cannot increase a row degree.
theorem OMA.solution : OMA.R_arxiv_2101_03537_R2.H1 := by
  intro m n K G S T _hK rows
  let r := fun i => (T.filter fun j => G i j = true).card
  let c := fun j => (S.filter fun i => G i j = true).card
  let V := T.filter fun j => K * c j ≤ S.card
  let D := T.filter fun j => ¬ K * c j ≤ S.card
  have sub : V ⊆ T := filter_subset _ _
  have eq : (∑ j ∈ T, c j) = ∑ i ∈ S, r i := by
    simp only [c,r,card_filter]
    rw [sum_comm]
  have half : T.card ≤ 2 * V.card := by
    have part : V.card + D.card = T.card :=
      card_filter_add_card_filter_not (fun j => K * c j ≤ S.card)
    by_contra! h
    have pos : D.Nonempty := card_pos.mp (by omega)
    have impossible : D.card * (2*S.card) < S.card * T.card := calc
      _ = ∑ _j ∈ D, 2*S.card := by simp
      _ < ∑ j ∈ D, 2*K * c j := by
        refine sum_lt_sum_of_nonempty pos fun j hj => ?_
        have hj' : ¬ K*c j ≤ S.card := (mem_filter.mp hj).2
        rw [mul_assoc]
        omega
      _ ≤ ∑ j ∈ T, 2*K * c j := sum_le_sum_of_subset (filter_subset _ _)
      _ = ∑ i ∈ S, 2*K * r i := by rw [← mul_sum,eq,mul_sum]
      _ ≤ ∑ _i ∈ S, T.card := sum_le_sum fun i hi => (rows i hi).le
      _ = _ := by simp
    have le := Nat.mul_le_mul_left S.card (show T.card ≤ 2*D.card by omega)
    nlinarith only [le,impossible]
  refine ⟨V,sub,half,?_,fun j hj => (mem_filter.mp hj).2⟩
  intro i hi
  have h := card_le_card (filter_subset_filter (fun j => G i j = true) sub)
  have u := (Nat.mul_le_mul_left (2*K) h).trans (rows i hi).le
  rw [mul_assoc] at u
  omega
